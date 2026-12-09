import Core.IR
import Core.Contract
import Semantics.Eval

/-!
# Small-Step Core-IR Operational Semantics (`Semantics.Step`)

Part of the private `Semantics/` layer. Upper proofs NEVER import or unfold it.
The semantics is ONE executable, total function, `step`: safety theorems are stated about it
(`Safe`, `Spec.ContractSafety`) and tests run it (`Tests.Run`). An `Oracle` argument resolves the
nondeterminism of a step; a violated side condition yields the state `.ub`.
Covers the full Core-IR statement set (`skip`, `seq`, `setLocal`, `load`, `store`,
`call` internal & external, `ifElse`, `whileLoop`, `break`, `continue`, `goto`/`label`,
`return`) with strict C11/POSIX UB checks:
- Indirect and direct calls verify exact function-pointer signature compatibility;
- `INT_MIN % -1` steps to UB (checked via `IntKind.inRange` on `a / b` for both `/` and `%`);
- Narrow integer `setLocal` assignments truncate strictly to target declared width;
- `ptrAdd`, `fieldAddr`, `load`, and `store` enforce subobject bounds (`SubObj`);
- Pointer `==`/`!=` requires every pointer operand to be live (a dead pointer is UB);
- Float-to-int casts check `FloatVal.truncToInt?` and target `IntKind.inRange`;
- Symbols are resolved by linkage-scoped `SymRef` `(Option TUId × String)`;
- `free` enforces `AllocDomain` and calls enforce `stackDepth < maxStackDepth`.
-/

namespace Semantics

open Core

abbrev LocalEnv := List (String × Val)
abbrev LocalTyEnv := List (String × CTy)
abbrev LocalAddrEnv := List (String × BlockId × CTy)
abbrev GlobalAddrEnv := List (SymRef × BlockId × CTy)

/-- Control continuation stack item inside an active call frame. -/
inductive ContItem where
  | stmt (s : Stmt)
  | loop (cond : Expr) (body : Stmt)
  | switchBreak
  | exitScope (blks : List BlockId) (scopeNames : List String)
      (prevLocals : LocalEnv) (prevAddr : LocalAddrEnv) (prevTys : LocalTyEnv)
  deriving DecidableEq, Repr, Inhabited

structure Frame where
  fnSym : SymRef
  retTy : CTy
  localTys : LocalTyEnv
  locals : LocalEnv
  addrLocals : LocalAddrEnv
  stackBlks : List BlockId
  retDst? : Option String
  rest : List ContItem

inductive RunState where
  | running (stmt : Stmt) (frames : List Frame) (globals : GlobalAddrEnv) (m : Mem) (os : OSState)
  | returned (v : Val) (m : Mem) (os : OSState)
  | ub
  | exited (code : Int) -- an external call ended the program; final, not UB and not a return

def RunState.isUB : RunState → Bool
  | .ub => true
  | _ => false

def RunState.isReturned : RunState → Bool
  | .returned _ _ _ => true
  | _ => false

namespace Eval

def evalCastMem (m : Mem) (target : CTy) (v : Val) : Option Val :=
  match target.unqual, v with
  | .int k, .ptr b o _ =>
    if k.bits == 64 then do let blk ← m.blocks b; return ofIntCast k ((blk.baseAddr.toNat : Int) + o.toInt)
    else none
  | _, _ => evalCast target v

def evalPtrAdd (tags : TypeEnv) (m : Mem) (p : Val) (elemTy : CTy) (idx : Int) :
    Option Val :=
  evalPtrAddWith (fun b => (m.blocks b).map (·.size)) (sizeofTy tags elemTy) p idx

def evalExpr (prog : Program) (locals : LocalEnv) (addrLocals : LocalAddrEnv)
    (globals : GlobalAddrEnv) (m : Mem) : Expr → Option Val
  | .intLit k v => ofIntExact k v
  | .fltLit k bits => some (.flt ⟨k, bits⟩)
  | .nullPtr _ => some .null
  | .var name _ => locals.lookup name
  | .addrOfLocal name _ => do
    let (b, _) ← addrLocals.lookup name
    let blk ← m.blocks b
    return .ptr b 0 (Mem.fullSubObj blk)
  | .addrOfGlobal sym _ => do
    let (b, _) ← globals.lookup sym
    let blk ← m.blocks b
    return .ptr b 0 (Mem.fullSubObj blk)
  | .addrOfFn sym r ps va => some (.fnPtr sym (.fnPtr r ps va))
  | .strLit bs => do
    let b ← m.strPool bs
    let blk ← m.blocks b
    return .ptr b 0 (Mem.fullSubObj blk)
  | .unary op a _ => do
    let v ← evalExpr prog locals addrLocals globals m a
    match op with
    | .neg => match v with
      | .flt f => some (.flt f.neg)
      | _ => do let (k, iv) ← valAsInt? v; ofIntExact k.promote (-iv)
    | .bitNot => do
      let (k, iv) ← valAsInt? v
      let k' := k.promote
      return .int k' (~~~(BitVec.ofInt k'.bits iv))
    | .logNot => do let b ← isTruthy v; return .int .i32 (if b then 0 else 1)
  | .binary op l r _ => do
    let v1 ← evalExpr prog locals addrLocals globals m l
    let v2 ← evalExpr prog locals addrLocals globals m r
    match v1, v2 with
    | .ptr _ _ _, .ptr _ _ _ | .ptr _ _ _, .null | .null, .ptr _ _ _
    | .null, .null | .fnPtr _ _, .fnPtr _ _ | .fnPtr _ _, .null | .null, .fnPtr _ _ =>
      evalPtrCmpWith (fun b => (m.blocks b).isSome) op v1 v2
    | .flt a, .flt b => evalFloatBinary op a b
    | _, _ => evalIntBinary op v1 v2
  | .ptrAdd base elemTy idx => do
    let vp ← evalExpr prog locals addrLocals globals m base
    let vi ← evalExpr prog locals addrLocals globals m idx
    let (_, n) ← valAsInt? vi
    evalPtrAdd prog.tags m vp elemTy n
  | .ptrDiff lhs rhs elemTy => do
    let v1 ← evalExpr prog locals addrLocals globals m lhs
    let v2 ← evalExpr prog locals addrLocals globals m rhs
    match v1, v2 with
    | .null, .null => some (.int .i64 0)
    | .ptr b1 o1 s1, .ptr b2 o2 s2 => do
      guard (b1 == b2 && s1 == s2)
      let blk ← m.blocks b1
      guard (0 ≤ o1.toInt && 0 ≤ o2.toInt &&
             decide (s1.lo ≤ o1.toInt.toNat ∧ o1.toInt.toNat ≤ s1.hi ∧
                     s1.lo ≤ o2.toInt.toNat ∧ o2.toInt.toNat ≤ s1.hi ∧ s1.hi ≤ blk.size))
      let elemSz : Int := max 1 (sizeofTy prog.tags elemTy)
      let diff := o1.toInt - o2.toInt
      guard (diff % elemSz == 0)
      ofIntExact .i64 (diff / elemSz)
    | _, _ => none
  | .fieldAddr base tag fld => do
    let vp ← evalExpr prog locals addrLocals globals m base
    let .ptr b off sub := vp | none
    let blk ← m.blocks b
    let fl ← fieldLayout? prog.tags tag fld
    guard fl.bitOffset?.isNone
    let fsz := sizeofTy prog.tags fl.ty
    guard (0 ≤ off.toInt)
    let newLo := off.toInt.toNat + fl.offset
    let newHi := newLo + fsz
    guard (sub.lo ≤ newLo && newHi ≤ sub.hi && sub.hi ≤ blk.size)
    return .ptr b (Int64.ofInt newLo) ⟨newLo, newHi, Nat.le_add_right newLo fsz⟩
  | .cast target (.cast (.int k) inner) => do
    let v ← evalExpr prog locals addrLocals globals m inner
    match target.unqual, k.bits == 64, v with
    | .ptr _, true, .null => some .null
    | .ptr _, true, .ptr b o s => some (.ptr b o s)
    | _, _, _ => evalCastMem m (.int k) v >>= evalCastMem m target
  | .cast target arg => do
    let v ← evalExpr prog locals addrLocals globals m arg
    evalCastMem m target v
  | .vaArg _ _ => none

def evalExprList (prog : Program) (locals : LocalEnv) (addrLocals : LocalAddrEnv)
    (globals : GlobalAddrEnv) (m : Mem) : List Expr → Option (List Val)
  | [] => some []
  | e :: es => do
    let v ← evalExpr prog locals addrLocals globals m e
    let vs ← evalExprList prog locals addrLocals globals m es
    return v :: vs

def coerceArg (t : CTy) (v : Val) : Option Val :=
  match t.unqual, v with
  | .int _, .flt _ | .bool, .flt _ | .flt _, .int _ _ | .flt _, .bool _ => none
  | _, _ => evalCast t v

def coerceArgs (paramTys : List CTy) (variadic : Bool) (args : List Val) : Option (List Val) :=
  if variadic then
    if paramTys.length ≤ args.length then do
      let fixed ← (paramTys.zip (args.take paramTys.length)).mapM fun (t, v) => coerceArg t v
      return fixed ++ args.drop paramTys.length
    else none
  else if args.length == paramTys.length then (paramTys.zip args).mapM fun (t, v) => coerceArg t v else none

/-- Assign local with strict declared-type cast (enforces narrow-type truncation). -/
def setLocalTyped (localTys : LocalTyEnv) (locals : LocalEnv) (name : String) (v : Val) :
    Option LocalEnv :=
  match localTys.lookup name with
  | some ty => (evalCast ty v).map fun v' => (name, v') :: locals
  | none => none

/-- Restore outer shadowed local bindings on block-scope exit while preserving updates to outer locals. -/
def restoreScopeLocals (scopeNames : List String) (prev cur : LocalEnv) : LocalEnv :=
  cur.filter (fun p => !(scopeNames.contains p.1)) ++ prev.filter (fun p => scopeNames.contains p.1)

def unwindBreak : List ContItem → LocalEnv → LocalAddrEnv → LocalTyEnv →
    Option (List ContItem × List BlockId × LocalEnv × LocalAddrEnv × LocalTyEnv)
  | [], _, _, _ => none
  | .loop _ _ :: rest, loc, addr, tys | .switchBreak :: rest, loc, addr, tys => some (rest, [], loc, addr, tys)
  | .stmt _ :: rest, loc, addr, tys => unwindBreak rest loc addr tys
  | .exitScope blks names prevLoc prevAddr prevTys :: rest, loc, _, _ =>
    (unwindBreak rest (restoreScopeLocals names prevLoc loc) prevAddr prevTys).map
      fun (r, bs, loc', addr', tys') => (r, blks ++ bs, loc', addr', tys')

def unwindContinue : List ContItem → LocalEnv → LocalAddrEnv → LocalTyEnv →
    Option (Expr × Stmt × List ContItem × List BlockId × LocalEnv × LocalAddrEnv × LocalTyEnv)
  | [], _, _, _ => none
  | .loop c b :: rest, loc, addr, tys => some (c, b, rest, [], loc, addr, tys)
  | .stmt _ :: rest, loc, addr, tys | .switchBreak :: rest, loc, addr, tys => unwindContinue rest loc addr tys
  | .exitScope blks names prevLoc prevAddr prevTys :: rest, loc, _, _ =>
    (unwindContinue rest (restoreScopeLocals names prevLoc loc) prevAddr prevTys).map
      fun (c, b, r, bs, loc', addr', tys') => (c, b, r, blks ++ bs, loc', addr', tys')

def flattenSwitch : Stmt → Stmt
  | .switchCase _ b next => .seq b (flattenSwitch next)
  | s => s

def selectSwitchCase (v : Int) (cases : Stmt) : Stmt :=
  let rec go (defStmt? : Option Stmt) : Stmt → Stmt
    | .switchCase (some k) b next => if k == v then .seq b (flattenSwitch next) else go defStmt? next
    | .switchCase none b next => go (some (.seq b (flattenSwitch next))) next
    | _ => defStmt?.getD .skip
  go none cases

def unwindAllScopes : List ContItem → LocalEnv → LocalAddrEnv → LocalTyEnv →
    List BlockId × LocalEnv × LocalAddrEnv × LocalTyEnv
  | [], loc, addr, tys => ([], loc, addr, tys)
  | .exitScope blks names prevLoc prevAddr prevTys :: rest, loc, _, _ =>
    let (bs, loc', addr', tys') := unwindAllScopes rest (restoreScopeLocals names prevLoc loc) prevAddr prevTys
    (blks ++ bs, loc', addr', tys')
  | _ :: rest, loc, addr, tys => unwindAllScopes rest loc addr tys

/-- CompCert Clight-style `findLabel`: locates `lbl` and reconstructs its continuation stack. -/
def findLabel (lbl : String) (s : Stmt) (k : List ContItem) : Option (Stmt × List ContItem) :=
  match s with
  | .labelStmt l b => if l == lbl then some (b, k) else findLabel lbl b k
  | .seq s1 s2 => findLabel lbl s1 (.stmt s2 :: k) <|> findLabel lbl s2 k
  | .scope decls b => if decls.isEmpty then findLabel lbl b k else none
  | .ifElse _ t e => findLabel lbl t k <|> findLabel lbl e k
  | .whileLoop c b => findLabel lbl b (.loop c b :: k)
  | .switchStmt _ cs => findLabel lbl cs (.switchBreak :: k)
  | .switchCase _ b next => findLabel lbl b (.stmt (flattenSwitch next) :: k) <|> findLabel lbl next k
  | _ => none

/-- ELF `.rodata` string literal initialization invariant for a C program. -/
def StaticInitOk (prog : Program) (m : Mem) : Prop :=
  ∀ bs ∈ Core.collectProgStrs prog, ∃ b, m.hasRoCStr b bs

def spliceBytes (dst : List MemByte) (off : Nat) (src : List MemByte) : List MemByte :=
  (List.range dst.length).map fun i => if off ≤ i ∧ i < off + src.length then src[i - off]?.getD .undef else dst[i]?.getD .undef

def spliceBits (dst : List MemByte) (off bs bw rawVal : Nat) : List MemByte :=
  let (nBytes, mask, shifted) := ((bs + bw + 7) / 8, ((1 <<< bw) - 1) <<< bs, (rawVal &&& ((1 <<< bw) - 1)) <<< bs)
  (List.range dst.length).map fun i =>
    if off ≤ i ∧ i < off + nBytes then
      let (j, oldB) := (i - off, match dst[i]? with | some (.byte x) => x.toNat | _ => 0)
      .byte (UInt8.ofNat ((oldB &&& (0xFF - ((mask >>> (8 * j)) &&& 0xFF))) ||| ((shifted >>> (8 * j)) &&& 0xFF)))
    else dst[i]?.getD .undef

mutual
def evalGlobalInit (prog : Program) (globals : GlobalAddrEnv) (m : Mem) (ty : CTy) : GlobalInit → Option (List MemByte)
  | .zero | .nil => some (List.replicate (sizeofTy prog.tags ty.unqual) (.byte 0))
  | .expr (.strLit bs) =>
    match ty.unqual with
    | .array e n =>
      if e.unqual == .int .i8 || e.unqual == .int .u8 then some ((List.range n).map fun i => .byte (bs.getD i 0))
      else none
    | _ => do let v ← evalExpr prog [] [] globals m (.strLit bs); Mem.encodeVal ty (← evalCast ty v)
  | .expr e => do let v ← evalExpr prog [] [] globals m e; Mem.encodeVal ty (← evalCast ty v)
  | .unionField fname gi => do
    let .unionTy tag := ty.unqual | none
    let rec_ ← lookupRecord? prog.tags tag; let fl ← rec_.fields.find? (·.name == fname)
    return spliceBytes (List.replicate rec_.size (.byte 0)) 0 (← evalGlobalInit prog globals m fl.ty gi)
  | .cons h t => match ty.unqual with
    | .array elemTy n => evalArrayInit prog globals m elemTy n (.cons h t)
    | .structTy tag => do let rec_ ← lookupRecord? prog.tags tag; evalStructInit prog globals m rec_.fields (.cons h t) (List.replicate rec_.size (.byte 0))
    | .unionTy tag => do
      let rec_ ← lookupRecord? prog.tags tag
      match rec_.fields with
      | fl :: _ => return spliceBytes (List.replicate rec_.size (.byte 0)) 0 (← evalGlobalInit prog globals m fl.ty h)
      | [] => some (List.replicate rec_.size (.byte 0))
    | _ => evalGlobalInit prog globals m ty h

def evalArrayInit (prog : Program) (globals : GlobalAddrEnv) (m : Mem) (elemTy : CTy) : Nat → GlobalInit → Option (List MemByte)
  | 0, _ => some []
  | n + 1, .nil | n + 1, .zero => some (List.replicate ((n + 1) * sizeofTy prog.tags elemTy.unqual) (.byte 0))
  | n + 1, .cons g gs => do return (← evalGlobalInit prog globals m elemTy g) ++ (← evalArrayInit prog globals m elemTy n gs)
  | _, _ => none

def evalStructInit (prog : Program) (globals : GlobalAddrEnv) (m : Mem) : List FieldLayout → GlobalInit → List MemByte → Option (List MemByte)
  | [], _, acc | _, .nil, acc | _, .zero, acc => some acc
  | _ :: fs, .cons .zero gs, acc => evalStructInit prog globals m fs gs acc
  | fl :: fs, .cons g gs, acc =>
    match fl.bitOffset? with
    | some (bs, bw) => do
      let rv : Nat ← match g with
        | .expr e => do match (← evalCast fl.ty (← evalExpr prog [] [] globals m e)) with
          | .bool x => some (if x then 1 else 0) | .int _ bv => some bv.toNat | _ => none
        | _ => none
      evalStructInit prog globals m fs gs (spliceBits acc fl.offset bs bw rv)
    | none => do evalStructInit prog globals m fs gs (spliceBytes acc fl.offset (← evalGlobalInit prog globals m fl.ty g))
  | _, _, _ => none
end

/-- ELF `.data`/`.bss` + C99 `<stdio.h>` global initialization invariant at program entry. -/
def GlobalObjOk (prog : Program) (globals : GlobalAddrEnv) (m : Mem) (g : GlobalDef)
    (b : BlockId) (isStdio : Bool) : Prop :=
  globals.lookup g.sym = some (b, g.ty) ∧
  ∃ blk, m.blocks b = some blk ∧
    blk.domain = .global ∧
    blk.perm = (if g.isConst then .ro else .rw) ∧
    blk.size = max 1 (sizeofTy prog.tags g.ty) ∧
    blk.align = max 1 (alignofTy prog.tags g.ty) ∧
    blk.baseAddr.toNat % blk.align = 0 ∧
    if isStdio then
      ∃ v, (v = .null ∨ ∃ pb po ps, v = .ptr pb po ps) ∧
        m.readTyped prog.tags b 0 (Mem.fullSubObj blk) g.ty = some v
    else
      match g.init?, g.initBytes? with
      | some gi, _ => ∃ bs, evalGlobalInit prog globals m g.ty gi = some bs ∧
          bs.length ≤ blk.size ∧ ∀ i, i < blk.size → blk.bytes i = bs.getD i (.byte 0)
      | none, none => ∀ i, i < blk.size → blk.bytes i = .byte 0
      | none, some bs => ∀ i, i < blk.size → blk.bytes i = .byte (bs.getD i 0)

def GlobalInitOk (prog : Program) (globals : GlobalAddrEnv) (m : Mem) : Prop :=
  let gs := Core.allInitGlobals prog
  ∃ (bs : List BlockId) (hlen : bs.length = gs.length),
    bs.Nodup ∧
    ∀ i (hi : i < bs.length),
      GlobalObjOk prog globals m (gs[i]'(hlen ▸ hi)) (bs[i]'hi) (decide (prog.globals.length ≤ i))

end Eval

/-- Allocate address-taken stack locals for a function entry frame. -/
def allocStackLocals (tags : TypeEnv) (m : Mem) (base : Nat → UInt64) (idx : Nat) :
    List LocalDecl → LocalAddrEnv → List BlockId → Option (LocalAddrEnv × List BlockId × Mem)
  | [], env, blks => some (env, blks, m)
  | d :: rest, env, blks =>
    if !d.isAddressTaken then allocStackLocals tags m base idx rest env blks
    else
      let sz := max 1 (sizeofTy tags d.ty)
      let al := max 1 (alignofTy tags d.ty)
      let ba := base idx
      if hsz : sz < ptrDiffLimit then if hal : 0 < al then if hba : ba.toNat % al = 0 then
        let (bid, m1) := m.alloc sz al .rw .stack ba (fun _ => .undef) hsz hal hba
        allocStackLocals tags m1 base (idx + 1) rest ((d.name, bid, d.ty) :: env) (bid :: blks)
      else none else none else none

/-- Stack blocks for `decls` at the oracle's base addresses. A misaligned proposal falls back to
address 0, so allocation fails only when no choice of addresses can succeed. -/
def allocStack (tags : TypeEnv) (m : Mem) (o : Oracle) (decls : List LocalDecl) (env : LocalAddrEnv) :
    Option (LocalAddrEnv × List BlockId × Mem) :=
  match allocStackLocals tags m o.base 0 decls env [] with
  | some r => some r
  | none => allocStackLocals tags m (fun _ => 0) 0 decls env []

/-- Value of `return val?` in a function returning `retTy`, with `ev` evaluating expressions. -/
def returnVal? (ev : Expr → Option Val) (retTy : CTy) : Option Expr → Option Val
  | none => if retTy.isVoid then some .void else none
  | some e => (ev e).bind (Eval.evalCast retTy)

/-- One step of statement `stmt` in top frame `fr`. Total: a violated side condition yields `.ub`. -/
def stepStmt (prog : Program) (ext : ExtFn) (o : Oracle) (stmt : Stmt) (fr : Frame)
    (rest : List Frame) (globals : GlobalAddrEnv) (m : Mem) (os : OSState) : RunState :=
  let ev := Eval.evalExpr prog fr.locals fr.addrLocals globals m
  let unwound (s : Stmt) (items : List ContItem) (blks : List BlockId) (loc : LocalEnv) (addr : LocalAddrEnv)
      (tys : LocalTyEnv) : RunState :=
    .running s ({ fr with locals := loc, addrLocals := addr, localTys := tys, stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := items } :: rest) globals (m.freeStack blks) os
  match stmt with
  | .skip =>
    match fr.rest with
    | .stmt sNext :: items => .running sNext ({ fr with rest := items } :: rest) globals m os
    | .loop c b :: items => .running (.whileLoop c b) ({ fr with rest := items } :: rest) globals m os
    | .switchBreak :: items => .running .skip ({ fr with rest := items } :: rest) globals m os
    | .exitScope blks names prevLoc prevAddr prevTys :: items =>
      unwound .skip items blks (Eval.restoreScopeLocals names prevLoc fr.locals) prevAddr prevTys
    | [] =>
      let m' := (m.freeStack fr.stackBlks).popFrame
      match rest with
      | [] =>
        if fr.retTy.isVoid then .returned .void m' os
        else if fr.fnSym = ⟨none, "main"⟩ ∧ fr.retTy = .int .i32 then .returned (.int .i32 0) m' os
        else .ub
      | caller :: rs => if fr.retTy.isVoid ∧ fr.retDst? = none then .running .skip (caller :: rs) globals m' os else .ub
  | .seq s1 s2 => .running s1 ({ fr with rest := .stmt s2 :: fr.rest } :: rest) globals m os
  | .scope decls body =>
    match allocStack prog.tags m o decls fr.addrLocals with
    | some (addr', newBlks, m') =>
      .running body ({ fr with locals := fr.locals.filter (fun p => !((decls.map (·.name)).contains p.1)), localTys := decls.map (fun d => (d.name, d.ty)) ++ fr.localTys, addrLocals := addr', stackBlks := newBlks ++ fr.stackBlks, rest := .exitScope newBlks (decls.map (·.name)) fr.locals fr.addrLocals fr.localTys :: fr.rest } :: rest) globals m' os
    | none => .ub
  | .setLocal name rhs =>
    match (ev rhs).bind (Eval.setLocalTyped fr.localTys fr.locals name) with
    | some loc' => .running .skip ({ fr with locals := loc' } :: rest) globals m os
    | none => .ub
  | .load dst addr ty =>
    match ev addr with
    | some (.ptr b off sub) =>
      match (m.readTyped prog.tags b off sub ty).bind (Eval.setLocalTyped fr.localTys fr.locals dst) with
      | some loc' => .running .skip ({ fr with locals := loc' } :: rest) globals m os
      | none => .ub
    | _ => .ub
  | .store addr ty val =>
    match ev addr, (ev val).bind (Eval.evalCast ty) with
    | some (.ptr b off sub), some v' =>
      match m.writeTyped prog.tags b off sub ty v' with
      | some m' => .running .skip (fr :: rest) globals m' os
      | none => .ub
    | _, _ => .ub
  | .loadBitfield dst base tag fld =>
    match ev base, fieldLayout? prog.tags tag fld with
    | some (.ptr b off sub), some fl =>
      match (m.readBitfield b off sub fl).bind (Eval.setLocalTyped fr.localTys fr.locals dst) with
      | some loc' => .running .skip ({ fr with locals := loc' } :: rest) globals m os
      | none => .ub
    | _, _ => .ub
  | .storeBitfield base tag fld val =>
    match ev base, fieldLayout? prog.tags tag fld with
    | some (.ptr b off sub), some fl =>
      match ((ev val).bind (Eval.evalCast fl.ty)).bind (m.writeBitfield b off sub fl) with
      | some m' => .running .skip (fr :: rest) globals m' os
      | none => .ub
    | _, _ => .ub
  | .switchStmt cond cases =>
    match (ev cond).bind Eval.valAsInt? with
    | some (_, iv) => .running (Eval.selectSwitchCase iv cases) ({ fr with rest := .switchBreak :: fr.rest } :: rest) globals m os
    | none => .ub
  | .switchCase _ _ _ => .ub
  | .ifElse cond t e =>
    match (ev cond).bind Eval.isTruthy with
    | some c => .running (if c then t else e) (fr :: rest) globals m os
    | none => .ub
  | .whileLoop cond b =>
    match (ev cond).bind Eval.isTruthy with
    | some true => .running b ({ fr with rest := .loop cond b :: fr.rest } :: rest) globals m os
    | some false => .running .skip (fr :: rest) globals m os
    | none => .ub
  | .breakStmt =>
    match Eval.unwindBreak fr.rest fr.locals fr.addrLocals fr.localTys with
    | some (items, blks, loc', addr', tys') => unwound .skip items blks loc' addr' tys'
    | none => .ub
  | .continueStmt =>
    match Eval.unwindContinue fr.rest fr.locals fr.addrLocals fr.localTys with
    | some (c, b, items, blks, loc', addr', tys') => unwound (.whileLoop c b) items blks loc' addr' tys'
    | none => .ub
  | .labelStmt _ b => .running b (fr :: rest) globals m os
  | .gotoStmt lbl =>
    match (prog.findFn? fr.fnSym).bind (fun fn => Eval.findLabel lbl fn.body []) with
    | some (target, k') =>
      match Eval.unwindAllScopes fr.rest fr.locals fr.addrLocals fr.localTys with
      | (blks, loc', addr', tys') => unwound target k' blks loc' addr' tys'
    | none => .ub
  | .call dst? callee argExprs =>
    match ev callee, Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs with
    | some (.fnPtr sym sig), some argVals =>
      match prog.findFn? sym with
      | some fn =>
        if sig.unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic then
          match Eval.coerceArgs (fn.params.map (·.2)) fn.variadic argVals, m.pushFrame with
          | some coerced, some m1 =>
            match allocStack prog.tags m1 o fn.locals [] with
            | some (addrLocs, sBlks, m2) =>
              .running fn.body (Frame.mk fn.sym fn.retTy (fn.params ++ fn.locals.map (fun d => (d.name, d.ty)))
                ((fn.params.map (·.1)).zip (coerced.take fn.params.length)) addrLocs sBlks dst? [] :: fr :: rest) globals m2 os
            | none => .ub
          | _, _ => .ub
        else .ub
      | none =>
        match sig.unqual with
        | .fnPtr _ ptys va =>
          match Eval.coerceArgs ptys va argVals with
          | some coerced =>
            match ext o sym.name coerced m os with
            | .ub => .ub
            | .exit c => .exited c
            | .ok rv m' os' =>
              match dst? with
              | none => .running .skip (fr :: rest) globals m' os'
              | some d =>
                match Eval.setLocalTyped fr.localTys fr.locals d rv with
                | some loc' => .running .skip ({ fr with locals := loc' } :: rest) globals m' os'
                | none => .ub
          | none => .ub
        | _ => .ub
    | _, _ => .ub
  | .returnStmt val? =>
    match returnVal? ev fr.retTy val?, rest with
    | none, _ => .ub
    | some rv, [] => .returned rv (m.freeStack fr.stackBlks).popFrame os
    | some rv, caller :: rs =>
      match fr.retDst? with
      | none => .running .skip (caller :: rs) globals (m.freeStack fr.stackBlks).popFrame os
      | some d =>
        match Eval.setLocalTyped caller.localTys caller.locals d rv with
        | some loc' => .running .skip ({ caller with locals := loc' } :: rs) globals (m.freeStack fr.stackBlks).popFrame os
        | none => .ub

/-- The small-step semantics of Core-IR: one executable, total transition function. Proofs reason
about it and tests run it. `o` resolves the nondeterminism of this step. -/
def step (prog : Program) (ext : ExtFn) (o : Oracle) : RunState → RunState
  | .running stmt (fr :: rest) globals m os => stepStmt prog ext o stmt fr rest globals m os
  | .running _ [] _ _ _ => .ub
  | s => s

/-- `s'` follows `s` under some resolution of nondeterminism. -/
def Step (prog : Program) (ext : ExtFn) (s s' : RunState) : Prop :=
  ∃ o, step prog ext o s = s'

inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Star R x x
  | tail {x y z : α} : Star R x y → R y z → Star R x z

/-- Memory safety and UB-freedom: no state reachable under any oracle is `.ub`.
`step` is total, so there are no stuck states. -/
def Safe (prog : Program) (ext : ExtFn) (s0 : RunState) : Prop :=
  ∀ s', Star (Step prog ext) s0 s' → ¬ s'.isUB

/-- C ABI runtime value typing predicate (values passed at function boundaries match their declared C types). -/
def ValHasCTy (tags : TypeEnv) (ty : CTy) (v : Val) : Prop :=
  match ty.unqual, v with
  | .void, .void => True
  | .bool, .bool _ => True
  | .int k, .int k' _ => k = k'
  | .flt k, .flt f => f.kind = k
  | .ptr _, .null => True
  | .ptr _, .ptr _ _ _ => True
  | .fnPtr _ _ _, .null => True
  | .fnPtr r ps va, .fnPtr _ sig => sig.unqual = .fnPtr r ps va
  | .structTy _, .agg bs | .unionTy _, .agg bs => bs.length = sizeofTy tags ty.unqual
  | _, _ => False

/-- Entry state invoking a named function with arguments after program initialization. -/
def entryState (prog : Program) (fn : FnDef) (globals : GlobalAddrEnv)
    (m : Mem) (os : OSState) (args : List Val) : Option RunState := do
  let m1 ← m.pushFrame; guard (args.length == fn.params.length)
  let baseFn (i : Nat) : UInt64 := UInt64.ofNat ((m1.nextBlock + i + 1) * 4096)
  let (addrLocs, sBlks, m2) ← allocStackLocals prog.tags m1 baseFn 0 fn.locals [] []
  let fr : Frame := {
    fnSym := fn.sym, retTy := fn.retTy, localTys := fn.params ++ fn.locals.map (fun d => (d.name, d.ty))
    locals := (fn.params.map (·.1)).zip args, addrLocals := addrLocs, stackBlks := sBlks, retDst? := none, rest := [] }
  return .running fn.body [fr] globals m2 os

/-- Mathematical integer evaluation of DSL `SpecTerm` (unbounded `Int`, no silent spec wraparound). -/
def evalSpecInt? (args : List Val) (ret? : Option Val) : SpecTerm → Option Int
  | .param idx _ => (args[idx]?).bind fun v => (Eval.valAsInt? v).map (·.2)
  | .ret => ret?.bind fun v => (Eval.valAsInt? v).map (·.2)
  | .intLit v => some v
  | .nullPtr => none
  | .add a b => do return (← evalSpecInt? args ret? a) + (← evalSpecInt? args ret? b)
  | .sub a b => do return (← evalSpecInt? args ret? a) - (← evalSpecInt? args ret? b)
  | .mul a b => do return (← evalSpecInt? args ret? a) * (← evalSpecInt? args ret? b)

def evalSpecPtr? (args : List Val) (ret? : Option Val) : SpecTerm → Option Val
  | .param idx _ => args[idx]?
  | .ret => ret?
  | .nullPtr => some .null
  | _ => none

def evalSpecPtrOnly? (args : List Val) (ret? : Option Val) (t : SpecTerm) : Option Val :=
  match evalSpecPtr? args ret? t with
  | some .null => some .null
  | some (.ptr b o s) => some (.ptr b o s)
  | some (.fnPtr sym sig) => some (.fnPtr sym sig)
  | _ => none

def specPtrEq : Val → Val → Prop
  | .null, .null => True
  | .ptr b1 o1 _, .ptr b2 o2 _ => b1 = b2 ∧ o1 = o2
  | .fnPtr s1 _, .fnPtr s2 _ => s1 = s2
  | _, _ => False

def interpSpecProp (m : Mem) (args : List Val) (ret? : Option Val) : SpecProp → Prop
  | .tt => True
  | .ff => False
  | .and p q => interpSpecProp m args ret? p ∧ interpSpecProp m args ret? q
  | .or p q => interpSpecProp m args ret? p ∨ interpSpecProp m args ret? q
  | .not p => ¬ interpSpecProp m args ret? p
  | .imp p q => interpSpecProp m args ret? p → interpSpecProp m args ret? q
  | .eq a b =>
      (∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia = ib) ∨
      (∃ pa pb, evalSpecPtrOnly? args ret? a = some pa ∧ evalSpecPtrOnly? args ret? b = some pb ∧ specPtrEq pa pb)
  | .ne a b =>
      (∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia ≠ ib) ∨
      (∃ pa pb, evalSpecPtrOnly? args ret? a = some pa ∧ evalSpecPtrOnly? args ret? b = some pb ∧ ¬ specPtrEq pa pb)
  | .lt a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia < ib
  | .le a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia ≤ ib
  | .gt a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia > ib
  | .ge a b => ∃ ia ib, evalSpecInt? args ret? a = some ia ∧ evalSpecInt? args ret? b = some ib ∧ ia ≥ ib
  | .readable p len => ∃ b off sub n bs,
      evalSpecPtr? args ret? p = some (.ptr b off sub) ∧
      (∃ iv, evalSpecInt? args ret? len = some iv ∧ 0 ≤ iv ∧ n = iv.toNat) ∧
      m.readBytes b off sub n = some bs ∧ (∀ mb ∈ bs, ∃ byte, mb = .byte byte)
  | .writable p len => ∃ b off sub blk n,
      evalSpecPtr? args ret? p = some (.ptr b off sub) ∧
      (∃ iv, evalSpecInt? args ret? len = some iv ∧ 0 ≤ iv ∧ n = iv.toNat) ∧
      m.blocks b = some blk ∧ blk.perm = .rw ∧ Mem.inSubBounds blk sub off n = true
  | .cstr p => ∃ b off sub len,
      evalSpecPtr? args ret? p = some (.ptr b off sub) ∧ m.strlenAt b off sub = some len
  | .posixArgv argcT argvT =>
    ∃ (argc : Int) (b : BlockId) (off : Int64) (sub : SubObj) (ablk : Block),
      evalSpecInt? args ret? argcT = some argc ∧
      0 ≤ argc ∧
      evalSpecPtr? args ret? argvT = some (.ptr b off sub) ∧
      m.blocks b = some ablk ∧ ablk.domain = .stack ∧
      (∀ i : Nat, i < argc.toNat →
        ∃ raw sb soff ssub slen sblk,
          m.readBytes b (Int64.ofInt (off.toInt + (i * 8 : Int))) sub 8 = some raw ∧
          Mem.decodePtr raw = some (.ptr sb soff ssub) ∧
          m.blocks sb = some sblk ∧ sblk.domain = .stack ∧
          m.strlenAt sb soff ssub = some slen) ∧
      (∃ raw,
        m.readBytes b (Int64.ofInt (off.toInt + (argc.toNat * 8 : Int))) sub 8 = some raw ∧
        Mem.decodePtr raw = some .null)

end Semantics
