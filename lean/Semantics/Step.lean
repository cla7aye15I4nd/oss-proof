import Core.IR
import Core.Contract
import Semantics.Eval

/-!
# Small-Step Core-IR Operational Semantics (`Semantics.Step`)

Part of the private `Semantics/` layer. Upper proofs NEVER import or unfold `Step`.
Covers the full Core-IR statement set (`skip`, `seq`, `setLocal`, `load`, `store`,
`call` internal & external, `ifElse`, `whileLoop`, `break`, `continue`, `goto`/`label`,
`return`) with strict C11/POSIX UB checks:
- Indirect and direct calls verify exact function-pointer signature compatibility;
- `INT_MIN % -1` steps to UB (checked via `IntKind.inRange` on `a / b` for both `/` and `%`);
- Narrow integer `setLocal` assignments truncate strictly to target declared width;
- `ptrAdd`, `fieldAddr`, `load`, and `store` enforce subobject bounds (`SubObj`);
- Pointer equality checks block liveness under `strictPtrEqLiveness`;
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

def evalPtrAdd (pol : SemPolicy) (tags : TypeEnv) (m : Mem) (p : Val) (elemTy : CTy) (idx : Int) :
    Option Val :=
  evalPtrAddWith pol (fun b => (m.blocks b).map (·.size)) (sizeofTy tags elemTy) p idx

def evalExpr (pol : SemPolicy) (prog : Program) (locals : LocalEnv) (addrLocals : LocalAddrEnv)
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
    let v ← evalExpr pol prog locals addrLocals globals m a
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
    let v1 ← evalExpr pol prog locals addrLocals globals m l
    let v2 ← evalExpr pol prog locals addrLocals globals m r
    match v1, v2 with
    | .ptr _ _ _, .ptr _ _ _ | .ptr _ _ _, .null | .null, .ptr _ _ _
    | .null, .null | .fnPtr _ _, .fnPtr _ _ | .fnPtr _ _, .null | .null, .fnPtr _ _ =>
      evalPtrCmpWith pol (fun b => (m.blocks b).isSome) false op v1 v2
    | .flt a, .flt b => evalFloatBinary op a b
    | _, _ => evalIntBinary op v1 v2
  | .ptrAdd base elemTy idx => do
    let vp ← evalExpr pol prog locals addrLocals globals m base
    let vi ← evalExpr pol prog locals addrLocals globals m idx
    let (_, n) ← valAsInt? vi
    evalPtrAdd pol prog.tags m vp elemTy n
  | .ptrDiff lhs rhs elemTy => do
    let v1 ← evalExpr pol prog locals addrLocals globals m lhs
    let v2 ← evalExpr pol prog locals addrLocals globals m rhs
    match v1, v2 with
    | .null, .null => if pol.allowC2yZeroLen then some (.int .i64 0) else none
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
    let vp ← evalExpr pol prog locals addrLocals globals m base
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
    let v ← evalExpr pol prog locals addrLocals globals m inner
    match target.unqual, k.bits == 64, v with
    | .ptr _, true, .null => some .null
    | .ptr _, true, .ptr b o s => some (.ptr b o s)
    | _, _, _ => evalCastMem m (.int k) v >>= evalCastMem m target
  | .cast target arg => do
    let v ← evalExpr pol prog locals addrLocals globals m arg
    evalCastMem m target v
  | .vaArg _ _ => none

def evalExprList (pol : SemPolicy) (prog : Program) (locals : LocalEnv) (addrLocals : LocalAddrEnv)
    (globals : GlobalAddrEnv) (m : Mem) : List Expr → Option (List Val)
  | [] => some []
  | e :: es => do
    let v ← evalExpr pol prog locals addrLocals globals m e
    let vs ← evalExprList pol prog locals addrLocals globals m es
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
    | _ => do let v ← evalExpr {} prog [] [] globals m (.strLit bs); Mem.encodeVal ty (← evalCast ty v)
  | .expr e => do let v ← evalExpr {} prog [] [] globals m e; Mem.encodeVal ty (← evalCast ty v)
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
        | .expr e => do match (← evalCast fl.ty (← evalExpr {} prog [] [] globals m e)) with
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

/-- Full small-step operational semantics over Core-IR. -/
inductive Step (prog : Program) (pol : SemPolicy) (ext : ExtHandler) :
    RunState → RunState → Prop where
  | empty_frames_ub {s globals m os} : Step prog pol ext (.running s [] globals m os) .ub
  | skip_stmt {sNext restItems fr rest globals m os} (hrest : fr.rest = .stmt sNext :: restItems) :
      Step prog pol ext (.running .skip (fr :: rest) globals m os) (.running sNext ({ fr with rest := restItems } :: rest) globals m os)
  | skip_loop {c b restItems fr rest globals m os} (hrest : fr.rest = .loop c b :: restItems) :
      Step prog pol ext (.running .skip (fr :: rest) globals m os) (.running (.whileLoop c b) ({ fr with rest := restItems } :: rest) globals m os)
  | skip_switchBreak {restItems fr rest globals m os} (hrest : fr.rest = .switchBreak :: restItems) :
      Step prog pol ext (.running .skip (fr :: rest) globals m os) (.running .skip ({ fr with rest := restItems } :: rest) globals m os)
  | skip_exitScope {blks names prevLoc prevAddr prevTys restItems fr rest globals m os}
      (hrest : fr.rest = .exitScope blks names prevLoc prevAddr prevTys :: restItems) :
      Step prog pol ext (.running .skip (fr :: rest) globals m os)
        (.running .skip ({ fr with locals := Eval.restoreScopeLocals names prevLoc fr.locals, addrLocals := prevAddr, localTys := prevTys, stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := restItems } :: rest) globals (m.freeStack blks) os)
  | skip_return_top {fr rv globals m os} (hrest : fr.rest = [])
      (hret : (fr.retTy.isVoid = true ∧ rv = .void) ∨ (fr.fnSym = ⟨none, "main"⟩ ∧ fr.retTy = .int .i32 ∧ rv = .int .i32 0)) :
      Step prog pol ext (.running .skip [fr] globals m os) (.returned rv (m.freeStack fr.stackBlks).popFrame os)
  | skip_return_nested {fr caller rest globals m os} (hrest : fr.rest = []) (hvoid : fr.retTy.isVoid = true) (hndst : fr.retDst? = none) :
      Step prog pol ext (.running .skip (fr :: caller :: rest) globals m os) (.running .skip (caller :: rest) globals (m.freeStack fr.stackBlks).popFrame os)
  | skip_ub {fr rest globals m os} (hrest : fr.rest = [])
      (hbad : (fr.retTy.isVoid = false ∧ !(rest.isEmpty && fr.fnSym == ⟨none, "main"⟩ && fr.retTy == .int .i32)) ∨ (rest ≠ [] ∧ fr.retDst?.isSome = true)) :
      Step prog pol ext (.running .skip (fr :: rest) globals m os) .ub
  | seq {s1 s2 fr rest globals m os} :
      Step prog pol ext (.running (.seq s1 s2) (fr :: rest) globals m os) (.running s1 ({ fr with rest := .stmt s2 :: fr.rest } :: rest) globals m os)
  | scope_enter {decls body base addr' newBlks m' fr rest globals m os}
      (hloc : allocStackLocals prog.tags m base 0 decls fr.addrLocals [] = some (addr', newBlks, m')) :
      Step prog pol ext (.running (.scope decls body) (fr :: rest) globals m os)
        (.running body ({ fr with locals := fr.locals.filter (fun p => !((decls.map (·.name)).contains p.1)), localTys := decls.map (fun d => (d.name, d.ty)) ++ fr.localTys, addrLocals := addr', stackBlks := newBlks ++ fr.stackBlks, rest := .exitScope newBlks (decls.map (·.name)) fr.locals fr.addrLocals fr.localTys :: fr.rest } :: rest) globals m' os)
  | scope_ub {decls body fr rest globals m os}
      (hbad : ¬ ∃ base addr' newBlks m', allocStackLocals prog.tags m base 0 decls fr.addrLocals [] = some (addr', newBlks, m')) :
      Step prog pol ext (.running (.scope decls body) (fr :: rest) globals m os) .ub
  | setLocal_ok {name rhs v locals' fr rest globals m os}
      (he : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m rhs = some v)
      (hset : Eval.setLocalTyped fr.localTys fr.locals name v = some locals') :
      Step prog pol ext (.running (.setLocal name rhs) (fr :: rest) globals m os) (.running .skip ({ fr with locals := locals' } :: rest) globals m os)
  | setLocal_ub {name rhs fr rest globals m os}
      (hbad : (Eval.evalExpr pol prog fr.locals fr.addrLocals globals m rhs).bind (Eval.setLocalTyped fr.localTys fr.locals name) = none) :
      Step prog pol ext (.running (.setLocal name rhs) (fr :: rest) globals m os) .ub
  | load_ok {dst addr ty b off sub v locals' fr rest globals m os}
      (ha : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m addr = some (.ptr b off sub))
      (hrd : m.readTyped prog.tags b off sub ty = some v) (hset : Eval.setLocalTyped fr.localTys fr.locals dst v = some locals') :
      Step prog pol ext (.running (.load dst addr ty) (fr :: rest) globals m os) (.running .skip ({ fr with locals := locals' } :: rest) globals m os)
  | load_ub {dst addr ty fr rest globals m os}
      (hbad : ¬ ∃ b off sub v locals', Eval.evalExpr pol prog fr.locals fr.addrLocals globals m addr = some (.ptr b off sub) ∧
        m.readTyped prog.tags b off sub ty = some v ∧ Eval.setLocalTyped fr.localTys fr.locals dst v = some locals') :
      Step prog pol ext (.running (.load dst addr ty) (fr :: rest) globals m os) .ub
  | store_ok {addr ty val b off sub v v' m' fr rest globals m os}
      (ha : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m addr = some (.ptr b off sub))
      (hv : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m val = some v)
      (hc : Eval.evalCast ty v = some v') (hwr : m.writeTyped prog.tags b off sub ty v' = some m') :
      Step prog pol ext (.running (.store addr ty val) (fr :: rest) globals m os) (.running .skip (fr :: rest) globals m' os)
  | store_ub {addr ty val fr rest globals m os}
      (hbad : ¬ ∃ b off sub v v' m', Eval.evalExpr pol prog fr.locals fr.addrLocals globals m addr = some (.ptr b off sub) ∧
        Eval.evalExpr pol prog fr.locals fr.addrLocals globals m val = some v ∧ Eval.evalCast ty v = some v' ∧ m.writeTyped prog.tags b off sub ty v' = some m') :
      Step prog pol ext (.running (.store addr ty val) (fr :: rest) globals m os) .ub
  | loadBitfield_ok {dst base tag fld b off sub fl v locals' fr rest globals m os}
      (ha : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m base = some (.ptr b off sub))
      (hfl : fieldLayout? prog.tags tag fld = some fl) (hrd : m.readBitfield b off sub fl = some v)
      (hset : Eval.setLocalTyped fr.localTys fr.locals dst v = some locals') :
      Step prog pol ext (.running (.loadBitfield dst base tag fld) (fr :: rest) globals m os) (.running .skip ({ fr with locals := locals' } :: rest) globals m os)
  | loadBitfield_ub {dst base tag fld fr rest globals m os}
      (hbad : ¬ ∃ b off sub fl v locals', Eval.evalExpr pol prog fr.locals fr.addrLocals globals m base = some (.ptr b off sub) ∧
        fieldLayout? prog.tags tag fld = some fl ∧ m.readBitfield b off sub fl = some v ∧ Eval.setLocalTyped fr.localTys fr.locals dst v = some locals') :
      Step prog pol ext (.running (.loadBitfield dst base tag fld) (fr :: rest) globals m os) .ub
  | storeBitfield_ok {base tag fld val b off sub fl v v' m' fr rest globals m os}
      (ha : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m base = some (.ptr b off sub))
      (hfl : fieldLayout? prog.tags tag fld = some fl) (hv : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m val = some v)
      (hc : Eval.evalCast fl.ty v = some v') (hwr : m.writeBitfield b off sub fl v' = some m') :
      Step prog pol ext (.running (.storeBitfield base tag fld val) (fr :: rest) globals m os) (.running .skip (fr :: rest) globals m' os)
  | storeBitfield_ub {base tag fld val fr rest globals m os}
      (hbad : ¬ ∃ b off sub fl v v' m', Eval.evalExpr pol prog fr.locals fr.addrLocals globals m base = some (.ptr b off sub) ∧
        fieldLayout? prog.tags tag fld = some fl ∧ Eval.evalExpr pol prog fr.locals fr.addrLocals globals m val = some v ∧
        Eval.evalCast fl.ty v = some v' ∧ m.writeBitfield b off sub fl v' = some m') :
      Step prog pol ext (.running (.storeBitfield base tag fld val) (fr :: rest) globals m os) .ub
  | switch_ok {cond cases v k iv fr rest globals m os}
      (hc : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond = some v) (hi : Eval.valAsInt? v = some (k, iv)) :
      Step prog pol ext (.running (.switchStmt cond cases) (fr :: rest) globals m os)
        (.running (Eval.selectSwitchCase iv cases) ({ fr with rest := .switchBreak :: fr.rest } :: rest) globals m os)
  | switch_ub {cond cases fr rest globals m os}
      (hbad : (Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond).bind Eval.valAsInt? = none) :
      Step prog pol ext (.running (.switchStmt cond cases) (fr :: rest) globals m os) .ub
  | switchCase_ub {k? b next fr rest globals m os} : Step prog pol ext (.running (.switchCase k? b next) (fr :: rest) globals m os) .ub
  | if_true {cond t e v fr rest globals m os}
      (hc : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond = some v) (ht : Eval.isTruthy v = some true) :
      Step prog pol ext (.running (.ifElse cond t e) (fr :: rest) globals m os) (.running t (fr :: rest) globals m os)
  | if_false {cond t e v fr rest globals m os}
      (hc : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond = some v) (hf : Eval.isTruthy v = some false) :
      Step prog pol ext (.running (.ifElse cond t e) (fr :: rest) globals m os) (.running e (fr :: rest) globals m os)
  | if_ub {cond t e fr rest globals m os}
      (hbad : (Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond).bind Eval.isTruthy = none) :
      Step prog pol ext (.running (.ifElse cond t e) (fr :: rest) globals m os) .ub
  | while_true {cond b v fr rest globals m os}
      (hc : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond = some v) (ht : Eval.isTruthy v = some true) :
      Step prog pol ext (.running (.whileLoop cond b) (fr :: rest) globals m os) (.running b ({ fr with rest := .loop cond b :: fr.rest } :: rest) globals m os)
  | while_false {cond b v fr rest globals m os}
      (hc : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond = some v) (hf : Eval.isTruthy v = some false) :
      Step prog pol ext (.running (.whileLoop cond b) (fr :: rest) globals m os) (.running .skip (fr :: rest) globals m os)
  | while_ub {cond b fr rest globals m os}
      (hbad : (Eval.evalExpr pol prog fr.locals fr.addrLocals globals m cond).bind Eval.isTruthy = none) :
      Step prog pol ext (.running (.whileLoop cond b) (fr :: rest) globals m os) .ub
  | break_ok {rest' blks loc' addr' tys' fr rest globals m os}
      (hu : Eval.unwindBreak fr.rest fr.locals fr.addrLocals fr.localTys = some (rest', blks, loc', addr', tys')) :
      Step prog pol ext (.running .breakStmt (fr :: rest) globals m os)
        (.running .skip ({ fr with locals := loc', addrLocals := addr', localTys := tys', stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := rest' } :: rest) globals (m.freeStack blks) os)
  | break_ub {fr rest globals m os} (hu : Eval.unwindBreak fr.rest fr.locals fr.addrLocals fr.localTys = none) :
      Step prog pol ext (.running .breakStmt (fr :: rest) globals m os) .ub
  | continue_ok {c b rest' blks loc' addr' tys' fr rest globals m os}
      (hu : Eval.unwindContinue fr.rest fr.locals fr.addrLocals fr.localTys = some (c, b, rest', blks, loc', addr', tys')) :
      Step prog pol ext (.running .continueStmt (fr :: rest) globals m os)
        (.running (.whileLoop c b) ({ fr with locals := loc', addrLocals := addr', localTys := tys', stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := rest' } :: rest) globals (m.freeStack blks) os)
  | continue_ub {fr rest globals m os} (hu : Eval.unwindContinue fr.rest fr.locals fr.addrLocals fr.localTys = none) :
      Step prog pol ext (.running .continueStmt (fr :: rest) globals m os) .ub
  | label {lbl b fr rest globals m os} : Step prog pol ext (.running (.labelStmt lbl b) (fr :: rest) globals m os) (.running b (fr :: rest) globals m os)
  | goto_ok {lbl fn target k' blks loc' addr' tys' fr rest globals m os}
      (hfn : prog.findFn? fr.fnSym = some fn) (hlbl : Eval.findLabel lbl fn.body [] = some (target, k'))
      (hu : Eval.unwindAllScopes fr.rest fr.locals fr.addrLocals fr.localTys = (blks, loc', addr', tys')) :
      Step prog pol ext (.running (.gotoStmt lbl) (fr :: rest) globals m os)
        (.running target ({ fr with locals := loc', addrLocals := addr', localTys := tys', stackBlks := fr.stackBlks.filter (fun b => !(blks.contains b)), rest := k' } :: rest) globals (m.freeStack blks) os)
  | goto_ub {lbl fr rest globals m os} (hbad : ((prog.findFn? fr.fnSym).bind (fun fn => Eval.findLabel lbl fn.body [])) = none) :
      Step prog pol ext (.running (.gotoStmt lbl) (fr :: rest) globals m os) .ub
  | call_internal {dst? callee argExprs sym sig fn argVals coerced base m1 addrLocs sBlks m2 fr rest globals m os}
      (hcal : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m callee = some (.fnPtr sym sig))
      (hargs : Eval.evalExprList pol prog fr.locals fr.addrLocals globals m argExprs = some argVals)
      (hfn : prog.findFn? sym = some fn)
      (hsig : sig.unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic)
      (hco : Eval.coerceArgs (fn.params.map (·.2)) fn.variadic argVals = some coerced)
      (hpush : m.pushFrame = some m1)
      (hloc : allocStackLocals prog.tags m1 base 0 fn.locals [] [] = some (addrLocs, sBlks, m2)) :
      Step prog pol ext (.running (.call dst? callee argExprs) (fr :: rest) globals m os)
        (.running fn.body (Frame.mk fn.sym fn.retTy (fn.params ++ fn.locals.map (fun d => (d.name, d.ty)))
            ((fn.params.map (·.1)).zip (coerced.take fn.params.length)) addrLocs sBlks dst? [] :: fr :: rest) globals m2 os)
  | call_ext {dst? callee argExprs sym sig rty ptys va argVals coerced out fr rest globals m os}
      (hcal : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m callee = some (.fnPtr sym sig))
      (hargs : Eval.evalExprList pol prog fr.locals fr.addrLocals globals m argExprs = some argVals)
      (hnfn : prog.findFn? sym = none) (hsig : sig.unqual = .fnPtr rty ptys va)
      (hco : Eval.coerceArgs ptys va argVals = some coerced) (hext : ext pol sym.name coerced m os out) :
      Step prog pol ext (.running (.call dst? callee argExprs) (fr :: rest) globals m os)
        (match out with
         | .ub => .ub
         | .ok rv m' os' => match dst? with
           | none => .running .skip (fr :: rest) globals m' os'
           | some d => match Eval.setLocalTyped fr.localTys fr.locals d rv with
             | some loc' => .running .skip ({ fr with locals := loc' } :: rest) globals m' os' | none => .ub)
  | call_ub {dst? callee argExprs fr rest globals m os}
      (hbad : ¬ ∃ sym sig argVals,
        Eval.evalExpr pol prog fr.locals fr.addrLocals globals m callee = some (.fnPtr sym sig) ∧
        Eval.evalExprList pol prog fr.locals fr.addrLocals globals m argExprs = some argVals ∧
        ((∃ fn coerced m1 base addrLocs sBlks m2, prog.findFn? sym = some fn ∧
          sig.unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic ∧
          Eval.coerceArgs (fn.params.map (·.2)) fn.variadic argVals = some coerced ∧
          m.pushFrame = some m1 ∧
          allocStackLocals prog.tags m1 base 0 fn.locals [] [] = some (addrLocs, sBlks, m2)) ∨
         (∃ rty ptys va coerced, prog.findFn? sym = none ∧
          sig.unqual = .fnPtr rty ptys va ∧
          Eval.coerceArgs ptys va argVals = some coerced))) :
      Step prog pol ext (.running (.call dst? callee argExprs) (fr :: rest) globals m os) .ub
  | return_top_ok {val? rv fr globals m os}
      (hret : match val? with
        | none => fr.retTy.isVoid = true ∧ rv = .void
        | some e => ∃ v, Eval.evalExpr pol prog fr.locals fr.addrLocals globals m e = some v ∧
          Eval.evalCast fr.retTy v = some rv) :
      Step prog pol ext (.running (.returnStmt val?) [fr] globals m os)
        (.returned rv (m.freeStack fr.stackBlks).popFrame os)
  | return_nested_ok {val? rv locals' fr caller rest globals m os}
      (hret : match val? with
        | none => fr.retTy.isVoid = true ∧ rv = .void
        | some e => ∃ v, Eval.evalExpr pol prog fr.locals fr.addrLocals globals m e = some v ∧
          Eval.evalCast fr.retTy v = some rv)
      (hbind : match fr.retDst? with
        | none => locals' = caller.locals
        | some d => Eval.setLocalTyped caller.localTys caller.locals d rv = some locals') :
      Step prog pol ext (.running (.returnStmt val?) (fr :: caller :: rest) globals m os)
        (.running .skip ({ caller with locals := locals' } :: rest) globals
          (m.freeStack fr.stackBlks).popFrame os)
  | return_ub {val? fr rest globals m os}
      (hbad : ¬ ∃ rv,
        (match val? with
         | none => fr.retTy.isVoid = true ∧ rv = .void
         | some e => ∃ v, Eval.evalExpr pol prog fr.locals fr.addrLocals globals m e = some v ∧
           Eval.evalCast fr.retTy v = some rv) ∧
        (match rest, fr.retDst? with
         | caller :: _, some d => (Eval.setLocalTyped caller.localTys caller.locals d rv).isSome = true
         | _, _ => True)) :
      Step prog pol ext (.running (.returnStmt val?) (fr :: rest) globals m os) .ub

inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Star R x x
  | tail {x y z : α} : Star R x y → R y z → Star R x z

/-- Memory-safety, UB-freedom, and non-stuck progress: no reachable state is `.ub`,
and every non-returned reachable state can take a `Step`. -/
def Safe (prog : Program) (pol : SemPolicy) (ext : ExtHandler) (s0 : RunState) : Prop :=
  ∀ s', Star (Step prog pol ext) s0 s' →
    ¬ s'.isUB ∧ (s'.isReturned = true ∨ ∃ s'', Step prog pol ext s' s'')

/-- C ABI runtime value typing predicate (values passed at function boundaries match their declared C types). -/
def ValHasCTy (ty : CTy) (v : Val) : Prop :=
  match ty.unqual, v with
  | .void, .void => True
  | .bool, .bool _ => True
  | .int k, .int k' _ => k = k'
  | .flt k, .flt f => f.kind = k
  | .ptr _, .null => True
  | .ptr _, .ptr _ _ _ => True
  | .fnPtr _ _ _, .null => True
  | .fnPtr r ps va, .fnPtr _ sig => sig.unqual = .fnPtr r ps va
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
