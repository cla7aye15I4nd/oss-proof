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
- `free` enforces `AllocDomain` and calls enforce `stackDepth < maxStackDepth`;
- A signal the oracle delivers runs its installed handler before the next statement (`deliverSignal`);
  while a handler runs, `sigCtxOk` confines it to its own storage and async-signal-safe externals.
-/

namespace Semantics

open Core

abbrev LocalEnv := Std.TreeMap String Val
abbrev LocalTyEnv := Std.TreeMap String CTy
abbrev LocalAddrEnv := Std.TreeMap String (BlockId × CTy)
abbrev GlobalAddrEnv := Std.TreeMap SymRef (BlockId × CTy)

/-- Control continuation stack item inside an active call frame. -/
inductive ContItem where
  | stmt (s : Stmt)
  | loop (cond : Expr) (body : Stmt)
  | switchBreak
  | exitScope (blks : List BlockId) (scopeNames : List String)
      (prevLocals : LocalEnv) (prevAddr : LocalAddrEnv) (prevTys : LocalTyEnv) (body : Stmt)
  deriving Inhabited

structure Frame where
  fnSym : SymRef
  retTy : CTy
  localTys : LocalTyEnv
  locals : LocalEnv
  addrLocals : LocalAddrEnv
  stackBlks : List BlockId
  retDst? : Option String
  rest : List ContItem
  vaArgs : Option (List Val) := none
  retCb? : Option (Option String × (Val → Mem → OSState → ExtOutcome)) := none

inductive RunState where
  | running (stmt : Stmt) (frames : List Frame) (globals : GlobalAddrEnv) (m : Mem) (os : OSState)
  | returned (v : Val) (m : Mem) (os : OSState)
  | ub
  | exited (code : Int) (m : Mem) (os : OSState) -- an external call ended the program; final, not UB and not a return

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
    if k.bits == 64 then do let blk ← m.blocks b; return ofIntCast k ((blk.baseAddr : Int) + o.toInt)
    else none
  | _, _ => evalCast target v

def isFlexField (tags : TypeEnv) (tag fld : String) (fl : FieldLayout) (offNat subHi : Nat) : Bool :=
  match lookupRecord? tags tag with
  | some r =>
    if r.isUnion then
      match fl.ty.unqual with | .array _ 0 | .array _ 1 => true | _ => false
    else
      r.fields.getLast?.map (·.name) == some fld &&
      match fl.ty.unqual with
      | .array _ 0 | .array _ 1 => true
      | .unionTy utag =>
        match lookupRecord? tags utag with
        | some ur => ur.fields.any (fun uf => match uf.ty.unqual with | .array _ 0 | .array _ 1 => true | _ => false)
        | none => false
      | .structTy _ => offNat + r.size < subHi
      | _ => false
  | none => false

def evalPtrAdd (tags : TypeEnv) (m : Mem) (p : Val) (elemTy : CTy) (idx : Int) : Option Val :=
  evalPtrAddWith (fun b => (m.blocks b).map (·.size)) (sizeofTy tags elemTy) p idx

def evalExpr (prog : Program) (locals : LocalEnv) (addrLocals : LocalAddrEnv)
    (globals : GlobalAddrEnv) (m : Mem) : Expr → Option Val
  | .intLit k v => ofIntExact k v
  | .fltLit k bits => some (.flt ⟨k, bits⟩)
  | .nullPtr _ => some .null
  | .var name _ => locals[name]?
  | .addrOfLocal name _ => do let (b, _) ← addrLocals[name]?; let blk ← m.blocks b; return .ptr b 0 (Mem.fullSubObj blk)
  | .addrOfGlobal sym _ => do let (b, _) ← globals[sym]?; let blk ← m.blocks b; return .ptr b 0 (Mem.fullSubObj blk)
  | .addrOfFn sym r ps va => some (.fnPtr sym (.fnPtr r ps va))
  | .strLit bs => do let b ← m.strPool bs; let blk ← m.blocks b; return .ptr b 0 (Mem.fullSubObj blk)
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
      evalPtrCmpWith (fun b => (m.blocks b).map fun blk => (blk.baseAddr, blk.size)) op v1 v2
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
    guard (0 ≤ off.toInt && off.toInt.toNat < sub.hi)
    let newLo := off.toInt.toNat + fl.offset
    if isFlexField prog.tags tag fld fl off.toInt.toNat sub.hi then
      if hle : newLo ≤ sub.hi then
        guard (sub.lo ≤ newLo && sub.hi ≤ blk.size); return .ptr b (Int64.ofInt newLo) ⟨newLo, sub.hi, hle⟩
      else none
    else
      let span := match lookupRecord? prog.tags tag with
        | some r => if r.isUnion then min (sub.hi - newLo) (max r.size fsz) else fsz | none => fsz
      let newHi := newLo + span
      guard (sub.lo ≤ newLo && newHi ≤ sub.hi && newLo + fsz ≤ newHi && sub.hi ≤ blk.size)
      return .ptr b (Int64.ofInt newLo) ⟨newLo, newHi, Nat.le_add_right newLo span⟩
  | .cast target (.cast (.int k) inner) => do
    let v ← evalExpr prog locals addrLocals globals m inner
    match target.unqual, k.bits == 64, v with
    | .ptr _, true, .null => some .null
    | .ptr _, true, .ptr b o s => do let _ ← m.blocks b; some (.ptr b o s)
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

def localEnvOfList (ps : List (String × Val)) : LocalEnv :=
  ps.foldl (fun m p => m.insertIfNew p.1 p.2) {}

def localTyEnvOfList (ps : List (String × CTy)) : LocalTyEnv :=
  ps.foldl (fun m p => m.insertIfNew p.1 p.2) {}

def clearScopeLocals (names : List String) (loc : LocalEnv) : LocalEnv :=
  names.foldl (fun m n => m.erase n) loc

def pushLocalTys (decls : List LocalDecl) (tys : LocalTyEnv) : LocalTyEnv :=
  decls.foldr (fun d m => m.insert d.name d.ty) tys

/-- Assign local with strict declared-type cast (enforces narrow-type truncation). -/
def setLocalTyped (localTys : LocalTyEnv) (locals : LocalEnv) (name : String) (v : Val) :
    Option LocalEnv :=
  match localTys[name]? with
  | some ty => (evalCast ty v).map fun v' => locals.insert name v'
  | none => none

/-- Restore outer shadowed local bindings on block-scope exit while preserving updates to outer locals. -/
def restoreScopeLocals (scopeNames : List String) (prev cur : LocalEnv) : LocalEnv :=
  scopeNames.foldl (fun m n => match prev[n]? with | some v => m.insert n v | none => m.erase n) cur

def unwindBreak : List ContItem → LocalEnv → LocalAddrEnv → LocalTyEnv →
    Option (List ContItem × List BlockId × LocalEnv × LocalAddrEnv × LocalTyEnv)
  | [], _, _, _ => none
  | .loop _ _ :: rest, loc, addr, tys | .switchBreak :: rest, loc, addr, tys => some (rest, [], loc, addr, tys)
  | .stmt _ :: rest, loc, addr, tys => unwindBreak rest loc addr tys
  | .exitScope blks names prevLoc prevAddr prevTys _ :: rest, loc, _, _ =>
    (unwindBreak rest (restoreScopeLocals names prevLoc loc) prevAddr prevTys).map
      fun (r, bs, loc', addr', tys') => (r, blks ++ bs, loc', addr', tys')

def unwindContinue : List ContItem → LocalEnv → LocalAddrEnv → LocalTyEnv →
    Option (Expr × Stmt × List ContItem × List BlockId × LocalEnv × LocalAddrEnv × LocalTyEnv)
  | [], _, _, _ => none
  | .loop c b :: rest, loc, addr, tys => some (c, b, rest, [], loc, addr, tys)
  | .stmt _ :: rest, loc, addr, tys | .switchBreak :: rest, loc, addr, tys => unwindContinue rest loc addr tys
  | .exitScope blks names prevLoc prevAddr prevTys _ :: rest, loc, _, _ =>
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

private def bracedStrLit? : GlobalInit → GlobalInit → Option (List UInt8)
  | .expr (.strLit bs), .nil => some bs
  | _, _ => none

mutual
def evalGlobalInit (prog : Program) (globals : GlobalAddrEnv) (m : Mem) (ty : CTy) : GlobalInit → Option (List MemByte)
  | .zero | .nil => some (List.replicate (sizeofTy prog.tags ty.unqual) (.byte 0))
  | .expr (.strLit bs) =>
    match ty.unqual with
    | .array e n =>
      if e.unqual == .int .i8 || e.unqual == .int .u8 then some ((List.range n).map fun i => .byte (bs.getD i 0))
      else none
    | _ => do let v ← evalExpr prog {} {} globals m (.strLit bs); Mem.encodeVal ty (← evalCast ty v)
  | .expr e => do let v ← evalExpr prog {} {} globals m e; Mem.encodeVal ty (← evalCast ty v)
  | .unionField fname gi => do
    let .unionTy tag := ty.unqual | none
    let rec_ ← lookupRecord? prog.tags tag; let fl ← rec_.fields.find? (·.name == fname)
    return spliceBytes (List.replicate rec_.size (.byte 0)) 0 (← evalGlobalInit prog globals m fl.ty gi)
  | .cons h t => match ty.unqual with
    | .array elemTy n =>
      match bracedStrLit? h t with
      | some bs =>
        if elemTy.unqual == .int .i8 || elemTy.unqual == .int .u8 then
          some ((List.range n).map fun i => .byte (bs.getD i 0))
        else evalArrayInit prog globals m elemTy n (.cons h t)
      | none => evalArrayInit prog globals m elemTy n (.cons h t)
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
        | .expr e => do match (← evalCast fl.ty (← evalExpr prog {} {} globals m e)) with
          | .bool x => some (if x then 1 else 0) | .int _ bv => some bv.toNat | _ => none
        | _ => none
      evalStructInit prog globals m fs gs (spliceBits acc fl.offset bs bw rv)
    | none => do evalStructInit prog globals m fs gs (spliceBytes acc fl.offset (← evalGlobalInit prog globals m fl.ty g))
  | _, _, _ => none
end

/-- ELF `.data`/`.bss` + C99 `<stdio.h>` global initialization invariant at program entry. -/
def GlobalObjOk (prog : Program) (globals : GlobalAddrEnv) (m : Mem) (g : GlobalDef)
    (b : BlockId) (isStdio : Bool) : Prop :=
  globals[g.sym]? = some (b, g.ty) ∧
  ∃ blk, m.blocks b = some blk ∧
    blk.domain = .global ∧
    blk.perm = (if g.isConst then .ro else .rw) ∧
    blk.roRanges = (if g.isConst then [] else Mem.constFieldRanges prog.tags 0 g.ty) ∧
    blk.size = max 1 (sizeofTy prog.tags g.ty) ∧
    blk.align = max 1 (alignofTy prog.tags g.ty) ∧
    blk.baseAddr % blk.align = 0 ∧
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

/-- C17 §7.5p3: `errno` is a dedicated live 4-byte writable `int` object initialized to 0 at startup. -/
def ErrnoInitOk (globals : GlobalAddrEnv) (m : Mem) (os : OSState) : Prop :=
  (∀ (sym : SymRef) (b : BlockId) (ty : CTy), globals[sym]? = some (b, ty) → b ≠ os.errnoBlk) ∧
  ∃ blk, m.blocks os.errnoBlk = some blk ∧
    blk.domain = .global ∧ blk.perm = .rw ∧ blk.roRanges = [] ∧
    blk.size = 4 ∧ blk.align = 4 ∧ blk.baseAddr % 4 = 0 ∧
    ∀ i, i < 4 → blk.bytes i = .byte 0

end Eval

/-- Allocate address-taken stack locals at valid aligned disjoint base addresses. -/
def allocStackLocals (tags : TypeEnv) (m : Mem) (base : Nat → UInt64) (idx : Nat) :
    List LocalDecl → LocalAddrEnv → List BlockId → Option (LocalAddrEnv × List BlockId × Mem)
  | [], env, blks => some (env, blks, m)
  | d :: rest, env, blks =>
    if !d.isAddressTaken then allocStackLocals tags m base idx rest env blks
    else
      let sz := max 1 (sizeofTy tags d.ty)
      let al := max 1 (alignofTy tags d.ty)
      if hsz : sz < ptrDiffLimit then if hal : 0 < al then
        let ⟨ba, hpos, hba, hdisj⟩ := m.pickBase (base idx) sz al hal
        let (bid, m1) := m.allocArr sz al .rw .stack ba (Array.replicate sz .undef) Array.size_replicate hsz hal hpos hba hdisj
        allocStackLocals tags m1 base (idx + 1) rest (env.insert d.name (bid, d.ty)) (bid :: blks)
      else none else none

def allocStack (tags : TypeEnv) (m : Mem) (o : Oracle) (decls : List LocalDecl) (env : LocalAddrEnv) :
    Option (LocalAddrEnv × List BlockId × Mem) :=
  allocStackLocals tags m o.base 0 decls env []

/-- Locate `lbl` inside `s`, entering any intermediate `.scope` blocks (allocating uninit locals). -/
def findLabel (tags : TypeEnv) (base : Nat → UInt64) (lbl : String) (s : Stmt) (k : List ContItem)
    (loc : LocalEnv) (addr : LocalAddrEnv) (tys : LocalTyEnv) (sBlks : List BlockId) (m : Mem) :
    Option (Stmt × List ContItem × LocalEnv × LocalAddrEnv × LocalTyEnv × List BlockId × Mem) :=
  match s with
  | .labelStmt l b => if l == lbl then some (b, k, loc, addr, tys, sBlks, m) else findLabel tags base lbl b k loc addr tys sBlks m
  | .seq s1 s2 => findLabel tags base lbl s1 (.stmt s2 :: k) loc addr tys sBlks m <|> findLabel tags base lbl s2 k loc addr tys sBlks m
  | .scope decls b =>
    (allocStackLocals tags m base 0 decls addr []).bind fun (addr', newBlks, m') =>
      findLabel tags base lbl b (.exitScope newBlks (decls.map (·.name)) loc addr tys b :: k)
        (Eval.clearScopeLocals (decls.map (·.name)) loc) addr' (Eval.pushLocalTys decls tys) (newBlks ++ sBlks) m'
  | .ifElse _ t e => findLabel tags base lbl t k loc addr tys sBlks m <|> findLabel tags base lbl e k loc addr tys sBlks m
  | .whileLoop c b => findLabel tags base lbl b (.loop c b :: k) loc addr tys sBlks m
  | .switchStmt _ cs => findLabel tags base lbl cs (.switchBreak :: k) loc addr tys sBlks m
  | .switchCase _ b next => findLabel tags base lbl b (.stmt (Eval.flattenSwitch next) :: k) loc addr tys sBlks m <|> findLabel tags base lbl next k loc addr tys sBlks m
  | _ => none

/-- Resolve `goto lbl`: preserve any active enclosing `.scope` containing `lbl`; unwind inner scopes first. -/
def resolveGoto (prog : Program) (base : Nat → UInt64) (lbl : String) (fr : Frame) (m : Mem) :
    Option (Stmt × List ContItem × LocalEnv × LocalAddrEnv × LocalTyEnv × List BlockId × Mem) :=
  let rec walk : List ContItem → LocalEnv → LocalAddrEnv → LocalTyEnv → List BlockId → Mem →
      Option (Stmt × List ContItem × LocalEnv × LocalAddrEnv × LocalTyEnv × List BlockId × Mem)
    | [], loc, addr, tys, sBlks, curM =>
      (prog.findFn? fr.fnSym).bind fun fn => findLabel prog.tags base lbl fn.body [] loc addr tys sBlks curM
    | .exitScope blks names pLoc pAddr pTys body :: rest, loc, addr, tys, sBlks, curM =>
      findLabel prog.tags base lbl body (.exitScope blks names pLoc pAddr pTys body :: rest) loc addr tys sBlks curM <|>
      walk rest (Eval.restoreScopeLocals names pLoc loc) pAddr pTys (sBlks.filter (!blks.contains ·)) (curM.freeStack blks)
    | _ :: rest, loc, addr, tys, sBlks, curM => walk rest loc addr tys sBlks curM
  walk fr.rest fr.locals fr.addrLocals fr.localTys fr.stackBlks m

/-- Value of `return val?` in a function returning `retTy`, with `ev` evaluating expressions. -/
def returnVal? (ev : Expr → Option Val) (retTy : CTy) : Option Expr → Option Val
  | none => if retTy.isVoid then some .void else none
  | some e => (ev e).bind (Eval.evalCast retTy)

def isVaBuiltin (name : String) : Bool :=
  name == "__builtin_va_start" || name == "__builtin_va_copy" || name == "__builtin_va_end"

def setVaList (vs : List (BlockId × Int64 × List Val)) (k : BlockId × Int64) (args : List Val) :
    List (BlockId × Int64 × List Val) :=
  (k.1, k.2, args) :: vs.filter (fun e => !(e.1 == k.1 && e.2.1 == k.2))

def dropVaList (vs : List (BlockId × Int64 × List Val)) (k : BlockId × Int64) :
    List (BlockId × Int64 × List Val) :=
  vs.filter (fun e => !(e.1 == k.1 && e.2.1 == k.2))

def getVaList (vs : List (BlockId × Int64 × List Val)) (k : BlockId × Int64) : Option (List Val) :=
  (vs.find? (fun e => e.1 == k.1 && e.2.1 == k.2)).map (·.2.2)

/-- C17 §7.16.1.1p2 `va_arg` type compatibility check (signed/unsigned same-width, pointer/void*). -/
def vaArgMatch (tags : TypeEnv) (ty : CTy) (v : Val) : Option Val :=
  match ty.unqual, v with
  | .int k, .int k' bv =>
    if k == k' then some v
    else if k.bits == k'.bits then
      if k.signed then if k.inRange (bv.toNat : Int) then some (.int k (BitVec.ofInt k.bits (bv.toNat : Int))) else none
      else if 0 ≤ bv.toInt then some (.int k (BitVec.ofInt k.bits bv.toInt)) else none
    else none
  | .flt k, .flt f => if f.kind == k then some v else none
  | .ptr _, .null => some .null
  | .ptr _, .ptr b o s => some (.ptr b o s)
  | .ptr elem, .fnPtr sym sig => if elem.unqual.isVoid then some (.fnPtr sym sig) else none
  | .fnPtr _ _ _, .null => some .null
  | .fnPtr r ps va, .fnPtr sym sig => if sig.unqual == .fnPtr r ps va then some (.fnPtr sym sig) else none
  | .structTy _, .agg bs | .unionTy _, .agg bs => if bs.length == sizeofTy tags ty.unqual then some (.agg bs) else none
  | _, _ => none

def stepVaBuiltin (name : String) (args : List Val) (vaArgs? : Option (List Val)) (m : Mem) (os : OSState) :
    Option OSState :=
  match name, args, vaArgs? with
  | "__builtin_va_start", .ptr b off _ :: _, some va =>
    if (m.blocks b).isSome then some { os with vaLists := setVaList os.vaLists (b, off) va } else none
  | "__builtin_va_copy", [.ptr db doff _, .ptr sb soff _], _ =>
    if (m.blocks db).isSome && (m.blocks sb).isSome then
      (getVaList os.vaLists (sb, soff)).map fun va => { os with vaLists := setVaList os.vaLists (db, doff) va }
    else none
  | "__builtin_va_end", [.ptr b off _], _ =>
    if (m.blocks b).isSome && (getVaList os.vaLists (b, off)).isSome then
      some { os with vaLists := dropVaList os.vaLists (b, off) }
    else none
  | _, _, _ => none

def applyExtOutcome (prog : Program) (o : Oracle) (dst? : Option String) (fr : Frame)
    (rest : List Frame) (globals : GlobalAddrEnv) : ExtOutcome → RunState
  | .ub => .ub
  | .exit c m' os' => .exited c m' os'
  | .ok rv m' os' =>
    match dst? with
    | none => .running .skip (fr :: rest) globals m' os'
    | some d =>
      match Eval.setLocalTyped fr.localTys fr.locals d rv with
      | some loc' => .running .skip ({ fr with locals := loc' } :: rest) globals m' os'
      | none => .ub
  | .callFn (.fnPtr sym sig) cbArgs m' os' resume =>
    match prog.findFn? sym with
    | some fn =>
      if sig.unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic then
        match Eval.coerceArgs (fn.params.map (·.2)) fn.variadic cbArgs, m'.pushFrame with
        | some coerced, some m1 =>
          match allocStack prog.tags m1 o fn.locals {} with
          | some (addrLocs, sBlks, m2) =>
            .running fn.body ({
              fnSym := fn.sym, retTy := fn.retTy
              localTys := Eval.localTyEnvOfList (fn.params ++ fn.locals.map (fun d => (d.name, d.ty)))
              locals := Eval.localEnvOfList ((fn.params.map (·.1)).zip (coerced.take fn.params.length))
              addrLocals := addrLocs, stackBlks := sBlks, retDst? := none, rest := []
              vaArgs := if fn.variadic then some (coerced.drop fn.params.length) else none
              retCb? := some (dst?, resume) } :: fr :: rest) globals m2 os'
          | none => .ub
        | _, _ => .ub
      else .ub
    | none => .ub
  | .callFn _ _ _ _ _ => .ub

/-- Externals a signal handler may call: the POSIX async-signal-safe functions the model admits. -/
def asyncSignalSafe : List String := ["abort", "_Exit", "_exit", "write"]

/-- The externals that install signal handlers (`OSState.sealSig`). -/
def isSigExt (name : String) : Bool := name == "signal" || name == "sigaction"

/-- Asynchronous delivery of signal `n` before `stmt`. `none`: `n` has no installed handler, or its
handler is already running. Otherwise the handler, which must be a program function `void (int)`
(anything else is UB), is called with argument `n` like an ordinary call; `stmt` stays on the
interrupted frame's continuation and runs after the handler returns, which pops `sigActive`. -/
def deliverSignal (prog : Program) (o : Oracle) (n : Int) (stmt : Stmt) (fr : Frame) (rest : List Frame)
    (globals : GlobalAddrEnv) (m : Mem) (os : OSState) : Option RunState :=
  if os.sigActive.any (·.1 == n) then none
  else (os.sigHandlers.lookup n).map fun h =>
    match h with
    | .fnPtr _ sig =>
      if sig.unqual = .fnPtr .void [.int .i32] false then
        applyExtOutcome prog o none { fr with rest := .stmt stmt :: fr.rest } rest globals
          (.callFn h [.int .i32 (BitVec.ofInt 32 n)] m { os with sigActive := (n, m.nextBlock) :: os.sigActive }
            fun _ m' os' => .ok .void m' { os' with sigActive := os'.sigActive.tail })
      else .ub
    | _ => .ub

/-- ISO C 7.14.1.1p5 and POSIX async-signal-safety, checked on `stmt` while a signal handler runs:
a `load`, `store` or `va_list` operation may only touch a block created since the outermost running
handler was entered, and an external call must be in `asyncSignalSafe`, with every pointer argument
into such a block or into a read-only one. -/
def sigCtxOk (prog : Program) (stmt : Stmt) (fr : Frame) (globals : GlobalAddrEnv) (m : Mem) (os : OSState) : Bool :=
  match os.sigActive.getLast? with
  | none => true
  | some (_, lim) =>
    let ev := Eval.evalExpr prog fr.locals fr.addrLocals globals m
    let own (ro : Bool) (e : Expr) : Bool :=
      match ev e with
      | some (.ptr b _ _) => lim ≤ b || (ro && (m.blocks b).any (·.perm == .ro))
      | _ => true
    match stmt with
    | .load _ addr _ | .store addr _ _ | .loadBitfield _ addr _ _ | .storeBitfield addr _ _ _
    | .setLocal _ (.vaArg addr _) => own false addr
    | .call _ callee args =>
      match ev callee with
      | some (.fnPtr sym _) =>
        (prog.findFn? sym).isSome || (isVaBuiltin sym.name && args.all (own false))
          || (asyncSignalSafe.contains sym.name && args.all (own true))
      | _ => true
    | _ => true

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
    | .exitScope blks names prevLoc prevAddr prevTys _ :: items =>
      unwound .skip items blks (Eval.restoreScopeLocals names prevLoc fr.locals) prevAddr prevTys
    | [] =>
      let m' := (m.freeStack fr.stackBlks).popFrame
      match rest, fr.retCb? with
      | [], _ =>
        if fr.retTy.isVoid then .returned .void m' os
        else if fr.fnSym = ⟨none, "main"⟩ ∧ fr.retTy = .int .i32 then .returned (.int .i32 0) m' os
        else .ub
      | caller :: rs, some (origDst?, resume) =>
        if fr.retTy.isVoid then applyExtOutcome prog o origDst? caller rs globals (resume .void m' os) else .ub
      | caller :: rs, none => if fr.retTy.isVoid ∧ fr.retDst? = none then .running .skip (caller :: rs) globals m' os else .ub
  | .seq s1 s2 => .running s1 ({ fr with rest := .stmt s2 :: fr.rest } :: rest) globals m os
  | .scope decls body =>
    match allocStack prog.tags m o decls fr.addrLocals with
    | some (addr', newBlks, m') =>
      .running body ({ fr with locals := Eval.clearScopeLocals (decls.map (·.name)) fr.locals, localTys := Eval.pushLocalTys decls fr.localTys, addrLocals := addr', stackBlks := newBlks ++ fr.stackBlks, rest := .exitScope newBlks (decls.map (·.name)) fr.locals fr.addrLocals fr.localTys body :: fr.rest } :: rest) globals m' os
    | none => .ub
  | .setLocal name (.vaArg apExpr ty) =>
    match ev apExpr with
    | some (.ptr b off _) =>
      if (m.blocks b).isSome then
        match getVaList os.vaLists (b, off) with
        | some (v :: vs) =>
          match (vaArgMatch prog.tags ty v).bind (Eval.setLocalTyped fr.localTys fr.locals name) with
          | some loc' => .running .skip ({ fr with locals := loc' } :: rest) globals m { os with vaLists := setVaList os.vaLists (b, off) vs }
          | none => .ub
        | _ => .ub
      else .ub
    | _ => .ub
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
  | .sealLocal name =>
    match fr.addrLocals[name]? with
    | some (b, ty) =>
      match m.sealConst prog.tags b ty with
      | some m' => .running .skip (fr :: rest) globals m' os
      | none => .ub
    | none => .ub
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
    match resolveGoto prog o.base lbl fr m with
    | some (target, k', loc', addr', tys', sBlks', m') =>
      .running target ({ fr with locals := loc', addrLocals := addr', localTys := tys', stackBlks := sBlks', rest := k' } :: rest) globals m' os
    | none => .ub
  | .call dst? callee argExprs =>
    match ev callee, Eval.evalExprList prog fr.locals fr.addrLocals globals m argExprs with
    | some (.fnPtr sym sig), some argVals =>
      match prog.findFn? sym with
      | some fn =>
        if sig.unqual = .fnPtr fn.retTy (fn.params.map (·.2)) fn.variadic then
          match Eval.coerceArgs (fn.params.map (·.2)) fn.variadic argVals, m.pushFrame with
          | some coerced, some m1 =>
            match allocStack prog.tags m1 o fn.locals {} with
            | some (addrLocs, sBlks, m2) =>
              .running fn.body (Frame.mk fn.sym fn.retTy (Eval.localTyEnvOfList (fn.params ++ fn.locals.map (fun d => (d.name, d.ty))))
                (Eval.localEnvOfList ((fn.params.map (·.1)).zip (coerced.take fn.params.length))) addrLocs sBlks dst? []
                (if fn.variadic then some (coerced.drop fn.params.length) else none) none :: fr :: rest) globals m2 os
            | none => .ub
          | _, _ => .ub
        else .ub
      | none =>
        match sig.unqual with
        | .fnPtr _ ptys va =>
          match Eval.coerceArgs ptys va argVals with
          | some coerced =>
            if isVaBuiltin sym.name then
              match dst?, stepVaBuiltin sym.name coerced fr.vaArgs m os with
              | none, some os' => .running .skip (fr :: rest) globals m os'
              | _, _ => .ub
            else applyExtOutcome prog o dst? fr rest globals ((ext o sym.name coerced m os).sealSig (isSigExt sym.name) os)
          | none => .ub
        | _ => .ub
    | _, _ => .ub
  | .returnStmt val? =>
    match returnVal? ev fr.retTy val?, rest, fr.retCb? with
    | none, _, _ => .ub
    | some rv, [], _ => .returned rv (m.freeStack fr.stackBlks).popFrame os
    | some rv, caller :: rs, some (origDst?, resume) =>
      applyExtOutcome prog o origDst? caller rs globals (resume rv (m.freeStack fr.stackBlks).popFrame os)
    | some rv, caller :: rs, none =>
      match fr.retDst? with
      | none => .running .skip (caller :: rs) globals (m.freeStack fr.stackBlks).popFrame os
      | some d =>
        match Eval.setLocalTyped caller.localTys caller.locals d rv with
        | some loc' => .running .skip ({ caller with locals := loc' } :: rs) globals (m.freeStack fr.stackBlks).popFrame os
        | none => .ub

/-- The small-step semantics of Core-IR: one executable, total transition function. Proofs reason
about it and tests run it. `o` resolves the nondeterminism of this step. -/
def step (prog : Program) (ext : ExtFn) (o : Oracle) : RunState → RunState
  | .running stmt (fr :: rest) globals m os =>
    match o.sig.bind (deliverSignal prog o · stmt fr rest globals m os) with
    | some s' => s'
    | none => if sigCtxOk prog stmt fr globals m os then stepStmt prog ext o stmt fr rest globals m os else .ub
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
  let (addrLocs, sBlks, m2) ← allocStackLocals prog.tags m1 (fun _ => 0) 0 fn.locals {} []
  let fr : Frame := {
    fnSym := fn.sym, retTy := fn.retTy, localTys := Eval.localTyEnvOfList (fn.params ++ fn.locals.map (fun d => (d.name, d.ty)))
    locals := Eval.localEnvOfList ((fn.params.map (·.1)).zip args), addrLocals := addrLocs, stackBlks := sBlks, retDst? := none, rest := [] }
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
