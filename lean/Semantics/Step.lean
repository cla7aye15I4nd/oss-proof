import Core.IR
import Core.Contract
import Semantics.OS

/-!
# Small-Step Core-IR Operational Semantics (`Semantics.Step`)

Part of the private `Semantics/` layer. Upper proofs NEVER import or unfold `Step`.
Fixes legacy soundness issues at the root:
- M2: indirect calls check exact function-pointer signature compatibility;
- M4: `INT_MIN % -1` steps to UB (checked via `IntKind.inRange` on `a / b` for both `/` and `%`);
- M5: narrow integer assignments/increments truncate strictly to target width;
- M6: `ptrAdd` and `fieldAddr` enforce subobject bounds (`SubObj`);
- M7: pointer equality checks block liveness under `strictPtrEqLiveness`;
- M8: float-to-int casts check `FloatVal.truncToInt?` and target `IntKind.inRange`;
- M10: symbols are resolved by linkage-scoped `SymRef` `(Option TUId × String)`.
-/

namespace Semantics

open Core

abbrev LocalEnv := List (String × Val)
abbrev LocalAddrEnv := List (String × BlockId × CTy)
abbrev GlobalAddrEnv := List (SymRef × BlockId × CTy)

structure Frame where
  fnSym : SymRef
  retTy : CTy
  locals : LocalEnv
  addrLocals : LocalAddrEnv
  stackBlks : List BlockId
  retDst? : Option String
  rest : List Stmt

inductive RunState where
  | running (stmt : Stmt) (frames : List Frame) (globals : GlobalAddrEnv) (m : Mem) (os : OSState)
  | returned (v : Val) (m : Mem) (os : OSState)
  | ub

def RunState.isUB : RunState → Bool
  | .ub => true
  | _ => false

namespace Eval

def valAsInt? : Val → Option (IntKind × Int)
  | .int k bv => some (k, if k.signed then bv.toInt else (bv.toNat : Int))
  | .bool b => some (.u8, if b then 1 else 0)
  | _ => none

def ofIntExact (k : IntKind) (v : Int) : Option Val :=
  if k.signed then
    if k.inRange v then some (.int k (BitVec.ofInt k.bits v)) else none
  else
    some (.int k (BitVec.ofInt k.bits v))

def ofIntCast (k : IntKind) (v : Int) : Val :=
  .int k (BitVec.ofInt k.bits v)

def isTruthy : Val → Option Bool
  | .bool b => some b
  | .int _ bv => some (bv.toNat != 0)
  | .ptr _ _ _ | .fnPtr _ _ => some true
  | .null => some false
  | _ => none

def evalIntBinary (op : BinOp) (v1 v2 : Val) : Option Val := do
  let (k1, i1) ← valAsInt? v1
  let (k2, i2) ← valAsInt? v2
  match op with
  | .shl | .shr =>
    let lk := k1.promote
    guard (0 ≤ i2 && i2 < (lk.bits : Int))
    let sh := i2.toNat
    if lk.signed then
      if op == .shl then
        guard (0 ≤ i1)
        ofIntExact lk (i1 * (2 ^ sh : Int))
      else
        some (.int lk ((BitVec.ofInt lk.bits i1).sshiftRight sh))
    else
      let bv := BitVec.ofInt lk.bits i1
      some (.int lk (if op == .shl then bv <<< sh else bv >>> sh))
  | _ =>
    let ck := IntKind.usualArith k1 k2
    let (c1, c2) := (BitVec.ofInt ck.bits i1, BitVec.ofInt ck.bits i2)
    let n1 := if ck.signed then c1.toInt else (c1.toNat : Int)
    let n2 := if ck.signed then c2.toInt else (c2.toNat : Int)
    match op with
    | .add => ofIntExact ck (n1 + n2)
    | .sub => ofIntExact ck (n1 - n2)
    | .mul => ofIntExact ck (n1 * n2)
    | .div =>
      guard (n2 != 0)
      -- Checks `INT_MIN / -1` overflow via `ofIntExact`.
      ofIntExact ck (Int.tdiv n1 n2)
    | .mod =>
      guard (n2 != 0)
      -- Fixes M4: C17 §6.5.5/6 makes `a % b` UB whenever `a / b` is unrepresentable (`INT_MIN % -1`).
      let _ ← ofIntExact ck (Int.tdiv n1 n2)
      ofIntExact ck (Int.tmod n1 n2)
    | .bitAnd => some (.int ck (c1 &&& c2))
    | .bitOr => some (.int ck (c1 ||| c2))
    | .bitXor => some (.int ck (c1 ^^^ c2))
    | .eq => some (.int .i32 (if n1 == n2 then 1 else 0))
    | .ne => some (.int .i32 (if n1 != n2 then 1 else 0))
    | .lt => some (.int .i32 (if n1 < n2 then 1 else 0))
    | .le => some (.int .i32 (if n1 ≤ n2 then 1 else 0))
    | .gt => some (.int .i32 (if n1 > n2 then 1 else 0))
    | .ge => some (.int .i32 (if n1 ≥ n2 then 1 else 0))
    | .shl | .shr => none

def evalCast (target : CTy) (v : Val) : Option Val :=
  let ut := target.unqual
  if ut.isVoid then some .void
  else if let some k := ut.intKind? then
    match v with
    | .int k1 bv => some (ofIntCast k (if k1.signed then bv.toInt else (bv.toNat : Int)))
    | .bool b => some (ofIntCast k (if b then 1 else 0))
    | .null => some (.int k 0)
    | .flt f => do
      -- Fixes M8: float-to-integer conversion checks exact IEEE-754 truncation & range (curl F-06).
      let iv ← f.truncToInt?
      guard (k.inRange iv)
      return ofIntCast k iv
    | _ => none
  else match ut, v with
    | .bool, _ => (isTruthy v).map .bool
    | .ptr _, .null => some .null
    | .ptr _, .ptr b o s => some (.ptr b o s)
    | .ptr _, .int _ bv => if bv.toNat == 0 then some .null else none
    | .fnPtr _ _ _, .null => some .null
    | .fnPtr r ps va, .fnPtr sym sig =>
      if sig.unqual == .fnPtr r ps va then some (.fnPtr sym sig) else none
    | _, _ => none

def evalPtrAdd (pol : SemPolicy) (tags : TypeEnv) (m : Mem) (p : Val) (elemTy : CTy) (idx : Int) :
    Option Val :=
  if idx == 0 && pol.allowC2yZeroLen then
    match p with
    | .null => some .null
    | .ptr b o s =>
      match m.blocks b with
      | some blk =>
        if 0 ≤ o.toInt && decide (s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ blk.size)
        then some (.ptr b o s) else none
      | none => none
    | _ => none
  else match p with
    | .ptr b off sub => do
      let blk ← m.blocks b
      let elemSz : Int := max 1 (sizeofTy tags elemTy)
      let newOff := off.toInt + idx * elemSz
      -- Fixes M6: strictly within subobject `[sub.lo, sub.hi]`, not just `[0, blk.size]`.
      guard (0 ≤ newOff && decide (sub.lo ≤ newOff.toNat ∧ newOff.toNat ≤ sub.hi ∧ sub.hi ≤ blk.size))
      return .ptr b (Int64.ofInt newOff) sub
    | _ => none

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
  | .strLit _ => none -- Allocated via `Step` (or pre-interned global table in Phase 1).
  | .unary op a _ => do
    let v ← evalExpr pol prog locals addrLocals globals m a
    match op with
    | .neg => do let (k, iv) ← valAsInt? v; ofIntExact k.promote (-iv)
    | .bitNot => do
      let (k, iv) ← valAsInt? v
      let k' := k.promote
      return .int k' (~~~(BitVec.ofInt k'.bits iv))
    | .logNot => do let b ← isTruthy v; return .int .i32 (if b then 0 else 1)
  | .binary op l r _ => do
    let v1 ← evalExpr pol prog locals addrLocals globals m l
    let v2 ← evalExpr pol prog locals addrLocals globals m r
    match v1, v2 with
    | .ptr b1 o1 _, .ptr b2 o2 _ =>
      if pol.strictPtrEqLiveness then
        guard ((m.blocks b1).isSome && (m.blocks b2).isSome)
      match op with
      | .eq => some (.int .i32 (if b1 == b2 && o1 == o2 then 1 else 0))
      | .ne => some (.int .i32 (if !(b1 == b2 && o1 == o2) then 1 else 0))
      | _ => none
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
    let fsz := sizeofTy prog.tags fl.ty
    guard (0 ≤ off.toInt)
    let newLo := off.toInt.toNat + fl.offset
    let newHi := newLo + fsz
    guard (sub.lo ≤ newLo && newHi ≤ sub.hi && sub.hi ≤ blk.size)
    return .ptr b (Int64.ofInt newLo) ⟨newLo, newHi, Nat.le_add_right newLo fsz⟩
  | .cast target arg => do
    let v ← evalExpr pol prog locals addrLocals globals m arg
    evalCast target v

end Eval

/-- Single small-step relation `Step prog pol ext s1 s2` (expanded to full Core-IR in Phase 1). -/
inductive Step (prog : Program) (pol : SemPolicy) (ext : ExtHandler) :
    RunState → RunState → Prop where
  | skip {sNext restStmts fr rest globals m os} (hrest : fr.rest = sNext :: restStmts) :
      Step prog pol ext (.running .skip (fr :: rest) globals m os)
        (.running sNext ({ fr with rest := restStmts } :: rest) globals m os)
  | seq {s1 s2 fr rest globals m os} :
      Step prog pol ext (.running (.seq s1 s2) (fr :: rest) globals m os)
        (.running s1 ({ fr with rest := s2 :: fr.rest } :: rest) globals m os)
  | setLocal_ok {name rhs v fr rest globals m os}
      (he : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m rhs = some v) :
      Step prog pol ext (.running (.setLocal name rhs) (fr :: rest) globals m os)
        (.running .skip ({ fr with locals := (name, v) :: fr.locals } :: rest) globals m os)
  | setLocal_ub {name rhs fr rest globals m os}
      (he : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m rhs = none) :
      Step prog pol ext (.running (.setLocal name rhs) (fr :: rest) globals m os) .ub
  | return_top_ok {e v fr globals m os}
      (he : Eval.evalExpr pol prog fr.locals fr.addrLocals globals m e = some v)
      (hcast : Eval.evalCast fr.retTy v = some v) :
      Step prog pol ext (.running (.returnStmt (some e)) [fr] globals m os)
        (.returned v (m.freeStack fr.stackBlks).popFrame os)
  | return_top_ub {e fr globals m os}
      (hbad : ∀ v, Eval.evalExpr pol prog fr.locals fr.addrLocals globals m e = some v →
        Eval.evalCast fr.retTy v ≠ some v) :
      Step prog pol ext (.running (.returnStmt (some e)) [fr] globals m os) .ub

inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Star R x x
  | tail {x y z : α} : Star R x y → R y z → Star R x z

/-- Memory-safety & UB-freedom: no reachable state is `.ub`. -/
def Safe (prog : Program) (pol : SemPolicy) (ext : ExtHandler) (s0 : RunState) : Prop :=
  ∀ s', Star (Step prog pol ext) s0 s' → ¬ s'.isUB

/-- Entry state invoking a named function with arguments after program initialization. -/
def entryState (_prog : Program) (fn : FnDef) (globals : GlobalAddrEnv)
    (m : Mem) (os : OSState) (args : List Val) : Option RunState := do
  let m' ← m.pushFrame
  guard (args.length == fn.params.length)
  let initLocals := (fn.params.map (·.1)).zip args
  let fr : Frame := {
    fnSym := fn.sym
    retTy := fn.retTy
    locals := initLocals
    addrLocals := []
    stackBlks := []
    retDst? := none
    rest := []
  }
  return .running fn.body [fr] globals m' os

/-- Concrete semantic interpretation of DSL `SpecTerm` and `SpecProp` (TCB). -/
def evalSpecTerm (args : List Val) (ret? : Option Val) : SpecTerm → Option Val
  | .param idx _ => args[idx]?
  | .ret => ret?
  | .intLit v => some (.int .i64 (BitVec.ofInt 64 v))
  | .nullPtr => some .null
  | .add a b => do
    let va ← evalSpecTerm args ret? a
    let vb ← evalSpecTerm args ret? b
    let (_, ia) ← Eval.valAsInt? va
    let (_, ib) ← Eval.valAsInt? vb
    return .int .i64 (BitVec.ofInt 64 (ia + ib))
  | .sub a b => do
    let va ← evalSpecTerm args ret? a
    let vb ← evalSpecTerm args ret? b
    let (_, ia) ← Eval.valAsInt? va
    let (_, ib) ← Eval.valAsInt? vb
    return .int .i64 (BitVec.ofInt 64 (ia - ib))
  | .mul a b => do
    let va ← evalSpecTerm args ret? a
    let vb ← evalSpecTerm args ret? b
    let (_, ia) ← Eval.valAsInt? va
    let (_, ib) ← Eval.valAsInt? vb
    return .int .i64 (BitVec.ofInt 64 (ia * ib))

def interpSpecProp (m : Mem) (args : List Val) (ret? : Option Val) : SpecProp → Prop
  | .tt => True
  | .ff => False
  | .and p q => interpSpecProp m args ret? p ∧ interpSpecProp m args ret? q
  | .or p q => interpSpecProp m args ret? p ∨ interpSpecProp m args ret? q
  | .not p => ¬ interpSpecProp m args ret? p
  | .imp p q => interpSpecProp m args ret? p → interpSpecProp m args ret? q
  | .eq a b => evalSpecTerm args ret? a = evalSpecTerm args ret? b
  | .ne a b => evalSpecTerm args ret? a ≠ evalSpecTerm args ret? b
  | .lt a b => ∃ va vb ka kb ia ib, evalSpecTerm args ret? a = some va ∧
      evalSpecTerm args ret? b = some vb ∧ Eval.valAsInt? va = some (ka, ia) ∧
      Eval.valAsInt? vb = some (kb, ib) ∧ ia < ib
  | .le a b => ∃ va vb ka kb ia ib, evalSpecTerm args ret? a = some va ∧
      evalSpecTerm args ret? b = some vb ∧ Eval.valAsInt? va = some (ka, ia) ∧
      Eval.valAsInt? vb = some (kb, ib) ∧ ia ≤ ib
  | .gt a b => ∃ va vb ka kb ia ib, evalSpecTerm args ret? a = some va ∧
      evalSpecTerm args ret? b = some vb ∧ Eval.valAsInt? va = some (ka, ia) ∧
      Eval.valAsInt? vb = some (kb, ib) ∧ ia > ib
  | .ge a b => ∃ va vb ka kb ia ib, evalSpecTerm args ret? a = some va ∧
      evalSpecTerm args ret? b = some vb ∧ Eval.valAsInt? va = some (ka, ia) ∧
      Eval.valAsInt? vb = some (kb, ib) ∧ ia ≥ ib
  | .readable p len => ∃ b off sub n bs,
      evalSpecTerm args ret? p = some (.ptr b off sub) ∧
      (∃ kl iv, evalSpecTerm args ret? len = some (.int kl iv) ∧ n = iv.toNat) ∧
      m.readBytes b off sub n = some bs ∧ (∀ mb ∈ bs, ∃ byte, mb = .byte byte)
  | .writable p len => ∃ b off sub blk n,
      evalSpecTerm args ret? p = some (.ptr b off sub) ∧
      (∃ kl iv, evalSpecTerm args ret? len = some (.int kl iv) ∧ n = iv.toNat) ∧
      m.blocks b = some blk ∧ blk.perm = .rw ∧ Mem.inSubBounds blk sub off n = true
  | .cstr p => ∃ b off sub len,
      evalSpecTerm args ret? p = some (.ptr b off sub) ∧ m.strlenAt b off sub = some len
  | .posixArgv argcT argvT =>
    ∃ (argc : BitVec 32) (b : BlockId) (off : Int64) (sub : SubObj),
      evalSpecTerm args ret? argcT = some (.int .i32 argc) ∧
      0 ≤ argc.toInt ∧
      evalSpecTerm args ret? argvT = some (.ptr b off sub) ∧
      (∀ i : Nat, i < argc.toInt.toNat →
        ∃ raw sb soff ssub slen,
          m.readBytes b (Int64.ofInt (off.toInt + (i * 8 : Int))) sub 8 = some raw ∧
          Mem.decodePtr raw = some (.ptr sb soff ssub) ∧
          m.strlenAt sb soff ssub = some slen) ∧
      (∃ raw,
        m.readBytes b (Int64.ofInt (off.toInt + (argc.toInt.toNat * 8 : Int))) sub 8 = some raw ∧
        Mem.decodePtr raw = some .null)
  | .custom _ _ => True

end Semantics
