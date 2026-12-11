import Core.IR
import Core.Contract
import Core.Unit
import Logic.Interface.SepAlg

/-!
# Opaque Program-Logic Interface (`Logic.Interface.WPRules`)

Pillar 1 & 2: The hard abstraction barrier between `Semantics/` and `Projects/*/Proof/`.
- This module NEVER imports `Semantics/` or `Spec/`.
- Upper proofs are parameterized over an abstract `L : CProgramLogic`.
- Exposes:
  1. Pure mathematical expression semantics (`AbsVal`, `pureEvalExpr`, `pureCast`, `pureTruthy`);
  2. Algebraic memory & resource predicates (`PointsTo`, `AllocToken`, `StackFuel`, `SpecPre`);
  3. Structural WP rules (`wp_skip`, `wp_seq`, `wp_conseq`, `wp_frame`, `wp_setLocal`,
     `wp_if`, `wp_while`, `wp_load`, `wp_store`, `wp_call_internal`, `wp_return`);
  4. Unified DSL contract introduction rule (`contract_of_wp`) supporting both `requires`
     and non-trivial `ensures` clauses on `main` or any library function.
-/

namespace Logic.Interface

open Core

/-- Abstract pure-value projection seen by upper proofs (decoupled from `Semantics.Val`). -/
inductive AbsVal where
  | void
  | bool (b : Bool)
  | int (k : IntKind) (v : Int)
  | flt (k : FloatKind) (bits : UInt64)
  | ptr (blk : Nat) (off : Int) (lo hi : Nat)
  | fnPtr (sym : SymRef) (sig : CTy)
  | null
  | agg (bs : List (Option UInt8))
  deriving DecidableEq, Repr, Inhabited

/-- Pure mathematical local variable & address-taken stack-variable environment. -/
structure AbsEnv where
  vals : String → Option AbsVal
  addrs : String → Option (Nat × Nat) := fun _ => none

instance : CoeFun AbsEnv (fun _ => String → Option AbsVal) where
  coe e := e.vals

def AbsEnv.ofFn (f : String → Option AbsVal) : AbsEnv :=
  ⟨f, fun _ => none⟩

def AbsEnv.update (env : AbsEnv) (x : String) (v : AbsVal) : AbsEnv :=
  { env with vals := fun y => if y == x then some v else env.vals y }

def AbsEnv.updateAddr (env : AbsEnv) (x : String) (b sz : Nat) : AbsEnv :=
  { env with addrs := fun y => if y == x then some (b, sz) else env.addrs y }

def AbsEnv.clearVals (env : AbsEnv) (names : List String) : AbsEnv :=
  { env with vals := fun y => if names.contains y then none else env.vals y }

def AbsEnv.restoreScope (outer inner : AbsEnv) (names : List String) : AbsEnv :=
  { vals := fun y => if names.contains y then outer.vals y else inner.vals y
    addrs := outer.addrs }

-- Pure mathematical expression evaluation over `AbsVal` (semantics-independent).
namespace PureEval

def asInt? : AbsVal → Option (IntKind × Int)
  | .int k v => some (k, v)
  | .bool b => some (.u8, if b then 1 else 0)
  | _ => none

def normInt (k : IntKind) (v : Int) : Int :=
  let bv := BitVec.ofInt k.bits v
  if k.signed then bv.toInt else (bv.toNat : Int)

def ofIntExact (k : IntKind) (v : Int) : Option AbsVal :=
  if k.signed then
    if k.inRange v then some (.int k v) else none
  else
    some (.int k (normInt k v))

def ofIntCast (k : IntKind) (v : Int) : AbsVal :=
  .int k (normInt k v)

def isTruthy : AbsVal → Option Bool
  | .bool b => some b
  | .int _ v => some (v != 0)
  | .ptr _ _ _ _ | .fnPtr _ _ => some true
  | .null => some false
  | _ => none

def evalCast (target : CTy) (v : AbsVal) : Option AbsVal :=
  let ut := target.unqual
  if ut.isVoid then some .void
  else if let some k := ut.intKind? then
    match v with
    | .int _ iv => some (ofIntCast k iv)
    | .bool b => some (ofIntCast k (if b then 1 else 0))
    | .null => some (.int k 0)
    | _ => none
  else match ut, v with
    | .bool, _ => (isTruthy v).map .bool
    | .flt k, .flt k' bits => if k == k' then some (.flt k' bits) else none
    | .ptr _, .null => some .null
    | .ptr _, .ptr b o lo hi => some (.ptr b o lo hi)
    | .ptr elem, .fnPtr sym sig => if elem.unqual.isVoid then some (.fnPtr sym sig) else none
    | .ptr _, .int _ iv => if iv == 0 then some .null else none
    | .fnPtr _ _ _, .null => some .null
    | .fnPtr r ps va, .int _ iv =>
      if iv == 0 then some .null
      else if r.isVoid && ps == [.int .i32] && !va then
        if iv == 1 then some (.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ (.fnPtr r ps va))
        else if iv == -1 then some (.fnPtr ⟨some "__posix__", "SIG_ERR"⟩ (.fnPtr r ps va))
        else none
      else none
    | .fnPtr r ps va, .fnPtr sym sig =>
      some (.fnPtr sym (if sig.unqual == .fnPtr r ps va then sig else .fnPtr r ps va))
    | .structTy _, .agg bs | .unionTy _, .agg bs => some (.agg bs)
    | _, _ => none

def evalIntBin (op : BinOp) (v1 v2 : AbsVal) : Option AbsVal := do
  let (k1, i1) ← asInt? v1
  let (k2, i2) ← asInt? v2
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
        some (.int lk ((BitVec.ofInt lk.bits i1).sshiftRight sh).toInt)
    else
      let bv := BitVec.ofInt lk.bits i1
      let res := if op == .shl then bv <<< sh else bv >>> sh
      some (.int lk (res.toNat : Int))
  | _ =>
    let ck := IntKind.usualArith k1 k2
    let n1 := normInt ck i1
    let n2 := normInt ck i2
    let c1 := BitVec.ofInt ck.bits i1
    let c2 := BitVec.ofInt ck.bits i2
    match op with
    | .add => ofIntExact ck (n1 + n2)
    | .sub => ofIntExact ck (n1 - n2)
    | .mul => ofIntExact ck (n1 * n2)
    | .div => guard (n2 != 0); ofIntExact ck (Int.tdiv n1 n2)
    | .mod => guard (n2 != 0); let _ ← ofIntExact ck (Int.tdiv n1 n2); ofIntExact ck (Int.tmod n1 n2)
    | .bitAnd => some (.int ck (if ck.signed then (c1 &&& c2).toInt else ((c1 &&& c2).toNat : Int)))
    | .bitOr  => some (.int ck (if ck.signed then (c1 ||| c2).toInt else ((c1 ||| c2).toNat : Int)))
    | .bitXor => some (.int ck (if ck.signed then (c1 ^^^ c2).toInt else ((c1 ^^^ c2).toNat : Int)))
    | .eq => some (.int .i32 (if n1 == n2 then 1 else 0))
    | .ne => some (.int .i32 (if n1 != n2 then 1 else 0))
    | .lt => some (.int .i32 (if n1 < n2 then 1 else 0))
    | .le => some (.int .i32 (if n1 ≤ n2 then 1 else 0))
    | .gt => some (.int .i32 (if n1 > n2 then 1 else 0))
    | .ge => some (.int .i32 (if n1 ≥ n2 then 1 else 0))
    | .shl | .shr => none

def evalExpr (env : AbsEnv) : Expr → Option AbsVal
  | .intLit k v => ofIntExact k v
  | .nullPtr _ => some .null
  | .var name _ => env name
  | .addrOfFn sym r ps va => some (.fnPtr sym (.fnPtr r ps va))
  | .unary op a _ => do
    let v ← evalExpr env a
    match op with
    | .neg => do let (k, iv) ← asInt? v; ofIntExact k.promote (-iv)
    | .bitNot => do
      let (k, iv) ← asInt? v
      let k' := k.promote
      let bv := ~~~(BitVec.ofInt k'.bits iv)
      return .int k' (if k'.signed then bv.toInt else (bv.toNat : Int))
    | .logNot => do let b ← isTruthy v; return .int .i32 (if b then 0 else 1)
  | .binary op l r _ => do
    let v1 ← evalExpr env l
    let v2 ← evalExpr env r
    evalIntBin op v1 v2
  | .cast target arg => do
    let v ← evalExpr env arg
    evalCast target v
  | _ => none

def evalExprList (env : AbsEnv) : List Expr → Option (List AbsVal)
  | [] => some []
  | e :: es => do
    let v ← evalExpr env e
    let vs ← evalExprList env es
    return v :: vs

/-- Pure subobject-bounded pointer arithmetic (requires `LivePtr p` in the heap). -/
def evalPtrAdd (tags : TypeEnv) (p : AbsVal) (elemTy : CTy) (idx : Int) : Option AbsVal :=
  match p with
  | .ptr b off lo hi =>
    let stepSz : Int := max 1 (sizeofTy tags elemTy)
    let newOff := off + idx * stepSz
    if 0 ≤ newOff && newOff < (2 ^ 63 : Int) &&
       decide (lo ≤ newOff.toNat ∧ newOff.toNat ≤ hi) then
      some (.ptr b newOff lo hi)
    else none
  | _ => none

/-- Extended pure expression evaluator supporting `.strLit` (from `strs`), `.addrOfLocal`
(from `env.addrs`), and `.ptrAdd`, returning `(val, requiredLivePtrs, requiredExactBlocks)`. -/
def evalRichExpr (tags : TypeEnv) (env : AbsEnv) (strs : List (List UInt8 × AbsVal)) :
    Expr → Option (AbsVal × List AbsVal × List (Nat × Nat))
  | .strLit bs => (strs.lookup bs).map (·, [], [])
  | .addrOfLocal name _ => (env.addrs name).map fun (b, sz) => (.ptr b 0 0 sz, [], [(b, sz)])
  | .ptrAdd base elemTy idx => do
    let (vp, req1, blks1) ← evalRichExpr tags env strs base
    let (vi, req2, blks2) ← evalRichExpr tags env strs idx
    let (_, n) ← asInt? vi
    let vp' ← evalPtrAdd tags vp elemTy n
    return (vp', vp :: req1 ++ req2, blks1 ++ blks2)
  | .cast target arg => do
    let (v, req, blks) ← evalRichExpr tags env strs arg
    let v' ← evalCast target v
    return (v', req, blks)
  | e => (evalExpr env e).map (·, [], [])

def evalRichExprList (tags : TypeEnv) (env : AbsEnv) (strs : List (List UInt8 × AbsVal)) :
    List Expr → Option (List AbsVal × List AbsVal × List (Nat × Nat))
  | [] => some ([], [], [])
  | e :: es => do
    let (v, req1, blks1) ← evalRichExpr tags env strs e
    let (vs, req2, blks2) ← evalRichExprList tags env strs es
    return (v :: vs, req1 ++ req2, blks1 ++ blks2)

theorem evalRichExpr_of_evalExpr (tags : TypeEnv) (env : AbsEnv) (strs : List (List UInt8 × AbsVal)) :
    ∀ {e : Expr} {v : AbsVal}, evalExpr env e = some v → evalRichExpr tags env strs e = some (v, [], [])
  | .intLit _ _, _, h => by simp [evalRichExpr, h]
  | .fltLit _ _, _, h => by simp [evalExpr] at h
  | .nullPtr _, _, h => by simp [evalRichExpr, h]
  | .var _ _, _, h => by simp [evalRichExpr, h]
  | .addrOfLocal _ _, _, h => by simp [evalExpr] at h
  | .addrOfGlobal _ _, _, h => by simp [evalExpr] at h
  | .addrOfFn _ _ _ _, _, h => by simp [evalRichExpr, h]
  | .strLit _, _, h => by simp [evalExpr] at h
  | .unary _ _ _, _, h => by simp [evalRichExpr, h]
  | .binary _ _ _ _, _, h => by simp [evalRichExpr, h]
  | .ptrAdd _ _ _, _, h => by simp [evalExpr] at h
  | .ptrDiff _ _ _, _, h => by simp [evalExpr] at h
  | .fieldAddr _ _ _, _, h => by simp [evalExpr] at h
  | .vaArg _ _, _, h => by simp [evalExpr] at h
  | .cast target arg, v, h => by
    simp only [evalExpr, bind, Option.bind] at h
    cases ha : evalExpr env arg with
    | none => simp [ha] at h
    | some va =>
      simp only [ha] at h
      have ih := evalRichExpr_of_evalExpr tags env strs ha
      simp [evalRichExpr, ih, h]

theorem evalRichExprList_of_evalExprList (tags : TypeEnv) (env : AbsEnv) (strs : List (List UInt8 × AbsVal)) :
    ∀ {es : List Expr} {vs : List AbsVal},
      evalExprList env es = some vs → evalRichExprList tags env strs es = some (vs, [], [])
  | [], _, h => by cases h; rfl
  | e :: es, vs, h => by
    simp only [evalExprList, bind, Option.bind, pure, Pure.pure] at h
    cases he : evalExpr env e with
    | none => simp [he] at h
    | some v =>
      simp only [he] at h
      cases hes : evalExprList env es with
      | none => simp [hes] at h
      | some rest =>
        simp only [hes, Option.some.injEq] at h
        subst h
        simp [evalRichExprList, evalRichExpr_of_evalExpr tags env strs he,
          evalRichExprList_of_evalExprList tags env strs hes]

/-- Pure switch-case flattening & selection mirroring `Core.Stmt.switchCase`. -/
def flattenSwitch : Stmt → Stmt
  | .switchCase _ b next => .seq b (flattenSwitch next)
  | s => s

def selectSwitchCase (v : Int) (cases : Stmt) : Stmt :=
  let rec go (defStmt? : Option Stmt) : Stmt → Stmt
    | .switchCase (some k) b next => if k == v then .seq b (flattenSwitch next) else go defStmt? next
    | .switchCase none b next => go (some (.seq b (flattenSwitch next))) next
    | _ => defStmt?.getD .skip
  go none cases

/-- Mathematical integer evaluation of DSL `SpecTerm` (unbounded `Int`). -/
def evalSpecInt? (args : List AbsVal) (ret? : Option AbsVal) : SpecTerm → Option Int
  | .param idx _ => (args[idx]?).bind fun v => (asInt? v).map (·.2)
  | .ret => ret?.bind fun v => (asInt? v).map (·.2)
  | .intLit v => some v
  | .nullPtr => none
  | .add a b => do return (← evalSpecInt? args ret? a) + (← evalSpecInt? args ret? b)
  | .sub a b => do return (← evalSpecInt? args ret? a) - (← evalSpecInt? args ret? b)
  | .mul a b => do return (← evalSpecInt? args ret? a) * (← evalSpecInt? args ret? b)

/-- Pointer-valued evaluation of DSL `SpecTerm` (for pointer `==` / `!=` specs). -/
def evalSpecPtrOnly? (args : List AbsVal) (ret? : Option AbsVal) : SpecTerm → Option AbsVal
  | .param idx _ =>
    match args[idx]? with
    | some .null => some .null
    | some (.ptr b o lo hi) => some (.ptr b o lo hi)
    | some (.fnPtr s sig) => some (.fnPtr s sig)
    | _ => none
  | .ret =>
    match ret? with
    | some .null => some .null
    | some (.ptr b o lo hi) => some (.ptr b o lo hi)
    | some (.fnPtr s sig) => some (.fnPtr s sig)
    | _ => none
  | .nullPtr => some .null
  | _ => none

def specPtrEq : AbsVal → AbsVal → Prop
  | .null, .null => True
  | .ptr b1 o1 _ _, .ptr b2 o2 _ _ => b1 = b2 ∧ o1 = o2
  | .fnPtr s1 _, .fnPtr s2 _ => s1 = s2
  | _, _ => False

/-- Pure mathematical projection of positive pure clauses of a `SpecProp`. -/
def evalPureSpec (args : List AbsVal) (ret? : Option AbsVal) : SpecProp → Prop
  | .tt => True
  | .ff => False
  | .and p q => evalPureSpec args ret? p ∧ evalPureSpec args ret? q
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
  | _ => True

/-- Whether a value of type `t` has an `AbsVal`: every type but a struct or union, whose values
(their bytes) this logic does not model. -/
def hasAbsVal (t : CTy) : Bool :=
  match t.unqual with
  | .structTy _ | .unionTy _ => false
  | _ => true

end PureEval

/-- Abstract logical state assertion over separation algebra `H` and local environment `AbsEnv`. -/
abbrev Assert (H : Type) := AbsEnv → IProp H

/-- Local type environment associated with a function frame. -/
def fnLocalTys (fn : FnDef) : List (String × CTy) :=
  fn.params ++ fn.locals.map (fun d => (d.name, d.ty))

/-- Cast a value according to declared local type (enforces narrow truncation; rejects undeclared locals). -/
def castLocal (localTys : List (String × CTy)) (name : String) (v : AbsVal) : Option AbsVal :=
  match localTys.lookup name with
  | some ty => PureEval.evalCast ty v
  | none => none

/-- Internal (0 TCB) function summary used for compositional verification of calls. -/
structure FnSummary (H : Type) where
  paramTys : List CTy
  retTy : CTy
  variadic : Bool := false
  pre : List AbsVal → IProp H
  post : List AbsVal → AbsVal → IProp H

/-- Extend a function's local-type environment with block-scoped `Stmt.scope` declarations. -/
def fnScope (fn : FnDef) (decls : List LocalDecl) : FnDef :=
  { fn with params := decls.map (fun d => (d.name, d.ty)) ++ fn.params }

/-- Opaque Program Logic Interface exported to all upper proofs and VCGen.
Concrete operational semantics satisfies this interface inside `Logic.Soundness`. -/
structure CProgramLogic where
  /-- Opaque heaplet resource type. -/
  Heap : Type
  /-- Separation algebra instance on `Heap`. -/
  sepAlg : SepAlg Heap
  /-- Abstract typed byte-backed memory points-to assertion (`none` = uninitialized writable slot,
  `some v` = initialized typed value `v`). Pillar 2: hides concrete `Mem`. -/
  PointsTo : TypeEnv → Nat → Int → CTy → Option AbsVal → IProp Heap
  /-- Abstract persistent/duplicable pointer block-bound certificate (`hi ≤ blk.size`). -/
  ValidPtr : AbsVal → IProp Heap
  /-- Abstract typed memory points-to assertion for a global variable symbol `sym`. -/
  GlobalPointsTo : TypeEnv → SymRef → CTy → Option AbsVal → IProp Heap
  /-- Weakening an initialized `PointsTo` to an uninitialized writable slot. -/
  pointsTo_weaken_none : ∀ tags b off ty v,
    IProp.entails (PointsTo tags b off ty (some v)) (PointsTo tags b off ty none)
  /-- Weakening a mutable `PointsTo` to a `const`-qualified view (for `const struct *` reads). -/
  pointsTo_weaken_const : ∀ tags b off ty v?,
    IProp.entails (PointsTo tags b off ty v?) (PointsTo tags b off (.const_ ty) v?)
  /-- Weakening an initialized `GlobalPointsTo` to an uninitialized writable slot. -/
  globalPointsTo_weaken_none : ∀ tags sym ty v,
    IProp.entails (GlobalPointsTo tags sym ty (some v)) (GlobalPointsTo tags sym ty none)
  /-- Duplication of the persistent `ValidPtr` block-bound certificate. -/
  validPtr_dup : ∀ p,
    IProp.entails (ValidPtr p) (@IProp.sep Heap sepAlg (ValidPtr p) (ValidPtr p))
  /-- Abstract allocator-domain ownership token (prevents cross-allocator free). -/
  AllocToken : Nat → AllocDomain → IProp Heap
  /-- Exclusive full-block ownership (allocator domain + size + RW metadata; owns no bytes).
  Combined with `ByteSlice b 0 bs` (`bs.length = sz`) this backs `malloc`/`calloc`/`realloc`/`free`
  and address-taken stack locals. -/
  BlockOwned : Nat → AllocDomain → Nat → IProp Heap
  /-- Persistent/duplicable shared block metadata for non-deallocatable caller buffers (`sz`, `writable`). -/
  SharedBlock : Nat → Nat → Bool → IProp Heap
  /-- Exclusive byte-granular memory slice (`none` = owned possibly-uninit byte, `some byte` = concrete byte). -/
  ByteSlice : Nat → Int → List (Option UInt8) → IProp Heap
  /-- Upward-closed liveness certificate witnessing `hi ≤ blk.size` in the current heap. -/
  LivePtr : AbsVal → IProp Heap
  /-- Upward-closed writable-block certificate (`blk.size = sz ∧ blk.perm = .rw`) satisfied by
  both `BlockOwned` and `SharedBlock _ _ true`. -/
  WritableBlock : Nat → Nat → IProp Heap
  /-- Upward-closed readable-block certificate (`blk.size = sz`) satisfied by
  `BlockOwned`, `SharedBlock`, and `IsRoCStr`. -/
  ReadableBlock : Nat → Nat → IProp Heap
  /-- Empty `ByteSlice` introduction (`0 ≤ off`). -/
  byteSlice_nil_intro : ∀ b off, 0 ≤ off → IProp.entails (@IProp.emp Heap sepAlg) (ByteSlice b off [])
  /-- Empty `ByteSlice` elimination. -/
  byteSlice_nil_elim : ∀ b off, IProp.entails (ByteSlice b off []) (@IProp.emp Heap sepAlg)
  /-- Split a contiguous `ByteSlice` at any prefix/suffix boundary. -/
  byteSlice_split : ∀ b off xs ys,
    IProp.entails (ByteSlice b off (xs ++ ys))
      (@IProp.sep Heap sepAlg (ByteSlice b off xs) (ByteSlice b (off + xs.length) ys))
  /-- Merge two adjacent `ByteSlice`s into one contiguous slice. -/
  byteSlice_merge : ∀ b off xs ys,
    IProp.entails (@IProp.sep Heap sepAlg (ByteSlice b off xs) (ByteSlice b (off + xs.length) ys))
      (ByteSlice b off (xs ++ ys))
  /-- Forget concrete byte values in a `ByteSlice` (weaken to uninit/arbitrary owned bytes). -/
  byteSlice_weaken : ∀ b off bs,
    IProp.entails (ByteSlice b off bs) (ByteSlice b off (bs.map fun _ => none))
  /-- Duplicate a persistent `SharedBlock` certificate. -/
  sharedBlock_dup : ∀ b sz w,
    IProp.entails (SharedBlock b sz w) (@IProp.sep Heap sepAlg (SharedBlock b sz w) (SharedBlock b sz w))
  /-- Weaken a writable `SharedBlock` to read-only. -/
  sharedBlock_weaken_ro : ∀ b sz,
    IProp.entails (SharedBlock b sz true) (SharedBlock b sz false)
  /-- `ValidPtr` entails `LivePtr`. -/
  validPtr_livePtr : ∀ p, IProp.entails (ValidPtr p) (LivePtr p)
  /-- `BlockOwned` entails `WritableBlock`. -/
  blockOwned_writable : ∀ b dom sz, IProp.entails (BlockOwned b dom sz) (WritableBlock b sz)
  /-- `SharedBlock b sz true` entails `WritableBlock b sz`. -/
  sharedBlock_writable : ∀ b sz, IProp.entails (SharedBlock b sz true) (WritableBlock b sz)
  /-- `SharedBlock b sz w` entails `ReadableBlock b sz`. -/
  sharedBlock_readable : ∀ b sz w, IProp.entails (SharedBlock b sz w) (ReadableBlock b sz)
  /-- `WritableBlock` entails `ReadableBlock`. -/
  writable_readable : ∀ b sz, IProp.entails (WritableBlock b sz) (ReadableBlock b sz)
  /-- `ReadableBlock b sz` entails `LivePtr` for any in-bounds pointer into block `b`. -/
  readable_livePtr : ∀ b sz off lo hi,
    0 ≤ off → lo ≤ off.toNat → off.toNat ≤ hi → hi ≤ sz →
    IProp.entails (ReadableBlock b sz) (LivePtr (.ptr b off lo hi))
  /-- `LivePtr` monotonicity under separation-algebra composition. -/
  livePtr_mono_left : ∀ p h1 h2, sepAlg.compat h1 h2 → LivePtr p h1 → LivePtr p (sepAlg.op h1 h2)
  livePtr_mono_right : ∀ p h1 h2, sepAlg.compat h1 h2 → LivePtr p h2 → LivePtr p (sepAlg.op h1 h2)
  /-- `WritableBlock` monotonicity under separation-algebra composition. -/
  writable_mono_left : ∀ b sz h1 h2, sepAlg.compat h1 h2 → WritableBlock b sz h1 → WritableBlock b sz (sepAlg.op h1 h2)
  writable_mono_right : ∀ b sz h1 h2, sepAlg.compat h1 h2 → WritableBlock b sz h2 → WritableBlock b sz (sepAlg.op h1 h2)
  /-- `ReadableBlock` monotonicity under separation-algebra composition. -/
  readable_mono_left : ∀ b sz h1 h2, sepAlg.compat h1 h2 → ReadableBlock b sz h1 → ReadableBlock b sz (sepAlg.op h1 h2)
  readable_mono_right : ∀ b sz h1 h2, sepAlg.compat h1 h2 → ReadableBlock b sz h2 → ReadableBlock b sz (sepAlg.op h1 h2)
  /-- Abstract call-stack frame fuel (prevents unbounded recursion stack overflow). -/
  StackFuel : Nat → IProp Heap
  /-- Abstract read-only NUL-terminated `.rodata` string literal pointer certificate. -/
  IsRoCStr : AbsVal → List UInt8 → IProp Heap
  /-- Any `.rodata` string literal value casts cleanly to any pointer type (e.g. `const char *`). -/
  isRoCStr_cast_ptr : ∀ v bs h ty, IsRoCStr v bs h → PureEval.evalCast (.ptr ty) v = some v
  /-- Abstract initialized program + C99 `<stdio.h>` globals resource minted at program entry. -/
  InitialGlobals : Program → IProp Heap
  /-- Extract disjoint `GlobalPointsTo` ownership for a duplicate-free subset of initialized
  program globals (`prog.globals` or C99 `<stdio.h>` `stdin`/`stdout`/`stderr`). -/
  initialGlobals_split : ∀ prog (gs : List (SymRef × CTy × Bool)),
    (gs.map (·.1)).Nodup →
    (∀ sym ty needVal, (sym, ty, needVal) ∈ gs →
      sizeofTy prog.tags ty.unqual > 0 ∧
      ∃ g ∈ Core.allInitGlobals prog,
        g.sym = sym ∧ g.ty = ty ∧ (!ty.isConst = true → g.isConst = false) ∧
        (needVal = true → g.initBytes? = none ∧ g.init? = none ∧
          (∃ pt, ty.unqual = .ptr pt))) →
    IProp.entails (InitialGlobals prog)
      (@IProp.sep Heap sepAlg
        (gs.foldr (fun (sym, ty, needVal) acc =>
          @IProp.sep Heap sepAlg
            (if needVal then (fun h => ∃ v, GlobalPointsTo prog.tags sym ty (some v) h)
             else GlobalPointsTo prog.tags sym ty none)
            acc) (@IProp.emp Heap sepAlg))
        (fun _ => True))
  /-- Any value stored in a pointer-typed `GlobalPointsTo` slot is self-casting under `PureEval.evalCast`. -/
  globalPointsTo_ptr_cast : ∀ tags sym pt v h,
    GlobalPointsTo tags sym (.ptr pt) (some v) h →
    PureEval.evalCast (.ptr pt) v = some v
  /-- Abstract interpretation of a DSL `SpecProp` as an `IProp Heap` (precondition / postcondition). -/
  SpecPred : List AbsVal → Option AbsVal → SpecProp → IProp Heap
  /-- Opaque predicate transformer `wp prog fn s Q R`:
  executing `s` inside function `fn` avoids UB, establishes `Q` on normal completion,
  and establishes `R rv` on function return. -/
  wp : Program → FnDef → Stmt → Assert Heap → (AbsVal → IProp Heap) → Assert Heap
  /-- Abstract meaning of an internal (0 TCB) function summary holding for `sym`. -/
  FnValid : Program → SymRef → FnSummary Heap → Prop
  /-- Abstract meaning of an external libc/POSIX function summary holding for `name`. -/
  ExtValid : String → FnSummary Heap → Prop
  /-- Abstract meaning of a noreturn external call (`exit`, `_exit`, `_Exit`, `abort`) that
  terminates cleanly via `.exited` (never UB) whenever `pre argVals` holds. -/
  ExtValidExit : String → List CTy → CTy → Bool → (List AbsVal → IProp Heap) → Prop
  /-- Abstract meaning of a DSL `FnContract` holding in `prog` with stack budget `stackBudget`. -/
  ContractHolds : Program → FnContract → Nat → Prop
  /-- Pure projection from `SpecPred`: pure clauses entail `PureEval.evalPureSpec`. -/
  specPred_pure_elim : ∀ args ret? p,
    IProp.entails (SpecPred args ret? p) (fun _ => PureEval.evalPureSpec args ret? p)
  /-- Pure introduction into `SpecPred` for pure postconditions (`tt`, `and`, comparisons). -/
  specPred_pure_intro : ∀ args ret? p,
    (p = .tt ∨ ∃ a b, p = .le a b ∨ p = .ge a b ∨ p = .lt a b ∨ p = .gt a b ∨ p = .eq a b) →
    PureEval.evalPureSpec args ret? p →
    IProp.entails (fun _ => True) (SpecPred args ret? p)
  /-- Conjunction introduction for `SpecPred`. -/
  specPred_and_intro : ∀ args ret? p q P,
    IProp.entails P (SpecPred args ret? p) →
    IProp.entails P (SpecPred args ret? q) →
    IProp.entails P (SpecPred args ret? (.and p q))
  /-- Structural rule: `skip`. -/
  wp_skip : ∀ prog fn Q R env,
    IProp.entails (Q env) (wp prog fn .skip Q R env)
  /-- Structural rule: labeled statement `lbl: body` transparently steps to `body`. -/
  wp_label : ∀ prog fn lbl body Q R env,
    IProp.entails (wp prog fn body Q R env) (wp prog fn (.labelStmt lbl body) Q R env)
  /-- Structural rule: sequential composition `s1 ;; s2`. -/
  wp_seq : ∀ prog fn s1 s2 Q R env,
    IProp.entails
      (wp prog fn s1 (wp prog fn s2 Q R) R env)
      (wp prog fn (.seq s1 s2) Q R env)
  /-- Structural rule: consequence (monotonicity of `wp`). -/
  wp_conseq : ∀ prog fn s Q1 Q2 R1 R2 env,
    (∀ e, IProp.entails (Q1 e) (Q2 e)) →
    (∀ v, IProp.entails (R1 v) (R2 v)) →
    IProp.entails
      (wp prog fn s Q1 R1 env)
      (wp prog fn s Q2 R2 env)
  /-- Algebraic Frame Rule (Pillar 2): untouched heap resources pass through untouched. -/
  wp_frame : ∀ prog fn s Q R (F : IProp Heap) env,
    IProp.entails
      (@IProp.sep Heap sepAlg (wp prog fn s Q R env) F)
      (wp prog fn s (fun e => @IProp.sep Heap sepAlg (Q e) F)
                    (fun v => @IProp.sep Heap sepAlg (R v) F) env)
  /-- Structural rule: local variable assignment with declared-type narrow truncation. -/
  wp_setLocal : ∀ prog fn name rhs v v' Q R env,
    PureEval.evalExpr env rhs = some v →
    castLocal (fnLocalTys fn) name v = some v' →
    IProp.entails
      (Q (env.update name v'))
      (wp prog fn (.setLocal name rhs) Q R env)
  /-- Structural rule: `if (cond) t else e`. -/
  wp_if : ∀ prog fn cond t e v b Q R env,
    PureEval.evalExpr env cond = some v →
    PureEval.isTruthy v = some b →
    IProp.entails
      (if b then wp prog fn t Q R env else wp prog fn e Q R env)
      (wp prog fn (.ifElse cond t e) Q R env)
  /-- Pure step-index-free `while` loop invariant rule! -/
  wp_while : ∀ prog fn cond body (Inv : Assert Heap) Q R env,
    (∀ env', IProp.entails (Inv env')
      (fun h => ∃ v b, PureEval.evalExpr env' cond = some v ∧ PureEval.isTruthy v = some b ∧
        (if b then wp prog fn body Inv R env' h else Q env' h))) →
    IProp.entails (Inv env) (wp prog fn (.whileLoop cond body) Q R env)
  /-- Step-index-free ANF `while (1) { pre; if (exitCond) break; body }` rule!
  Directly handles every loop with a side-effecting condition lowered by `c2lean --core`. -/
  wp_while_break : ∀ prog fn pre exitCond body (Inv Q : Assert Heap) (R : AbsVal → IProp Heap) env,
    (∀ env', IProp.entails (Inv env')
      (wp prog fn pre
        (fun e h => ∃ v b, PureEval.evalExpr e exitCond = some v ∧ PureEval.isTruthy v = some b ∧
          (if b then Q e h else wp prog fn body Inv R e h))
        R env')) →
    IProp.entails (Inv env)
      (wp prog fn (.whileLoop (.intLit .i32 1)
        (.seq pre (.seq (.ifElse exitCond .breakStmt .skip) body))) Q R env)
  /-- Step-index-free `while (1) { if (exitCond) break; else body }` rule
  (directly handles empty `do {} while (0)` and header-guarded `break` loops lowered by `c2lean --core`). -/
  wp_while_if_break : ∀ prog fn exitCond body (Inv Q : Assert Heap) (R : AbsVal → IProp Heap) env,
    (∀ env', IProp.entails (Inv env')
      (fun h => ∃ v b, PureEval.evalExpr env' exitCond = some v ∧ PureEval.isTruthy v = some b ∧
        (if b then Q env' h else wp prog fn body Inv R env' h))) →
    IProp.entails (Inv env)
      (wp prog fn (.whileLoop (.intLit .i32 1) (.ifElse exitCond .breakStmt body)) Q R env)
  /-- Step-index-free `while (1) { body; if (exitCond) break; else skip }` rule
  (directly handles every non-empty `do { body } while (cond)` loop lowered by `c2lean --core`). -/
  wp_while_post_break : ∀ prog fn body exitCond (Inv Q : Assert Heap) (R : AbsVal → IProp Heap) env,
    (∀ env', IProp.entails (Inv env')
      (wp prog fn body
        (fun e h => ∃ v b, PureEval.evalExpr e exitCond = some v ∧ PureEval.isTruthy v = some b ∧
          (if b then Q e h else Inv e h))
        R env')) →
    IProp.entails (Inv env)
      (wp prog fn (.whileLoop (.intLit .i32 1) (.seq body (.ifElse exitCond .breakStmt .skip))) Q R env)
  /-- Introduce a persistent `.rodata` string-literal certificate for any string literal `bs`
  in `prog` on ANY statement `s` (replaces ad-hoc string-literal call rules). -/
  wp_intro_strLit : ∀ prog fn bs s Q R env,
    bs ∈ Core.collectProgStrs prog →
    IProp.entails
      (fun h => ∀ v hs, sepAlg.compat h hs → IsRoCStr v bs hs →
        wp prog fn s Q R env (sepAlg.op h hs))
      (wp prog fn s Q R env)
  /-- Structural rule: assign a static `.rodata` string literal to a pointer local. -/
  wp_setLocal_strLit : ∀ prog fn name bs Q R env,
    bs ∈ Core.collectProgStrs prog →
    (∀ b, castLocal (fnLocalTys fn) name (.ptr b 0 0 (bs.length + 1)) = some (.ptr b 0 0 (bs.length + 1))) →
    IProp.entails
      (fun h => ∀ v h', sepAlg.compat h h' → IsRoCStr v bs h' → Q (env.update name v) (sepAlg.op h h'))
      (wp prog fn (.setLocal name (.strLit bs)) Q R env)
  /-- Structural rule: assign a rich expression (including `.addrOfLocal`, `.ptrAdd`, `.strLit`) to a local. -/
  wp_setLocal_rich : ∀ prog fn name rhs strs v v' livePtrs exactBlks Q R env,
    PureEval.evalRichExpr prog.tags env strs rhs = some (v, livePtrs, exactBlks) →
    castLocal (fnLocalTys fn) name v = some v' →
    IProp.entails
      (fun h =>
        (∀ p ∈ livePtrs, LivePtr p h) ∧
        (∀ b sz, (b, sz) ∈ exactBlks → ReadableBlock b sz h) ∧
        (∀ bs sv, (bs, sv) ∈ strs → (@IProp.sep Heap sepAlg (IsRoCStr sv bs) (fun _ => True)) h) ∧
        Q (env.update name v') h)
      (wp prog fn (.setLocal name rhs) Q R env)
  /-- Structural rule: `return e` with general pure expression `e`. -/
  wp_return_expr : ∀ prog fn e v rv Q R env,
    PureEval.evalExpr env e = some v →
    PureEval.evalCast fn.retTy v = some rv →
    IProp.entails
      (R rv)
      (wp prog fn (.returnStmt (some e)) Q R env)
  /-- Structural rule: `return;` in a `void` function. -/
  wp_return_void : ∀ prog fn Q R env,
    fn.retTy.isVoid = true →
    IProp.entails
      (R .void)
      (wp prog fn (.returnStmt none) Q R env)
  /-- Structural rule: `switch (cond) { cases }` (for cases terminating cleanly or via `return`). -/
  wp_switch : ∀ prog fn cond cases v k iv Q R env,
    PureEval.evalExpr env cond = some v →
    PureEval.asInt? v = some (k, iv) →
    IProp.entails
      (wp prog fn (PureEval.selectSwitchCase iv cases) Q R env)
      (wp prog fn (.switchStmt cond cases) Q R env)
  /-- Stack-fuel algebraic splitting (`StackFuel (a + b) ⊢ StackFuel a ∗ StackFuel b`). -/
  stackFuel_split : ∀ a b,
    IProp.entails (StackFuel (a + b)) (@IProp.sep Heap sepAlg (StackFuel a) (StackFuel b))
  /-- Stack-fuel algebraic merging (`StackFuel a ∗ StackFuel b ⊢ StackFuel (a + b)`). -/
  stackFuel_merge : ∀ a b,
    IProp.entails (@IProp.sep Heap sepAlg (StackFuel a) (StackFuel b)) (StackFuel (a + b))
  /-- Unified compositional internal function call rule (direct `.addrOfFn` OR indirect function pointer;
  supports pure, `ptrAdd`, `addrOfLocal`, and `.strLit` arguments). Consumes 1 unit of `StackFuel` and returns it with `S.post`. -/
  wp_call_internal : ∀ prog fn dst? callee sym rty ptys va args strs argVals livePtrs exactBlks (S : FnSummary Heap) Q R env,
    FnValid prog sym S →
    S.paramTys = ptys →
    S.retTy = rty →
    S.variadic = va →
    PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)) →
    PureEval.evalRichExprList prog.tags env strs args = some (argVals, livePtrs, exactBlks) →
    (if va then ptys.length ≤ argVals.length else argVals.length = ptys.length) →
    (rty.isVoid = true → dst? = none) →
    (∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) → PureEval.evalCast t v = some v) →
    (∀ d, dst? = some d → ∀ rv h', S.post argVals rv h' → castLocal (fnLocalTys fn) d rv = some rv) →
    IProp.entails
      (fun h =>
        (∀ p ∈ livePtrs, LivePtr p h) ∧
        (∀ b sz, (b, sz) ∈ exactBlks → ReadableBlock b sz h) ∧
        (∀ bs v, (bs, v) ∈ strs → (@IProp.sep Heap sepAlg (IsRoCStr v bs) (fun _ => True)) h) ∧
        (@IProp.sep Heap sepAlg (StackFuel 1)
          (@IProp.sep Heap sepAlg (S.pre argVals)
            (fun hk => ∀ rv h', sepAlg.compat hk h' →
              (@IProp.sep Heap sepAlg (StackFuel 1) (S.post argVals rv)) h' →
              match dst? with
              | none => Q env (sepAlg.op hk h')
              | some d => Q (env.update d rv) (sepAlg.op hk h')))) h)
      (wp prog fn (.call dst? callee args) Q R env)
  /-- Unified compositional external libc/POSIX call rule (direct `.addrOfFn` OR indirect function pointer
  such as `Curl_cfree`/`Curl_crealloc`; supports pure, `ptrAdd`, `addrOfLocal`, and `.strLit` arguments). -/
  wp_call_ext : ∀ prog fn dst? callee sym rty ptys va args strs argVals livePtrs exactBlks (S : FnSummary Heap) Q R env,
    prog.findFn? sym = none →
    ExtValid sym.name S →
    S.paramTys = ptys →
    S.retTy = rty →
    S.variadic = va →
    PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)) →
    PureEval.evalRichExprList prog.tags env strs args = some (argVals, livePtrs, exactBlks) →
    (if va then ptys.length ≤ argVals.length else argVals.length = ptys.length) →
    (∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) → PureEval.evalCast t v = some v) →
    (∀ d, dst? = some d → ∀ rv h', S.post argVals rv h' → castLocal (fnLocalTys fn) d rv = some rv) →
    IProp.entails
      (fun h =>
        (∀ p ∈ livePtrs, LivePtr p h) ∧
        (∀ b sz, (b, sz) ∈ exactBlks → ReadableBlock b sz h) ∧
        (∀ bs v, (bs, v) ∈ strs → (@IProp.sep Heap sepAlg (IsRoCStr v bs) (fun _ => True)) h) ∧
        (@IProp.sep Heap sepAlg (S.pre argVals)
          (fun hk => ∀ rv h', sepAlg.compat hk h' →
            S.post argVals rv h' →
            match dst? with
            | none => Q env (sepAlg.op hk h')
            | some d => Q (env.update d rv) (sepAlg.op hk h'))) h)
      (wp prog fn (.call dst? callee args) Q R env)
  /-- Structural rule: noreturn external call (`exit`, `_exit`, `_Exit`, `abort`) terminating
  cleanly via `.exited` (establishes arbitrary `(Q, R)`). -/
  wp_call_ext_exit : ∀ prog fn dst? callee sym rty ptys va args strs argVals livePtrs exactBlks pre Q R env,
    prog.findFn? sym = none →
    ExtValidExit sym.name ptys rty va pre →
    PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)) →
    PureEval.evalRichExprList prog.tags env strs args = some (argVals, livePtrs, exactBlks) →
    (if va then ptys.length ≤ argVals.length else argVals.length = ptys.length) →
    (∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) → PureEval.evalCast t v = some v) →
    IProp.entails
      (fun h =>
        (∀ p ∈ livePtrs, LivePtr p h) ∧
        (∀ b sz, (b, sz) ∈ exactBlks → ReadableBlock b sz h) ∧
        (∀ bs v, (bs, v) ∈ strs → (@IProp.sep Heap sepAlg (IsRoCStr v bs) (fun _ => True)) h) ∧
        (@IProp.sep Heap sepAlg (pre argVals) (fun _ => True)) h)
      (wp prog fn (.call dst? callee args) Q R env)
  /-- Structural rule: lexical block scope `Stmt.scope decls body` for non-address-taken locals.
  Clears newly declared names on entry (rejecting uninitialized reads) and restores outer
  shadowed bindings on normal exit. -/
  wp_scope : ∀ prog fn decls body Q R env,
    decls.all (fun d => !d.isAddressTaken) = true →
    let names := decls.map (·.name)
    let envIn : AbsEnv := env.clearVals names
    let Q' : Assert Heap := fun eOut => Q (env.restoreScope eOut names)
    IProp.entails
      (wp prog (fnScope fn decls) body Q' R envIn)
      (wp prog fn (.scope decls body) Q R env)
  /-- Structural rule: lexical block scope allocating a single address-taken stack local `d`
  with fresh `BlockOwned b .stack sz ∗ ByteSlice b 0 (replicate sz none)`, binding `&d.name`
  in `env.addrs`, and reclaiming it automatically on both normal exit and early `return`. -/
  wp_scope_addr : ∀ prog fn d body Q R env,
    d.isAddressTaken = true →
    let sz := max 1 (sizeofTy prog.tags d.ty)
    sz < 2 ^ 63 →
    let cleanup (b : Nat) : IProp Heap :=
      @IProp.sep Heap sepAlg (BlockOwned b .stack sz)
        (fun h => ∃ bs, bs.length = sz ∧ ByteSlice b 0 bs h)
    IProp.entails
      (fun h => ∀ b hAlloc, sepAlg.compat h hAlloc →
        (@IProp.sep Heap sepAlg (BlockOwned b .stack sz)
          (ByteSlice b 0 (List.replicate sz none))) hAlloc →
        wp prog (fnScope fn [d]) body
          (fun eOut => @IProp.sep Heap sepAlg (cleanup b) (Q (env.restoreScope eOut [d.name])))
          (fun rv => @IProp.sep Heap sepAlg (cleanup b) (R rv))
          ((env.clearVals [d.name]).updateAddr d.name b sz) (sepAlg.op h hAlloc))
      (wp prog fn (.scope [d] body) Q R env)
  /-- Structural rule: general typed pointer load `dst = *(ty)addr` (supports `.var`, `.ptrAdd`, `.addrOfLocal`, `.cast`). -/
  wp_load_ptr : ∀ prog fn dst addr strs livePtrs exactBlks ty b off lo hi v v' Q R env,
    PureEval.evalRichExpr prog.tags env strs addr = some (.ptr b off lo hi, livePtrs, exactBlks) →
    0 ≤ off →
    lo ≤ off.toNat →
    off.toNat + sizeofTy prog.tags ty.unqual ≤ hi →
    castLocal (fnLocalTys fn) dst v = some v' →
    IProp.entails
      (fun h =>
        (∀ p ∈ livePtrs, LivePtr p h) ∧
        (∀ b' sz', (b', sz') ∈ exactBlks → ReadableBlock b' sz' h) ∧
        (∀ bs sv, (bs, sv) ∈ strs → (@IProp.sep Heap sepAlg (IsRoCStr sv bs) (fun _ => True)) h) ∧
        LivePtr (.ptr b off lo hi) h ∧
        (@IProp.sep Heap sepAlg (PointsTo prog.tags b off ty (some v)) (fun _ => True)) h ∧
        Q (env.update dst v') h)
      (wp prog fn (.load dst addr ty) Q R env)
  /-- Structural rule: general typed pointer store `*(ty)addr = val` (supports `.var`, `.ptrAdd`, `.addrOfLocal`, `.cast`). -/
  wp_store_ptr : ∀ prog fn addr strs livePtrs exactBlks ty val b off lo hi oldV? v v' Q R env,
    PureEval.evalRichExpr prog.tags env strs addr = some (.ptr b off lo hi, livePtrs, exactBlks) →
    PureEval.evalExpr env val = some v →
    PureEval.evalCast ty v = some v' →
    (∀ bits, v' ≠ .flt .f32 bits) →
    (∀ bs, v' ≠ .agg bs) →
    !ty.isConst = true →
    0 ≤ off →
    lo ≤ off.toNat →
    off.toNat + sizeofTy prog.tags ty.unqual ≤ hi →
    IProp.entails
      (fun h =>
        (∀ p ∈ livePtrs, LivePtr p h) ∧
        (∀ b' sz', (b', sz') ∈ exactBlks → ReadableBlock b' sz' h) ∧
        (∀ bs sv, (bs, sv) ∈ strs → (@IProp.sep Heap sepAlg (IsRoCStr sv bs) (fun _ => True)) h) ∧
        LivePtr (.ptr b off lo hi) h ∧
        (@IProp.sep Heap sepAlg (PointsTo prog.tags b off ty oldV?)
          (fun hk => ∀ hp, sepAlg.compat hk hp →
            PointsTo prog.tags b off ty (some v') hp →
            Q env (sepAlg.op hk hp))) h)
      (wp prog fn (.store addr ty val) Q R env)
  /-- Structural rule: byte-level load `dst = *(i8/u8)addr` backed by `ByteSlice` + `ReadableBlock`. -/
  wp_load_byte : ∀ prog fn dst addr strs livePtrs exactBlks k b off lo hi sz byte v' Q R env,
    (k = .i8 ∨ k = .u8) →
    PureEval.evalRichExpr prog.tags env strs addr = some (.ptr b off lo hi, livePtrs, exactBlks) →
    0 ≤ off →
    lo ≤ off.toNat →
    off.toNat + 1 ≤ hi →
    hi ≤ sz →
    castLocal (fnLocalTys fn) dst (.int k (PureEval.normInt k (byte.toNat : Int))) = some v' →
    IProp.entails
      (fun h =>
        (∀ p ∈ livePtrs, LivePtr p h) ∧
        (∀ b' sz', (b', sz') ∈ exactBlks → ReadableBlock b' sz' h) ∧
        (∀ bs sv, (bs, sv) ∈ strs → (@IProp.sep Heap sepAlg (IsRoCStr sv bs) (fun _ => True)) h) ∧
        ReadableBlock b sz h ∧
        (@IProp.sep Heap sepAlg (ByteSlice b off [some byte]) (fun _ => True)) h ∧
        Q (env.update dst v') h)
      (wp prog fn (.load dst addr (.int k)) Q R env)
  /-- Structural rule: byte-level store `*(i8/u8)addr = val` backed by `ByteSlice` + `WritableBlock`. -/
  wp_store_byte : ∀ prog fn addr strs livePtrs exactBlks k val b off lo hi sz oldByte? v iv Q R env,
    (k = .i8 ∨ k = .u8) →
    PureEval.evalRichExpr prog.tags env strs addr = some (.ptr b off lo hi, livePtrs, exactBlks) →
    PureEval.evalExpr env val = some v →
    PureEval.evalCast (.int k) v = some (.int k iv) →
    0 ≤ off →
    lo ≤ off.toNat →
    off.toNat + 1 ≤ hi →
    hi ≤ sz →
    IProp.entails
      (fun h =>
        (∀ p ∈ livePtrs, LivePtr p h) ∧
        (∀ b' sz', (b', sz') ∈ exactBlks → ReadableBlock b' sz' h) ∧
        (∀ bs sv, (bs, sv) ∈ strs → (@IProp.sep Heap sepAlg (IsRoCStr sv bs) (fun _ => True)) h) ∧
        WritableBlock b sz h ∧
        (@IProp.sep Heap sepAlg (ByteSlice b off [oldByte?])
          (fun hk => ∀ hp, sepAlg.compat hk hp →
            ByteSlice b off [some (UInt8.ofNat (BitVec.ofInt 8 iv).toNat)] hp →
            Q env (sepAlg.op hk hp))) h)
      (wp prog fn (.store addr (.int k) val) Q R env)
  /-- Structural rule: typed struct-field load `dst = *(ty)(&base->fld)` (non-bitfield). Read-only: preserves `h`. -/
  wp_load_field : ∀ prog fn dst base tag fld ty b off lo hi fl v v' Q R env,
    PureEval.evalExpr env base = some (.ptr b off lo hi) →
    fieldLayout? prog.tags tag fld = some fl →
    fl.bitOffset? = none →
    0 ≤ off →
    lo ≤ off.toNat + fl.offset →
    off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi →
    sizeofTy prog.tags ty.unqual ≤ sizeofTy prog.tags fl.ty →
    castLocal (fnLocalTys fn) dst v = some v' →
    IProp.entails
      (fun h =>
        (@IProp.sep Heap sepAlg (ValidPtr (.ptr b off lo hi))
          (@IProp.sep Heap sepAlg (PointsTo prog.tags b (off + fl.offset) ty (some v)) (fun _ => True))) h ∧
        Q (env.update dst v') h)
      (wp prog fn (.load dst (.fieldAddr base tag fld) ty) Q R env)
  /-- Structural rule: typed struct-field store `*(ty)(&base->fld) = val` (non-bitfield). Updates ONLY the owned field slice. -/
  wp_store_field : ∀ prog fn base tag fld ty val b off lo hi fl oldV? v v' Q R env,
    PureEval.evalExpr env base = some (.ptr b off lo hi) →
    PureEval.evalExpr env val = some v →
    PureEval.evalCast ty v = some v' →
    (∀ bits, v' ≠ .flt .f32 bits) →
    (∀ bs, v' ≠ .agg bs) →
    !ty.isConst = true →
    fieldLayout? prog.tags tag fld = some fl →
    fl.bitOffset? = none →
    !fl.ty.isConst = true →
    0 ≤ off →
    lo ≤ off.toNat + fl.offset →
    off.toNat + fl.offset + sizeofTy prog.tags fl.ty ≤ hi →
    sizeofTy prog.tags ty.unqual ≤ sizeofTy prog.tags fl.ty →
    IProp.entails
      (@IProp.sep Heap sepAlg (PointsTo prog.tags b (off + fl.offset) ty oldV?)
        (fun hk =>
          (@IProp.sep Heap sepAlg (ValidPtr (.ptr b off lo hi)) (fun _ => True)) hk ∧
          ∀ hp, sepAlg.compat hk hp →
            PointsTo prog.tags b (off + fl.offset) ty (some v') hp →
            Q env (sepAlg.op hk hp)))
      (wp prog fn (.store (.fieldAddr base tag fld) ty val) Q R env)
  /-- Structural rule: typed global-variable load `dst = *(ty)(&sym)`. Read-only: preserves `h`. -/
  wp_load_global : ∀ prog fn dst sym gty ty v v' Q R env,
    castLocal (fnLocalTys fn) dst v = some v' →
    IProp.entails
      (fun h =>
        (@IProp.sep Heap sepAlg (GlobalPointsTo prog.tags sym ty (some v)) (fun _ => True)) h ∧
        Q (env.update dst v') h)
      (wp prog fn (.load dst (.addrOfGlobal sym gty) ty) Q R env)
  /-- Structural rule: typed global-variable store `*(ty)(&sym) = val`. Updates ONLY `sym`'s slot. -/
  wp_store_global : ∀ prog fn sym gty ty val oldV? v v' Q R env,
    PureEval.evalExpr env val = some v →
    PureEval.evalCast ty v = some v' →
    (∀ bits, v' ≠ .flt .f32 bits) →
    (∀ bs, v' ≠ .agg bs) →
    !ty.isConst = true →
    IProp.entails
      (@IProp.sep Heap sepAlg (GlobalPointsTo prog.tags sym ty oldV?)
        (fun hk => ∀ hp, sepAlg.compat hk hp →
          GlobalPointsTo prog.tags sym ty (some v') hp →
          Q env (sepAlg.op hk hp)))
      (wp prog fn (.store (.addrOfGlobal sym gty) ty val) Q R env)
  /-- Prove an internal function summary `FnValid prog fn.sym S` from body WP. -/
  fnValid_of_wp : ∀ prog fn (S : FnSummary Heap),
    prog.findFn? fn.sym = some fn →
    S.variadic = fn.variadic →
    fn.locals.all (fun d => !d.isAddressTaken) = true →
    S.paramTys = fn.params.map (·.2) →
    S.retTy = fn.retTy →
    (∀ args, (if fn.variadic then fn.params.length ≤ args.length else args.length = fn.params.length) →
      (∀ t v, (t, v) ∈ (fn.params.map (·.2)).zip (args.take fn.params.length) → PureEval.evalCast t v = some v) →
      let initEnv : AbsEnv := AbsEnv.ofFn (fun name => ((fn.params.map (·.1)).zip (args.take fn.params.length)).lookup name)
      IProp.entails (S.pre args)
        (wp prog fn fn.body (fun _ => fun _ => False) (S.post args) initEnv)) →
    FnValid prog fn.sym S
  /-- Prove an internal `void` function summary `FnValid prog fn.sym S`, allowing implicit
  fall-off-the-end return (C99 §6.9.1p12) in addition to explicit `return;`. -/
  fnValid_of_wp_void : ∀ prog fn (S : FnSummary Heap),
    prog.findFn? fn.sym = some fn →
    fn.retTy.isVoid = true →
    S.variadic = fn.variadic →
    fn.locals.all (fun d => !d.isAddressTaken) = true →
    S.paramTys = fn.params.map (·.2) →
    S.retTy = fn.retTy →
    (∀ args, (if fn.variadic then fn.params.length ≤ args.length else args.length = fn.params.length) →
      (∀ t v, (t, v) ∈ (fn.params.map (·.2)).zip (args.take fn.params.length) → PureEval.evalCast t v = some v) →
      let initEnv : AbsEnv := AbsEnv.ofFn (fun name => ((fn.params.map (·.1)).zip (args.take fn.params.length)).lookup name)
      IProp.entails (S.pre args)
        (wp prog fn fn.body (fun _ => S.post args .void) (S.post args) initEnv)) →
    FnValid prog fn.sym S
  /-- Unified DSL contract introduction rule: proves `ContractHolds prog c (fuel + 1)` from body WP
  under `StackFuel fuel ∗ SpecPred args none c.pre` establishing `SpecPred args (some rv) c.post`.
  Every parameter must have an abstract value (`PureEval.hasAbsVal`): the arguments of the body WP are
  `AbsVal`s, so the rule says nothing about a function called with a struct or union. -/
  contract_of_wp : ∀ prog fn c (fuel : Nat),
    prog.findFn? c.fnSym = some fn →
    fn.locals.all (fun d => !d.isAddressTaken) = true →
    fn.retTy = c.retTy →
    fn.params.map (·.2) = c.paramTys →
    c.paramTys.all PureEval.hasAbsVal = true →
    (∀ args, args.length = c.paramTys.length →
      (∀ t v, (t, v) ∈ c.paramTys.zip args → PureEval.evalCast t v = some v) →
      let initEnv : AbsEnv := AbsEnv.ofFn (fun name => ((fn.params.map (·.1)).zip args).lookup name)
      IProp.entails (@IProp.sep Heap sepAlg (StackFuel fuel) (SpecPred args none c.pre))
        (wp prog fn fn.body (fun _ => fun _ => False)
          (fun rv => @IProp.sep Heap sepAlg (fun _ => True) (SpecPred args (some rv) c.post)) initEnv)) →
    ContractHolds prog c (fuel + 1)
  /-- Unified DSL contract introduction rule exposing initialized program + `<stdio.h>` globals
  (`StackFuel fuel ∗ (InitialGlobals prog ∗ SpecPred args none c.pre)`). -/
  contract_of_wp_globals : ∀ prog fn c (fuel : Nat),
    prog.findFn? c.fnSym = some fn →
    fn.locals.all (fun d => !d.isAddressTaken) = true →
    fn.retTy = c.retTy →
    fn.params.map (·.2) = c.paramTys →
    c.paramTys.all PureEval.hasAbsVal = true →
    (∀ args, args.length = c.paramTys.length →
      (∀ t v, (t, v) ∈ c.paramTys.zip args → PureEval.evalCast t v = some v) →
      let initEnv : AbsEnv := AbsEnv.ofFn (fun name => ((fn.params.map (·.1)).zip args).lookup name)
      IProp.entails
        (@IProp.sep Heap sepAlg (StackFuel fuel)
          (@IProp.sep Heap sepAlg (InitialGlobals prog) (SpecPred args none c.pre)))
        (wp prog fn fn.body (fun _ => fun _ => False)
          (fun rv => @IProp.sep Heap sepAlg (fun _ => True) (SpecPred args (some rv) c.post)) initEnv)) →
    ContractHolds prog c (fuel + 1)

namespace CProgramLogic

/-- Convenience specialization of `wp_call_internal` for direct calls with pure arguments. -/
theorem wp_call_internal_direct (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (dst? : Option String) (sym : SymRef) (rty : CTy)
    (ptys : List CTy) (args : List Expr) (argVals : List AbsVal) (S : FnSummary L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv)
    (hfn : L.FnValid prog sym S) (hptys : S.paramTys = ptys) (hrty : S.retTy = rty)
    (heargs : PureEval.evalExprList env args = some argVals)
    (hlen : argVals.length = ptys.length)
    (hvoid : rty.isVoid = true → dst? = none)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip argVals → PureEval.evalCast t v = some v)
    (hdst : ∀ d, dst? = some d → ∀ rv h', S.post argVals rv h' → castLocal (fnLocalTys fn) d rv = some rv) :
    IProp.entails
      (@IProp.sep L.Heap L.sepAlg (L.StackFuel 1)
        (@IProp.sep L.Heap L.sepAlg (S.pre argVals)
          (fun hk => ∀ rv h', L.sepAlg.compat hk h' →
            (@IProp.sep L.Heap L.sepAlg (L.StackFuel 1) (S.post argVals rv)) h' →
            match dst? with
            | none => Q env (L.sepAlg.op hk h')
            | some d => Q (env.update d rv) (L.sepAlg.op hk h'))))
      (L.wp prog fn (.call dst? (.addrOfFn sym rty ptys S.variadic) args) Q R env) := by
  intro h hp
  apply L.wp_call_internal prog fn dst? (.addrOfFn sym rty ptys S.variadic) sym rty ptys S.variadic
    args [] argVals [] [] S Q R env hfn hptys hrty rfl rfl
    (PureEval.evalRichExprList_of_evalExprList prog.tags env [] heargs)
    (by cases S.variadic <;> simp [hlen]) hvoid
    (by rw [List.take_of_length_le (by omega)]; exact hcast) hdst h
  refine ⟨(fun _ hm => by cases hm), (fun _ _ hm => by cases hm), (fun _ _ hm => by cases hm), ?_⟩
  cases dst? <;> exact hp

/-- Convenience specialization of `wp_call_ext` for direct calls with pure arguments. -/
theorem wp_call_ext_direct (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (dst? : Option String) (sym : SymRef) (rty : CTy)
    (ptys : List CTy) (va : Bool) (args : List Expr) (argVals : List AbsVal) (S : FnSummary L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv)
    (hnfn : prog.findFn? sym = none) (hext : L.ExtValid sym.name S)
    (hptys : S.paramTys = ptys) (hrty : S.retTy = rty) (hva : S.variadic = va)
    (heargs : PureEval.evalExprList env args = some argVals)
    (hlen : if va then ptys.length ≤ argVals.length else argVals.length = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) → PureEval.evalCast t v = some v)
    (hdst : ∀ d, dst? = some d → ∀ rv h', S.post argVals rv h' → castLocal (fnLocalTys fn) d rv = some rv) :
    IProp.entails
      (@IProp.sep L.Heap L.sepAlg (S.pre argVals)
        (fun hk => ∀ rv h', L.sepAlg.compat hk h' →
          S.post argVals rv h' →
          match dst? with
          | none => Q env (L.sepAlg.op hk h')
          | some d => Q (env.update d rv) (L.sepAlg.op hk h')))
      (L.wp prog fn (.call dst? (.addrOfFn sym rty ptys va) args) Q R env) := by
  intro h hp
  apply L.wp_call_ext prog fn dst? (.addrOfFn sym rty ptys va) sym rty ptys va
    args [] argVals [] [] S Q R env hnfn hext hptys hrty hva rfl
    (PureEval.evalRichExprList_of_evalExprList prog.tags env [] heargs) hlen hcast hdst h
  refine ⟨(fun _ hm => by cases hm), (fun _ _ hm => by cases hm), (fun _ _ hm => by cases hm), ?_⟩
  cases dst? <;> exact hp

/-- Derived rule: empty `do {} while (0)` (`DEBUGASSERT` lowered by `c2lean`) is a no-op. -/
theorem wp_do_while_zero_skip (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) :
    IProp.entails (Q env)
      (L.wp prog fn (.whileLoop (.intLit .i32 1)
        (.ifElse (.unary .logNot (.intLit .i32 0) (.int .i32)) .breakStmt .skip)) Q R env) := by
  apply L.wp_while_if_break prog fn _ _ Q Q R env
  intro e h hq
  exact ⟨.int .i32 1, true, by rfl, rfl, hq⟩

/-- Derived rule: sequential empty `do {} while (0); rest` reduces directly to `rest`. -/
theorem wp_do_while_zero_seq (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (rest : Stmt) (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) :
    IProp.entails (L.wp prog fn rest Q R env)
      (L.wp prog fn (.seq (.whileLoop (.intLit .i32 1)
        (.ifElse (.unary .logNot (.intLit .i32 0) (.int .i32)) .breakStmt .skip)) rest) Q R env) := by
  intro h hw
  apply L.wp_seq prog fn _ rest Q R env h
  exact wp_do_while_zero_skip L prog fn (L.wp prog fn rest Q R) R env h hw

/-- Derived rule: single-pass `do { body } while (0)` reduces directly to `body`. -/
theorem wp_do_while_zero_body (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (body : Stmt) (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) :
    IProp.entails (L.wp prog fn body Q R env)
      (L.wp prog fn (.whileLoop (.intLit .i32 1)
        (.seq body (.ifElse (.unary .logNot (.intLit .i32 0) (.int .i32)) .breakStmt .skip))) Q R env) := by
  apply L.wp_while_post_break prog fn body _ (L.wp prog fn body Q R) Q R env
  intro e h hwp
  refine L.wp_conseq prog fn body Q _ R R e ?_ (fun _ => IProp.entails_refl _) h hwp
  intro e' h' hq
  exact ⟨.int .i32 1, true, by rfl, rfl, hq⟩

/-- Convenience specialization of `wp_call_ext` for indirect function-pointer calls
(e.g. `Curl_cfree`, `Curl_crealloc`) with pure arguments. -/
theorem wp_call_ext_indirect (L : CProgramLogic)
    (prog : Program) (fn : FnDef) (dst? : Option String) (callee : Expr)
    (sym : SymRef) (rty : CTy) (ptys : List CTy) (va : Bool)
    (args : List Expr) (argVals : List AbsVal) (S : FnSummary L.Heap)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv)
    (hnfn : prog.findFn? sym = none) (hext : L.ExtValid sym.name S)
    (hptys : S.paramTys = ptys) (hrty : S.retTy = rty) (hva : S.variadic = va)
    (hcal : PureEval.evalExpr env callee = some (.fnPtr sym (.fnPtr rty ptys va)))
    (heargs : PureEval.evalExprList env args = some argVals)
    (hlen : if va then ptys.length ≤ argVals.length else argVals.length = ptys.length)
    (hcast : ∀ t v, (t, v) ∈ ptys.zip (argVals.take ptys.length) → PureEval.evalCast t v = some v)
    (hdst : ∀ d, dst? = some d → ∀ rv h', S.post argVals rv h' → castLocal (fnLocalTys fn) d rv = some rv) :
    IProp.entails
      (@IProp.sep L.Heap L.sepAlg (S.pre argVals)
        (fun hk => ∀ rv h', L.sepAlg.compat hk h' →
          S.post argVals rv h' →
          match dst? with
          | none => Q env (L.sepAlg.op hk h')
          | some d => Q (env.update d rv) (L.sepAlg.op hk h')))
      (L.wp prog fn (.call dst? callee args) Q R env) := by
  intro h hp
  apply L.wp_call_ext prog fn dst? callee sym rty ptys va
    args [] argVals [] [] S Q R env hnfn hext hptys hrty hva hcal
    (PureEval.evalRichExprList_of_evalExprList prog.tags env [] heargs) hlen hcast hdst h
  refine ⟨(fun _ hm => by cases hm), (fun _ _ hm => by cases hm), (fun _ _ hm => by cases hm), ?_⟩
  cases dst? <;> exact hp

end CProgramLogic

/-- All public contracts in `contracts` hold on `linkTUs tus` under abstract program logic `L`
with initial call-stack budget `stackBudget`. -/
def AllContractsHold (L : CProgramLogic) (tus : List TranslationUnit)
    (contracts : List FnContract) (stackBudget : Nat := 64) : Prop :=
  let prog := linkTUs tus
  ∀ c ∈ contracts, L.ContractHolds prog c stackBudget

end Logic.Interface
