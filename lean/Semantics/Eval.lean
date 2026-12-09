import Core.IR
import Semantics.Ext

/-!
# Shared Pure Expression & Pointer Evaluation (`Semantics.Eval`)

Single source of truth for pure C11 value evaluation, integer/float arithmetic,
casts, pointer arithmetic (`evalPtrAddWith`), and pointer comparison (`evalPtrCmpWith`),
used by the trusted `Semantics.step`.
-/

namespace Semantics.Eval

open Core Semantics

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
  | .flt f => some f.isTruthy
  | .ptr _ _ _ | .fnPtr _ _ => some true
  | .null => some false
  | _ => none

def evalFloatBinary (op : BinOp) (a b : FloatVal) : Option Val :=
  if a.kind == .f32 && b.kind == .f32 then
    let (x, y) := (Float32.ofBits a.bits.toUInt32, Float32.ofBits b.bits.toUInt32)
    match op with
    | .add => some (.flt ⟨.f32, (x + y).toBits.toUInt64⟩) | .sub => some (.flt ⟨.f32, (x - y).toBits.toUInt64⟩)
    | .mul => some (.flt ⟨.f32, (x * y).toBits.toUInt64⟩) | .div => if y != 0.0 then some (.flt ⟨.f32, (x / y).toBits.toUInt64⟩) else none
    | .eq => some (.int .i32 (if x == y then 1 else 0)) | .ne => some (.int .i32 (if x != y then 1 else 0))
    | .lt => some (.int .i32 (if x < y then 1 else 0)) | .le => some (.int .i32 (if x <= y then 1 else 0))
    | .gt => some (.int .i32 (if x > y then 1 else 0)) | .ge => some (.int .i32 (if x >= y then 1 else 0))
    | _ => none
  else
    let (x, y) := (a.toFloat, b.toFloat)
    match op with
    | .add => some (.flt ⟨.f64, (x + y).toBits⟩) | .sub => some (.flt ⟨.f64, (x - y).toBits⟩)
    | .mul => some (.flt ⟨.f64, (x * y).toBits⟩) | .div => if y != 0.0 then some (.flt ⟨.f64, (x / y).toBits⟩) else none
    | .eq => some (.int .i32 (if x == y then 1 else 0)) | .ne => some (.int .i32 (if x != y then 1 else 0))
    | .lt => some (.int .i32 (if x < y then 1 else 0)) | .le => some (.int .i32 (if x <= y then 1 else 0))
    | .gt => some (.int .i32 (if x > y then 1 else 0)) | .ge => some (.int .i32 (if x >= y then 1 else 0))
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
    | .add => ofIntExact ck (n1 + n2) | .sub => ofIntExact ck (n1 - n2) | .mul => ofIntExact ck (n1 * n2)
    | .div => guard (n2 != 0); ofIntExact ck (Int.tdiv n1 n2)
    | .mod => guard (n2 != 0); let _ ← ofIntExact ck (Int.tdiv n1 n2); ofIntExact ck (Int.tmod n1 n2)
    | .bitAnd => some (.int ck (c1 &&& c2)) | .bitOr => some (.int ck (c1 ||| c2)) | .bitXor => some (.int ck (c1 ^^^ c2))
    | .eq => some (.int .i32 (if n1 == n2 then 1 else 0)) | .ne => some (.int .i32 (if n1 != n2 then 1 else 0))
    | .lt => some (.int .i32 (if n1 < n2 then 1 else 0)) | .le => some (.int .i32 (if n1 ≤ n2 then 1 else 0))
    | .gt => some (.int .i32 (if n1 > n2 then 1 else 0)) | .ge => some (.int .i32 (if n1 ≥ n2 then 1 else 0))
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
      let iv ← f.truncToInt?
      guard (k.inRange iv)
      return ofIntCast k iv
    | _ => none
  else match ut, v with
    | .bool, _ => (isTruthy v).map .bool
    | .flt k, .flt f => some (.flt (if f.kind == k then f else FloatVal.ofFloat k f.toFloat))
    | .flt k, .int k1 bv => some (.flt (FloatVal.ofInt k (if k1.signed then bv.toInt else (bv.toNat : Int))))
    | .flt k, .bool b => some (.flt (FloatVal.ofInt k (if b then 1 else 0)))
    | .ptr _, .null => some .null
    | .ptr _, .ptr b o s => some (.ptr b o s)
    | .ptr elem, .fnPtr sym sig => if elem.unqual.isVoid then some (.fnPtr sym sig) else none
    | .ptr _, .int _ bv => if bv.toNat == 0 then some .null else none
    | .fnPtr _ _ _, .null => some .null
    | .fnPtr r ps va, .int _ bv =>
      if bv.toNat == 0 then some .null
      else if r.isVoid && ps == [.int .i32] && !va then
        if bv.toNat == 1 then some (.fnPtr ⟨some "__posix__", "SIG_IGN"⟩ (.fnPtr r ps va))
        else if bv.toInt == -1 then some (.fnPtr ⟨some "__posix__", "SIG_ERR"⟩ (.fnPtr r ps va))
        else none
      else none
    | .fnPtr r ps va, .fnPtr sym sig =>
      some (.fnPtr sym (if sig.unqual == .fnPtr r ps va then sig else .fnPtr r ps va))
    | .structTy _, .agg bs | .unionTy _, .agg bs => some (.agg bs)
    | _, _ => none

/-- Subobject-bounded pointer addition, parameterized by block-size lookup. -/
def evalPtrAddWith (blockSize? : BlockId → Option Nat)
    (elemSz : Nat) (p : Val) (idx : Int) : Option Val :=
  if idx == 0 then
    match p with
    | .null => some .null
    | .ptr b o s =>
      match blockSize? b with
      | some bsz =>
        if 0 ≤ o.toInt && decide (s.lo ≤ o.toInt.toNat ∧ o.toInt.toNat ≤ s.hi ∧ s.hi ≤ bsz)
        then some (.ptr b o s) else none
      | none => none
    | _ => none
  else match p with
    | .ptr b off sub => do
      let bsz ← blockSize? b
      let stepSz : Int := max 1 elemSz
      let newOff := off.toInt + idx * stepSz
      guard (0 ≤ newOff && decide (sub.lo ≤ newOff.toNat ∧ newOff.toNat ≤ sub.hi ∧ sub.hi ≤ bsz))
      return .ptr b (Int64.ofInt newOff) sub
    | _ => none

/-- Pointer and function-pointer comparison, parameterized by live block `(baseAddr, size)`. -/
def evalPtrCmpWith (blockInfo : BlockId → Option (UInt64 × Nat)) (op : BinOp) (v1 v2 : Val) : Option Val :=
  let eqVal (b : Bool) : Option Val := match op with
    | .eq => some (.int .i32 (if b then 1 else 0))
    | .ne => some (.int .i32 (if b then 0 else 1))
    | _ => none
  match v1, v2 with
  | .null, .null => eqVal true
  | .fnPtr s1 _, .fnPtr s2 _ => eqVal (s1 == s2)
  | .fnPtr _ _, .null | .null, .fnPtr _ _ => eqVal false
  | .ptr b1 o1 _, .ptr b2 o2 _ =>
    do
      let (ba1, sz1) ← blockInfo b1
      let (ba2, sz2) ← blockInfo b2
      match op with
      | .eq | .ne =>
        if b1 == b2 then eqVal (o1 == o2)
        else if (o1.toInt == (sz1 : Int) && o2.toInt == 0) ||
                (o2.toInt == (sz2 : Int) && o1.toInt == 0) then
          eqVal ((ba1.toNat : Int) + o1.toInt == (ba2.toNat : Int) + o2.toInt)
        else eqVal false
      | .lt | .le | .gt | .ge => do
        guard (b1 == b2)
        let b := match op with
          | .lt => decide (o1.toInt < o2.toInt) | .le => decide (o1.toInt ≤ o2.toInt)
          | .gt => decide (o1.toInt > o2.toInt) | _ => decide (o1.toInt ≥ o2.toInt)
        return .int .i32 (if b then 1 else 0)
      | _ => none
  | .ptr b _ _, .null | .null, .ptr b _ _ =>
    if (blockInfo b).isNone then none
    else eqVal false
  | _, _ => none

end Semantics.Eval
