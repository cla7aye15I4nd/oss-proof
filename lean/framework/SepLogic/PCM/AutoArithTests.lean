import SepLogic.PCM.AutoArith

/-!
# Tests of `pcm_bound`

The conditions of the semantics of C's signed operators, in the form in which the stepper
meets them, proved from hypotheses in the form in which the stepper leaves branch guards.
Function-level tests (`pcm_run` on a body) are in `SegmentTests.lean`, section 6c.
-/

namespace SepLogic.PCM.AutoArithTests

open SepLogic.PCM

/-! ## Masks and shifts: `(x & 255) << 8` on a promoted `uint16_t` -/

example : 0 ≤ (BitVec.ofInt 32 8).toInt ∧ (BitVec.ofInt 32 8).toInt < ((32 : Nat) : Int) := by
  pcm_bound

example (x : BitVec 16) :
    0 ≤ (BitVec.ofInt 32 ↑x.toNat &&& BitVec.ofInt 32 (BitVec.ofInt 32 255).toInt).toInt := by
  pcm_bound

example (x : BitVec 16) :
    -2 ^ (32 - 1) ≤ (BitVec.ofInt 32 ↑x.toNat &&& BitVec.ofInt 32 (BitVec.ofInt 32 255).toInt).toInt *
        2 ^ (BitVec.ofInt 32 8).toInt.toNat ∧
      (BitVec.ofInt 32 ↑x.toNat &&& BitVec.ofInt 32 (BitVec.ofInt 32 255).toInt).toInt *
        2 ^ (BitVec.ofInt 32 8).toInt.toNat ≤ 2 ^ (32 - 1) - 1 := by
  pcm_bound

/-! ## A guard as the stepper leaves it: `if (us >= 1000000)` -/

example (us : BitVec Machine.IntKind.i64.bits)
    (h : (if C99.Sem.cmpOrd .ge
        (if (Machine.IntKind.i64.usualArith .i32).signed = true then
          (BitVec.ofInt (Machine.IntKind.i64.usualArith .i32).bits us.toInt).toInt else 0)
        (BitVec.ofInt 64 (BitVec.ofInt 32 1000000).toInt).toInt = true then (1 : Int) else 0) ≠ 0) :
    ¬ (BitVec.ofInt 64 (us.toInt.tdiv 1000000)).toInt = 0 := by
  pcm_bound

/-! ## A precondition that is an implication: the product is representable where computed -/

example (size us : BitVec Machine.IntKind.i64.bits)
    (hno : us.toInt < 1 ∨ size.toInt < 9223372036854 →
      -9223372036854775808 ≤ size.toInt * 1000000 ∧ size.toInt * 1000000 ≤ 9223372036854775807)
    (h : us.toInt < 1) :
    -2 ^ (64 - 1) ≤
      (BitVec.ofInt 64 size.toInt).toInt * (BitVec.ofInt 64 (BitVec.ofInt 32 1000000).toInt).toInt ∧
    (BitVec.ofInt 64 size.toInt).toInt * (BitVec.ofInt 64 (BitVec.ofInt 32 1000000).toInt).toInt ≤
      2 ^ (64 - 1) - 1 := by
  pcm_bound

/-! ## Division by a divisor that is not a numeral -/

example (a us : BitVec 64) (h : ¬ us.toInt < 1) :
    -2 ^ (64 - 1) ≤ (BitVec.ofInt 64 a.toInt).toInt.tdiv (BitVec.ofInt 64 us.toInt).toInt ∧
    (BitVec.ofInt 64 a.toInt).toInt.tdiv (BitVec.ofInt 64 us.toInt).toInt ≤ 2 ^ (64 - 1) - 1 := by
  pcm_bound

example (size us : BitVec Machine.IntKind.i64.bits)
    (hno : us.toInt < 1 ∨ size.toInt < 9223372036854 →
      -9223372036854775808 ≤ size.toInt * 1000000 ∧ size.toInt * 1000000 ≤ 9223372036854775807)
    (h1 : ¬ us.toInt < 1) (h2 : size.toInt < 9223372036854) :
    -2 ^ (64 - 1) ≤
      (BitVec.ofInt 64 (BitVec.ofInt 64 ((BitVec.ofInt 64 size.toInt).toInt *
        (BitVec.ofInt 64 (BitVec.ofInt 32 1000000).toInt).toInt)).toInt).toInt.tdiv
          (BitVec.ofInt 64 us.toInt).toInt ∧
      (BitVec.ofInt 64 (BitVec.ofInt 64 ((BitVec.ofInt 64 size.toInt).toInt *
        (BitVec.ofInt 64 (BitVec.ofInt 32 1000000).toInt).toInt)).toInt).toInt.tdiv
          (BitVec.ofInt 64 us.toInt).toInt ≤ 2 ^ (64 - 1) - 1 := by
  pcm_bound

/-! ## What does not hold is not proved -/

example (us : BitVec 64) (h1 : ¬ us.toInt < 1) : 0 < us.toInt := by
  fail_if_success (have : (BitVec.ofInt 64 us.toInt).toInt = 0 := by pcm_bound)
  omega

end SepLogic.PCM.AutoArithTests
