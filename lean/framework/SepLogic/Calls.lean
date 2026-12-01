import SepLogic.Flow

/-! Argument-coercion helpers (re-exporting heap call decomposition from `SepLogic.Flow`). -/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-- An `unsigned long` converted to the same `size_t` representation is unchanged. -/
theorem u64_arg (x : BitVec 64) :
    BitVec.ofInt IntKind.u64.bits
      (if IntKind.u64.signed = true then x.toInt else (x.toNat : Int)) = x := by
  show BitVec.ofInt 64 (x.toNat : Int) = x
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem u64_arg' (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end C99.Logic
