import Zlib.Proof.Gzwrite.InvTransferD

/-! # `Int64` offset arithmetic (`Zlib.Proof.GzwriteI64`) -/

namespace Zlib.Proof

theorem gzw_i64_ofInt_add (x d : Int) : Int64.ofInt ((Int64.ofInt x).toInt + d) = Int64.ofInt (x + d) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_ofInt]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt, Int64.toInt_ofInt]
  exact Int.bmod_add_bmod

end Zlib.Proof
