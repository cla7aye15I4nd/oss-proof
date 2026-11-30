import Zlib.Proof.Math.HdrSmallCert1
import Zlib.Proof.Math.HdrSmallCert2
import Zlib.Proof.Math.HdrSmallCert3
import Zlib.Proof.Math.HdrSmallCert4
import Zlib.Proof.Math.HdrSmallCert5
import Zlib.Proof.Math.HdrSmallCert6
import Zlib.Proof.Math.HdrSmallCert7
import Zlib.Proof.Math.HdrSmallCert8
import Zlib.Proof.Math.HdrSmallCert9
import Zlib.Proof.Math.HdrSmallCert10
import Zlib.Proof.Math.HdrSmallCert11
import Zlib.Proof.Math.HdrSmallCert12
import Zlib.Proof.Math.HdrSmallCert13
import Zlib.Proof.Math.HdrSmallCert14

/-! All depth cases of the LP relaxation (`LPCons DL DD v → LPGoal v` for `1 ≤ DL, DD ≤ 11`). -/

namespace Zlib.Proof.HdrSmall

theorem lp_all (v : LPV) : ∀ DL, 1 ≤ DL → DL ≤ 11 → ∀ DD, 1 ≤ DD → DD ≤ 11 →
    LPCons DL DD v → LPGoal v := by
  intro DL h1 h2 DD h3 h4
  have hDL : DL = 1 ∨ DL = 2 ∨ DL = 3 ∨ DL = 4 ∨ DL = 5 ∨ DL = 6 ∨ DL = 7 ∨ DL = 8 ∨ DL = 9 ∨
    DL = 10 ∨ DL = 11 := by omega
  have hDD : DD = 1 ∨ DD = 2 ∨ DD = 3 ∨ DD = 4 ∨ DD = 5 ∨ DD = 6 ∨ DD = 7 ∨ DD = 8 ∨ DD = 9 ∨
    DD = 10 ∨ DD = 11 := by omega
  clear h1 h2 h3 h4
  rcases hDL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_1_1 v
    · exact cert_1_2 v
    · exact cert_1_3 v
    · exact cert_1_4 v
    · exact cert_1_5 v
    · exact cert_1_6 v
    · exact cert_1_7 v
    · exact cert_1_8 v
    · exact cert_1_9 v
    · exact cert_1_10 v
    · exact cert_1_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_2_1 v
    · exact cert_2_2 v
    · exact cert_2_3 v
    · exact cert_2_4 v
    · exact cert_2_5 v
    · exact cert_2_6 v
    · exact cert_2_7 v
    · exact cert_2_8 v
    · exact cert_2_9 v
    · exact cert_2_10 v
    · exact cert_2_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_3_1 v
    · exact cert_3_2 v
    · exact cert_3_3 v
    · exact cert_3_4 v
    · exact cert_3_5 v
    · exact cert_3_6 v
    · exact cert_3_7 v
    · exact cert_3_8 v
    · exact cert_3_9 v
    · exact cert_3_10 v
    · exact cert_3_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_4_1 v
    · exact cert_4_2 v
    · exact cert_4_3 v
    · exact cert_4_4 v
    · exact cert_4_5 v
    · exact cert_4_6 v
    · exact cert_4_7 v
    · exact cert_4_8 v
    · exact cert_4_9 v
    · exact cert_4_10 v
    · exact cert_4_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_5_1 v
    · exact cert_5_2 v
    · exact cert_5_3 v
    · exact cert_5_4 v
    · exact cert_5_5 v
    · exact cert_5_6 v
    · exact cert_5_7 v
    · exact cert_5_8 v
    · exact cert_5_9 v
    · exact cert_5_10 v
    · exact cert_5_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_6_1 v
    · exact cert_6_2 v
    · exact cert_6_3 v
    · exact cert_6_4 v
    · exact cert_6_5 v
    · exact cert_6_6 v
    · exact cert_6_7 v
    · exact cert_6_8 v
    · exact cert_6_9 v
    · exact cert_6_10 v
    · exact cert_6_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_7_1 v
    · exact cert_7_2 v
    · exact cert_7_3 v
    · intro h
      rcases Nat.lt_or_ge (v.hA 1 + v.hB 1 + v.e 1) 2 with hL | hL
      · rcases Nat.lt_or_ge (v.hD 1) 2 with hD | hD
        · rcases (show v.hA 1 + v.hB 1 + v.e 1 = 0 ∨ v.hA 1 + v.hB 1 + v.e 1 = 1 by omega) with a | a <;>
          rcases (show v.hD 1 = 0 ∨ v.hD 1 = 1 by omega) with b | b
          · exact cert_7_4_0_0 v h a b
          · exact cert_7_4_0_1 v h a b
          · exact cert_7_4_1_0 v h a b
          · exact cert_7_4_1_1 v h a b
        · rcases (show v.hA 1 + v.hB 1 + v.e 1 = 0 ∨ v.hA 1 + v.hB 1 + v.e 1 = 1 by omega) with a | a
          · exact cert_7_4_0_2 v h a hD
          · exact cert_7_4_1_2 v h a hD
      · rcases Nat.lt_or_ge (v.hD 1) 2 with hD | hD
        · rcases (show v.hD 1 = 0 ∨ v.hD 1 = 1 by omega) with b | b
          · exact cert_7_4_2_0 v h hL b
          · exact cert_7_4_2_1 v h hL b
        · exact cert_7_4_2_2 v h hL hD
    · intro h
      rcases Nat.lt_or_ge (v.hA 1 + v.hB 1 + v.e 1) 2 with hL | hL
      · rcases Nat.lt_or_ge (v.hD 1) 2 with hD | hD
        · rcases (show v.hA 1 + v.hB 1 + v.e 1 = 0 ∨ v.hA 1 + v.hB 1 + v.e 1 = 1 by omega) with a | a <;>
          rcases (show v.hD 1 = 0 ∨ v.hD 1 = 1 by omega) with b | b
          · exact cert_7_5_0_0 v h a b
          · exact cert_7_5_0_1 v h a b
          · exact cert_7_5_1_0 v h a b
          · exact cert_7_5_1_1 v h a b
        · rcases (show v.hA 1 + v.hB 1 + v.e 1 = 0 ∨ v.hA 1 + v.hB 1 + v.e 1 = 1 by omega) with a | a
          · exact cert_7_5_0_2 v h a hD
          · exact cert_7_5_1_2 v h a hD
      · rcases Nat.lt_or_ge (v.hD 1) 2 with hD | hD
        · rcases (show v.hD 1 = 0 ∨ v.hD 1 = 1 by omega) with b | b
          · exact cert_7_5_2_0 v h hL b
          · exact cert_7_5_2_1 v h hL b
        · exact cert_7_5_2_2 v h hL hD
    · exact cert_7_6 v
    · exact cert_7_7 v
    · exact cert_7_8 v
    · exact cert_7_9 v
    · exact cert_7_10 v
    · exact cert_7_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_8_1 v
    · exact cert_8_2 v
    · exact cert_8_3 v
    · exact cert_8_4 v
    · exact cert_8_5 v
    · exact cert_8_6 v
    · exact cert_8_7 v
    · exact cert_8_8 v
    · exact cert_8_9 v
    · exact cert_8_10 v
    · exact cert_8_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_9_1 v
    · exact cert_9_2 v
    · exact cert_9_3 v
    · exact cert_9_4 v
    · exact cert_9_5 v
    · exact cert_9_6 v
    · exact cert_9_7 v
    · exact cert_9_8 v
    · exact cert_9_9 v
    · exact cert_9_10 v
    · exact cert_9_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_10_1 v
    · exact cert_10_2 v
    · exact cert_10_3 v
    · exact cert_10_4 v
    · exact cert_10_5 v
    · exact cert_10_6 v
    · exact cert_10_7 v
    · exact cert_10_8 v
    · exact cert_10_9 v
    · exact cert_10_10 v
    · exact cert_10_11 v
  · rcases hDD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cert_11_1 v
    · exact cert_11_2 v
    · exact cert_11_3 v
    · exact cert_11_4 v
    · exact cert_11_5 v
    · exact cert_11_6 v
    · exact cert_11_7 v
    · exact cert_11_8 v
    · exact cert_11_9 v
    · exact cert_11_10 v
    · exact cert_11_11 v

end Zlib.Proof.HdrSmall
