import Zlib.Proof.TreesHdrSmallVOf
import Zlib.Proof.Math.HdrSmallCertAll

/-!
# From the LP certificates to `HdrTinyObl` (`Zlib.Proof.TreesHdrSmallBridge`)

`vOf` assembles the relaxation quantities (`HdrSmall.LPV`) of one dynamic block: leaf counts and
weights per length and region, RLE symbol counts of both trees (zero symbols split at the
end-of-block code), zero-run counts, block size. `hdrTinyObl_of_bridge` derives `HdrTinyObl`
from `HdrSmall.lp_all` (the 137 Lean-checked certificates) and the bridge statement
`HdrTinyBridge` (`LPCons` holds for `vOf` in the block's depth case).
-/

namespace Zlib.Proof.HdrSmall

open C99 C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesScan Zlib.Proof.TreesSend Zlib.Proof.TreesHdrSmall
  Zlib.Proof.TreesHdrSmallFinal

/-- **Bridge** (open part of `HdrTinyObl`): for every input admitted by `HdrTinyObl`, the
relaxation facts `LPCons` hold for `vOf` in the depth case `(mx lLen 286, max 1 (mx dLen 30))`. -/
def HdrTinyBridge : Prop :=
  ∀ (pblk : C99.Block) (litBuf n bv0 maxL maxD blcodes : Nat) (lLen dLen blLen : Nat → Nat),
    128 ≤ litBuf → litBuf < 252 →
    n ≤ litBuf - 1 → bv0 ≤ 16 →
    256 ≤ maxL → maxL ≤ 285 → maxD ≤ 29 → blcodes ≤ 19 →
    (∀ j < n, symDistAt pblk litBuf j ≤ 32768) →
    (∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15) →
    (∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15) →
    (∀ i < 286, lLen i ≤ 15) → (∀ i < 30, dLen i ≤ 15) →
    (∀ b < 19, blLen b ≤ 7) →
    rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15 →
    rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15 →
    DynTreeNearOpt pblk litBuf n lLen dLen →
    DummyOnly (symLtreeFreq pblk litBuf n) lLen 286 →
    DummyOnly (symDtreeFreq pblk litBuf n) dLen 30 →
    FibDepth (symLtreeFreq pblk litBuf n) lLen 286 →
    FibDepth (symDtreeFreq pblk litBuf n) dLen 30 →
    FibWeight (symLtreeFreq pblk litBuf n) lLen 286 →
    FibWeight (symDtreeFreq pblk litBuf n) dLen 30 →
    BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD →
    (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256 →
    LPCons (mx lLen 286) (max 1 (mx dLen 30))
      (vOf pblk litBuf n maxL maxD
        (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) lLen dLen)

/-- **`HdrTinyObl` from the bridge** and the 137 LP certificates (`lp_all`). -/
theorem hdrTinyObl_of_bridge (hB : HdrTinyBridge) : HdrTinyObl := by
  intro pblk litBuf n bv0 maxL maxD blcodes lLen dLen blLen hlb1 hlb2 hn hbv0 hmaxL1 hmaxL2
    hmaxD2 hbc hdist hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hdumL hdumD hfibL hfibD hfwL
    hfwD hblnear hopt
  have hc := hB pblk litBuf n bv0 maxL maxD blcodes lLen dLen blLen hlb1 hlb2 hn hbv0 hmaxL1
    hmaxL2 hmaxD2 hbc hdist hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hdumL hdumD hfibL hfibD
    hfwL hfwD hblnear hopt
  have hWL := TreesNearOpt.symLtreeFreq_weight_le pblk litBuf n
  have hWD := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
  have hL11 := len_le_11 hfibL (by omega)
  have hD11 := len_le_11 hfibD (by omega)
  have h256 := (hl_act 256 (by decide) (by
    have := (TreesHdrSmallPrefix.symFreq_counts pblk litBuf hdist n (Nat.le_refl _)).2.1
    omega)).1
  obtain ⟨iL, hiL, hiLe⟩ := mx_attained lLen 286 (by decide)
  obtain ⟨iD, hiD, hiDe⟩ := mx_attained dLen 30 (by decide)
  have hDL1 : 1 ≤ mx lLen 286 := Nat.le_trans h256 (le_mx lLen 286 256 (by decide))
  have hDL2 : mx lLen 286 ≤ 11 := by rw [← hiLe]; exact hL11 iL hiL
  have hDD2 : max 1 (mx dLen 30) ≤ 11 := by
    have := hD11 iD hiD; rw [hiDe] at this; omega
  have hg := lp_all _ _ hDL1 hDL2 _ (Nat.le_max_left _ _) hDD2 hc
  unfold LPGoal vOf at hg
  simp only at hg
  omega

end Zlib.Proof.HdrSmall
