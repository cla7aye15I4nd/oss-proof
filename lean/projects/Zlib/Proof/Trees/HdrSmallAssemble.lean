import Zlib.Proof.Trees.HdrSmallFields

/-!
# `LPCons` for the block quantities (`Zlib.Proof.TreesHdrSmallAssemble`)

`lpcons_vOf`: every field of `HdrSmall.LPCons` for `vOf`, from the `HdrTinyObl` hypotheses, except
the RLE zero-run / dummy facts collected in `RLEFacts` (taken as a hypothesis).
-/

namespace Zlib.Proof.HdrSmall

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesScan Zlib.Proof.TreesSend Zlib.Proof.TreesHdrSmall
  Zlib.Proof.TreesHdrSmallFinal

/-- **Residual RLE / dummy facts** (not yet Lean-proved): per-region zero-symbol coverage, zero-run
counts and chunk counts of the RLE of both length arrays, the dummy-leaf counts, and nonemptiness
of the distance tree. All are statements about `vOf` (independent of the header value). -/
structure RLEFacts (DL DD : Nat) (v : LPV) : Prop where
  covZA : v.z0A + 3 * v.z17A + 11 * v.z18A + S11 v.hA ≤ 256
  covZB : v.z0B + 3 * v.z17B + 11 * v.z18B + S11 v.hB ≤ 29
  covZD : v.z0D + 3 * v.z17D + 11 * v.z18D + S11 v.hD ≤ 30
  runsA : v.RA ≤ S11 v.hA + 1
  runsB : v.RB ≤ S11 v.hB + 1
  runsD : v.RD ≤ S11 v.hD + 1
  runsZA : v.RA + S11 v.hA ≤ 256
  runsZB : v.RB + S11 v.hB ≤ 29
  runsZD : v.RD + S11 v.hD ≤ 30
  chunkA : v.z0A + 2 * v.z17A + 2 * v.z18A ≤ 2 * v.RA + 4
  chunkB : v.z0B + 2 * v.z17B + 2 * v.z18B ≤ 2 * v.RB
  chunkD : v.z0D + 2 * v.z17D + 2 * v.z18D ≤ 2 * v.RD
  dummies : S11 v.dd ≤ if DD = 1 then 3 else 0
  dummiesL : S11 v.da ≤ if DL = 1 then 3 else 0
  maxD : 1 ≤ v.hD DD

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **`LPCons` for the block quantities**, from the `HdrTinyObl` hypotheses and `RLEFacts`. -/
theorem lpcons_vOf {pblk : Machine.Block} {litBuf n maxL maxD blcodes : Nat} {lLen dLen blLen : Nat → Nat}
    (hlb1 : 128 ≤ litBuf) (hlb2 : litBuf < 252) (hn : n ≤ litBuf - 1)
    (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hkrL : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hkrD : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hdumL : DummyOnly (symLtreeFreq pblk litBuf n) lLen 286)
    (hfibL : FibDepth (symLtreeFreq pblk litBuf n) lLen 286)
    (hfibD : FibDepth (symDtreeFreq pblk litBuf n) dLen 30)
    (hfwL : FibWeight (symLtreeFreq pblk litBuf n) lLen 286)
    (hfwD : FibWeight (symDtreeFreq pblk litBuf n) dLen 30)
    (hblnear : BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD)
    (hopt : (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256)
    (hR : RLEFacts (mx lLen 286) (max 1 (mx dLen 30))
      (vOf pblk litBuf n maxL maxD
        (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) lLen dLen)) :
    LPCons (mx lLen 286) (max 1 (mx dLen 30))
      (vOf pblk litBuf n maxL maxD
        (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) lLen dLen) := by
  have hWL := TreesNearOpt.symLtreeFreq_weight_le pblk litBuf n
  have hWD := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
  have hl11 := len_le_11 hfibL (by omega)
  have hd11 := len_le_11 hfibD (by omega)
  have hF256 := (TreesHdrSmallPrefix.symFreq_counts pblk litBuf hdist n (Nat.le_refl _)).2.1
  have h256 := (hl_act 256 (by decide) (by omega)).1
  obtain ⟨jL, hjL, hjLe⟩ := mx_attained lLen 286 (by decide)
  obtain ⟨jD, hjD, hjDe⟩ := mx_attained dLen 30 (by decide)
  have hjL0 : lLen jL ≠ 0 := by
    have := le_mx lLen 286 256 (by decide); omega
  have hLle : ∀ i < 286, lLen i ≤ mx lLen 286 := le_mx lLen 286
  have hDle : ∀ i < 30, dLen i ≤ max 1 (mx dLen 30) := fun i hi =>
    Nat.le_trans (le_mx dLen 30 i hi) (Nat.le_max_right _ _)
  have hFL : ∀ i < 286, symLtreeFreq pblk litBuf n i ≤ 251 := fun i hi => by
    have := le_rs (F := symLtreeFreq pblk litBuf n) hi; omega
  have hFD : ∀ i < 30, symDtreeFreq pblk litBuf n i ≤ 251 := fun i hi => by
    have := le_rs (F := symDtreeFreq pblk litBuf n) hi; omega
  have hFlL : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → lLen i ≠ 0 := fun i hi hF => by
    have := (hl_act i hi hF).1; omega
  have hFlD : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → dLen i ≠ 0 := fun i hi hF => by
    have := (hd_act i hi hF).1; omega
  have hjL0' := hjL0
  rw [hjLe] at hjL0'
  have hle256 := le_mx lLen 286 256 (by decide)
  generalize mx lLen 286 = DL at hjLe hLle hR hjL0' hle256 ⊢
  -- the distance-tree depth is attained at `jD` when the tree is nonempty
  have hmD : mx dLen 30 = max 1 (mx dLen 30) ∨ mx dLen 30 = 0 := by omega
  -- no literal-tree dummies above index 2
  have hdumB : ∀ l, l ≠ 0 → dumIn (symLtreeFreq pblk litBuf n) lLen 257 286 l = 0 := fun l hl0 =>
    rs_eq_zero (fun i hi => ite_eq_right (fun h => by
      have := hdumL i hi h.2.2 (by rw [h.2.1]; exact hl0); omega))
  refine
    { eob := f_eob h256 (hl11 256 (by decide))
      kraftL := f_kraftL hl11 hkrL
      kraftD := f_kraftD hd11 hkrD
      covL := f_covL (fun i hi => by have := hl11 i hi; omega) hmaxL2
      covD := f_covD (fun i hi => by have := hd11 i hi; omega) hmaxD2
      covLnz := f_covLnz hl11 hmaxL2
      covDnz := f_covDnz hd11 hmaxD2
      covZA := hR.covZA, covZB := hR.covZB, covZD := hR.covZD
      runsA := hR.runsA, runsB := hR.runsB, runsD := hR.runsD
      runsZA := hR.runsZA, runsZB := hR.runsZB, runsZD := hR.runsZD
      chunkA := hR.chunkA, chunkB := hR.chunkB, chunkD := hR.chunkD
      depA := by rw [vOf_hA]; exact f_dep (fun i hi => hLle i (by omega))
      depB := f_depB hLle
      depD := by rw [vOf_hD]; exact f_dep hDle
      depE := f_depE hdist hfwL h256 hjL hjLe hle256
      maxL := f_maxL hjL hjLe hjL0
      maxD := hR.maxD
      wubA := by rw [vOf_wA, vOf_hA]; exact f_wub (fun i hi => hFL i (by omega))
      wubB := f_wubB hFL hFlL
      wubD := by rw [vOf_wD, vOf_hD]; exact f_wub hFD
      fwA := by
        rw [vOf_hA, vOf_wA, vOf_da]
        exact f_fw (by omega) hfwL (fun i hi => hLle i (by omega)) hjL hjLe
          (fun i hi => hFlL i (by omega))
      fwB := f_fwB hfwL hLle hjL hjLe hFlL hdumL
      fwD := by
        rw [vOf_hD, vOf_wD, vOf_dd]
        intro l hl
        rcases hmD with h | h
        · exact f_fw (by omega) hfwD hDle hjD (by rw [hjDe]; exact h) hFlD l hl
        · -- empty distance tree: every count at a positive length is zero
          have hz : ∀ i < 30, dLen i = 0 := fun i hi => by have := le_mx dLen 30 i hi; omega
          by_cases hl0 : l = 0
          · subst hl0
            unfold cntIn wtIn dumIn
            rw [← rs_mul, ← rs_mul, ← rs_add]
            apply rs_le; intro i hi
            by_cases hz : dLen i = 0
            · have hG : symDtreeFreq pblk litBuf n i = 0 :=
                Classical.byContradiction fun hG => hFlD i hi hG hz
              simp [hz, hG]
            · simp [hz]
          · have : cntIn dLen 0 30 l = 0 :=
              rs_eq_zero (fun i hi => ite_eq_right (fun hh => by have := hz i hi; omega))
            rw [this, Nat.mul_zero]; exact Nat.zero_le _
      dummies := hR.dummies
      dummiesL := hR.dummiesL
      sumA := f_sumA hl11 hl_act
      sumB := f_sumB hl11 hl_act hdist
      sumD := f_sumD hd11 hd_act
      nsum := f_nsum hdist
      fibdepL := f_fibdepL hfibL hjL hjLe hjL0
      fibdepD := f_fibdepD hfibD hjD hjDe
      nlb := by rw [vOf_n, vOf_lb]; omega
      lb128 := by rw [vOf_lb]; exact hlb1
      lb252 := by rw [vOf_lb]; omega
      hopt := f_hopt hl11 hd11 hl_act hd_act hdist hopt
      hdr := f_hdr hbc hmaxL1 hl11 hd11 hmaxL2 hmaxD2 hblnear }

end Zlib.Proof.HdrSmall
