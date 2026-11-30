import Zlib.Proof.Trees.HdrSmallRLE
import Zlib.Proof.Math.HdrSmallCertAll

/-!
# HAND-OFF (specification for the export agent; kept up to date)

TARGET (Lean-proved, round 5): `Zlib.Proof.HdrSmall.tfb_dyn_caps_closed2` (this file), conclusion of
`TreesFlushBlock.tfb_dyn_caps`; hypotheses = those of `tfb_dyn_caps` minus `HdrSmallObl`, plus:
`hdumL hdumD : DummyOnly`, `hshL hshD : DummyShape`, `hdne : DistNonempty dLen`,
`hfibL hfibD : FibDepth`, `hfwL hfwD : FibWeight`, and the two bit-length facts
* `hbl2 : (∀ i < 286, lLen i ≤ 11) → (∀ i < 30, dLen i ≤ 11) → BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD`
* `hbl1 : (∀ i < 286, lLen i ≤ 12) → (∀ i < 30, dLen i ≤ 12) → BlTreeNearOpt 1 1 lLen dLen blLen maxL maxD`.
(`tfb_dyn_caps_closed`, with an unconditional `BlTreeNearOpt 1 2`, and `tfb_dyn_caps_final` remain
available; `closed2` needs strictly less.)

Named facts (exact definitions; `F = symLtreeFreq pblk litBuf n`, `G = symDtreeFreq pblk litBuf n`):
* `TreesHdrSmall.DummyOnly freq len N := ∀ i < N, freq i = 0 → len i ≠ 0 → i ≤ 2` — `(F, lLen, 286)`,
  `(G, dLen, 30)`.
* `HdrSmall.DummyShape freq len N := (∃ i < N, freq i = 0 ∧ len i ≠ 0) → ∀ j < N, len j ≤ 1`
  (`TreesHdrSmallVOf.lean`) — both trees. Script-checked (26922 dummy-producing runs, 0 violations).
* `HdrSmall.DistNonempty dLen := ∃ i < 30, dLen i ≠ 0` (`TreesHdrSmallVOf.lean`). Script-checked.
* `TreesHdrSmall.FibDepth freq len N := ∀ i < N, len i ≠ 0 → fib (len i + 2) ≤ rs freq N + 2`
  — both trees (`Math.HuffmanOpt.huffLen_fib` gives it for Huffman depths, dummies weight 1).
* `TreesHdrSmallFinal.FibWeight freq len N := ∀ i < N, ∀ j < N, len i ≠ 0 → len j ≠ 0 →
    len i < len j → fib (len j - len i + 1) ≤ max (freq i) 1` — both trees.
* `TreesHdrSmall.BlTreeNearOpt gN gD lLen dLen blLen maxL maxD` (`TreesHdrSmall.lean`):
  `∀ alt, (∀ b < 19, 1 ≤ alt b ∧ alt b ≤ 16) → rs (fun b => 2 ^ (16 - alt b)) 19 ≤ 2 ^ 16 →
    gD * Σ_b blFreq b * blLen b ≤ gD * Σ_b blFreq b * alt b + gN * Σ_b blFreq b`,
  `blFreq b = rleTotalFreq lLen maxL b + rleTotalFreq dLen maxD b`.
  MODEL-LEVEL PROOF (Lean-proved, this agent): `Math.BlNearOpt.bl_nearOpt_half` (≤ 15 used RLE
  symbols ⇒ gap `1/2`) and `bl_nearOpt_one` (≤ 16 used symbols ⇒ gap `1`), same interface as
  `RepairCost.nearOpt_two_weight` (used symbols `ι`, `HuffLen`, monotone depths/lengths, counts
  `repairIter 7 K` of the clamped counts, Kraft excess `K`), plus `Σ blFreq ≤ 316`
  (`TreesHdrSmall.blFreq_sum_le`) and `2 ≤ m` (fewer than 2 used symbols: dummy case, as for the
  15-bit trees). Used-symbol bound: lengths `≤ 11` ⇒ RLE symbols `12 … 15` unused
  (`HdrSmall.rle_zero_above`) ⇒ `m ≤ 15`; lengths `≤ 12` ⇒ `m ≤ 16`.
Division of work: everything above except the C-level export is done by this agent; the
model-level `FibDepth` / `FibWeight` lemmas are the export agent's.
-/

/-!
# From the LP certificates to `HdrTinyObl` (`Zlib.Proof.TreesHdrSmallBridge`)

`vOf` assembles the relaxation quantities (`HdrSmall.LPV`) of one dynamic block: leaf counts and
weights per length and region, RLE symbol counts of both trees (zero symbols split at the
end-of-block code), zero-run counts, block size. `hdrTinyObl_of_bridge` derives `HdrTinyObl`
from `HdrSmall.lp_all` (the 137 Lean-checked certificates) and the bridge statement
`HdrTinyRLE` (the RLE zero-run / dummy facts `RLEFacts`; every other `LPCons` field is proved in
`lpcons_vOf`).
-/

/-
SKETCH (informal, not checked): proof idea for `BlTreeNearOpt 1 2` from the `build_tree` proof
with `maxLen = 7`, at most 19 symbols, total RLE weight `W ≤ 316`.
* No overflow (all Huffman depths `≤ 7`): `gen_bitlen` keeps the Huffman depths, so
  `huffLen_opt` gives gap `0` against every Kraft-valid comparison code.
* Overflow: a depth-`≥ 8` leaf exists, so by `huffLen_fib` the lightest weights are `≤ W / 34`;
  each repair step moves one clamped leaf up and one leaf from the deepest level `< 7` down by one,
  changing the cost by at most the weight of that leaf. Bound the moved weights by the weights of
  the leaves below depth 6 (at most 19 leaves, each `≤ W / fib (depth + 1)`), which for 19 symbols
  should give `≤ W / 2` (script: worst observed gap `0.335 · W`). The `RepairCost2` argument with
  the constant recomputed for `L = 7` gives only `≈ 3.8 · W` because it charges `2 m / c` with
  `m = 19, c = 10`; the sharper route is to charge each repair step to the specific leaf moved.
TOLERANCE (script-checked on the three tightest depth cases (8,5), (7,6), (7,8)): the certificates
need a gap of at most about `0.53` bit per RLE symbol (`1/2` leaves about 4.7 bits of slack there;
`0.6` fails).
-/

namespace Zlib.Proof.HdrSmall

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesScan Zlib.Proof.TreesSend Zlib.Proof.TreesHdrSmall
  Zlib.Proof.TreesHdrSmallFinal

/-- **Remaining open part of `HdrTinyObl`**: for every input admitted by `HdrTinyObl`, the RLE
zero-run / dummy facts `RLEFacts` hold for `vOf` in the depth case `(mx lLen 286, max 1 (mx dLen 30))`.
(All other `LPCons` fields are Lean-proved in `lpcons_vOf`.) -/
def HdrTinyRLE : Prop :=
  ∀ (pblk : Machine.Block) (litBuf n bv0 maxL maxD blcodes : Nat) (lLen dLen blLen : Nat → Nat),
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
    RLEFacts (mx lLen 286) (max 1 (mx dLen 30))
      (vOf pblk litBuf n maxL maxD
        (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) lLen dLen)

/-- **`HdrTinyObl` from `HdrTinyRLE`**, `lpcons_vOf` and the 137 LP certificates (`lp_all`). -/
theorem hdrTinyObl_of_rle (hB : HdrTinyRLE) : HdrTinyObl := by
  intro pblk litBuf n bv0 maxL maxD blcodes lLen dLen blLen hlb1 hlb2 hn hbv0 hmaxL1 hmaxL2
    hmaxD2 hbc hdist hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hdumL hdumD hfibL hfibD hfwL
    hfwD hblnear hopt
  have hR := hB pblk litBuf n bv0 maxL maxD blcodes lLen dLen blLen hlb1 hlb2 hn hbv0 hmaxL1
    hmaxL2 hmaxD2 hbc hdist hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hdumL hdumD hfibL hfibD
    hfwL hfwD hblnear hopt
  have hc := lpcons_vOf hlb1 hlb2 hn hmaxL1 hmaxL2 hmaxD2 hbc hdist hl_act hd_act hkrL hkrD hdumL
    hfibL hfibD hfwL hfwD hblnear hopt hR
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
  unfold LPGoal at hg
  rw [vOf_H, vOf_n, vOf_M, vOf_lb] at hg
  omega

end Zlib.Proof.HdrSmall

namespace Zlib.Proof.HdrSmall

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesScan Zlib.Proof.TreesSend Zlib.Proof.TreesHdrSmall
  Zlib.Proof.TreesHdrSmallFinal Zlib.Proof.TreesCompress

/-- **Dynamic-arm capacity for every `litBuf`**, with only the named tree facts and the open
`HdrTinyRLE` as hypotheses (`tfb_dyn_caps_named` with `HdrTinyObl` discharged). -/
theorem tfb_dyn_caps_final (hRLE : HdrTinyRLE) {pblk : Block}
    {litBuf n bv maxL maxD blcodes pend2 bv2 : Nat} {lLen dLen blLen : Nat → Nat}
    (hlb1 : 128 ≤ litBuf) (hlb2 : litBuf ≤ 32768)
    (hn : n ≤ litBuf - 1) (hbv : bv ≤ 16)
    (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hbl7 : ∀ b < 19, blLen b ≤ 7)
    (hkrL : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hkrD : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hnear : DynTreeNearOpt pblk litBuf n lLen dLen)
    (hdumL : DummyOnly (symLtreeFreq pblk litBuf n) lLen 286)
    (hdumD : DummyOnly (symDtreeFreq pblk litBuf n) dLen 30)
    (hfibL : FibDepth (symLtreeFreq pblk litBuf n) lLen 286)
    (hfibD : FibDepth (symDtreeFreq pblk litBuf n) dLen 30)
    (hfwL : FibWeight (symLtreeFreq pblk litBuf n) lLen 286)
    (hfwD : FibWeight (symDtreeFreq pblk litBuf n) dLen 30)
    (hblnear : BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD)
    (hopt_lt :
      (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256)
    (hpos : 8 * pend2 + bv2 =
      bv + 3 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen)) :
    (∀ k < n, pend2 + (bv2 + symPrefixBits lLen dLen pblk litBuf k) / 8 ≤ litBuf + 3 * k) ∧
    8 * pend2 + bv2 + symPrefixBits lLen dLen pblk litBuf n + lLen 256 ≤ 8 * (4 * litBuf) :=
  tfb_dyn_caps_named (hdrTinyObl_of_rle hRLE) hlb1 hlb2 hn hbv hmaxL1 hmaxL2 hmaxD2 hbc hdist
    hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hdumL hdumD hfibL hfibD hfwL hfwD hblnear hopt_lt hpos

end Zlib.Proof.HdrSmall

namespace Zlib.Proof.HdrSmall

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesScan Zlib.Proof.TreesSend Zlib.Proof.TreesHdrSmall
  Zlib.Proof.TreesHdrSmallFinal Zlib.Proof.TreesCompress

/-- **The small-buffer header bound, closed** (one block, `128 ≤ litBuf < 252`): from the named
tree facts only (`DummyShape`, `DistNonempty` added to the `HdrTinyObl` hypotheses). -/
theorem hdrTiny_closed {pblk : Machine.Block} {litBuf n bv0 maxL maxD blcodes : Nat} {lLen dLen blLen : Nat → Nat}
    (hlb1 : 128 ≤ litBuf) (hlb2 : litBuf < 252) (hn : n ≤ litBuf - 1) (hbv0 : bv0 ≤ 16)
    (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hkrL : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hkrD : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hdumL : DummyOnly (symLtreeFreq pblk litBuf n) lLen 286)
    (hdumD : DummyOnly (symDtreeFreq pblk litBuf n) dLen 30)
    (hshL : DummyShape (symLtreeFreq pblk litBuf n) lLen 286)
    (hshD : DummyShape (symDtreeFreq pblk litBuf n) dLen 30)
    (hdne : DistNonempty dLen)
    (hfibL : FibDepth (symLtreeFreq pblk litBuf n) lLen 286)
    (hfibD : FibDepth (symDtreeFreq pblk litBuf n) dLen 30)
    (hfwL : FibWeight (symLtreeFreq pblk litBuf n) lLen 286)
    (hfwD : FibWeight (symDtreeFreq pblk litBuf n) dLen 30)
    (hblnear : BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD)
    (hopt : (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256) :
    bv0 + 4 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        n + rs (symDtreeFreq pblk litBuf n) 30 < 8 * litBuf := by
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
  obtain ⟨k, hk, hk0⟩ := hdne
  have hmxD : 1 ≤ mx dLen 30 := by have := le_mx dLen 30 k hk; omega
  have hDDe : dLen iD = max 1 (mx dLen 30) := by rw [hiDe]; omega
  have hR := rlefacts_vOf (pblk := pblk) (litBuf := litBuf) (n := n) (maxL := maxL) (maxD := maxD)
    (hdr := 14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen)
    (DL := mx lLen 286) (DD := max 1 (mx dLen 30)) hmaxL1 hmaxL2 hmaxD2 hL11 hD11 (by omega)
    hdumL hdumD hshL hshD (le_mx lLen 286) ⟨iL, hiL, hiLe⟩ (Nat.le_max_left _ _)
    (fun i hi => Nat.le_trans (le_mx dLen 30 i hi) (Nat.le_max_right _ _)) ⟨iD, hiD, hDDe⟩
    (f_maxD hiD hDDe)
  have hc := lpcons_vOf hlb1 hlb2 hn hmaxL1 hmaxL2 hmaxD2 hbc hdist hl_act hd_act hkrL hkrD hdumL
    hfibL hfibD hfwL hfwD hblnear hopt hR
  have hg := lp_all _ _ hDL1 hDL2 _ (Nat.le_max_left _ _) hDD2 hc
  unfold LPGoal at hg
  rw [vOf_H, vOf_n, vOf_M, vOf_lb] at hg
  omega

/-- **Dynamic-arm capacity for every `litBuf`, closed**: only the named tree facts as hypotheses
(no `HdrSmallObl`, no `HdrTinyRLE`). -/
theorem tfb_dyn_caps_closed {pblk : Block}
    {litBuf n bv maxL maxD blcodes pend2 bv2 : Nat} {lLen dLen blLen : Nat → Nat}
    (hlb1 : 128 ≤ litBuf) (hlb2 : litBuf ≤ 32768)
    (hn : n ≤ litBuf - 1) (hbv : bv ≤ 16)
    (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hbl7 : ∀ b < 19, blLen b ≤ 7)
    (hkrL : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hkrD : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hnear : DynTreeNearOpt pblk litBuf n lLen dLen)
    (hdumL : DummyOnly (symLtreeFreq pblk litBuf n) lLen 286)
    (hdumD : DummyOnly (symDtreeFreq pblk litBuf n) dLen 30)
    (hshL : DummyShape (symLtreeFreq pblk litBuf n) lLen 286)
    (hshD : DummyShape (symDtreeFreq pblk litBuf n) dLen 30)
    (hdne : DistNonempty dLen)
    (hfibL : FibDepth (symLtreeFreq pblk litBuf n) lLen 286)
    (hfibD : FibDepth (symDtreeFreq pblk litBuf n) dLen 30)
    (hfwL : FibWeight (symLtreeFreq pblk litBuf n) lLen 286)
    (hfwD : FibWeight (symDtreeFreq pblk litBuf n) dLen 30)
    (hblnear : BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD)
    (hopt_lt :
      (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256)
    (hpos : 8 * pend2 + bv2 =
      bv + 3 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen)) :
    (∀ k < n, pend2 + (bv2 + symPrefixBits lLen dLen pblk litBuf k) / 8 ≤ litBuf + 3 * k) ∧
    8 * pend2 + bv2 + symPrefixBits lLen dLen pblk litBuf n + lLen 256 ≤ 8 * (4 * litBuf) := by
  have hpre : ∀ k < n,
      bv + 3 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf k < 8 * (litBuf + 3 * k) := by
    by_cases hbig : 384 ≤ litBuf
    · exact dyn_compress_prefix_safe' (bv0 := bv) hlb1 hlb2 hn hbv hmaxL1 hmaxL2 hmaxD2 hbc hdist
        hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear
        (TreesFlushBlock.tfb_hdr_large hbig hmaxL2 hmaxD2 hbc (fun i hi => hl15 i (by omega))
          (fun i hi => hd15 i (by omega)) hbl7)
    · apply TreesHdrSmallPrefix.dyn_compress_prefix_safe_small (by omega) hdist hl_act hd_act hl15
        hd15 hkrL hkrD hnear
      have hWD := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
      by_cases h252 : litBuf < 252
      · exact hdrTiny_closed hlb1 h252 hn hbv hmaxL1 hmaxL2 hmaxD2 hbc hdist hl_act hd_act hkrL
          hkrD hdumL hdumD hshL hshD hdne hfibL hfibD hfwL hfwD hblnear hopt_lt
      · have hm := hdr_mid (pblk := pblk) (n := n) (blcodes := blcodes) (lLen := lLen)
          (dLen := dLen) (blLen := blLen) (by omega) hn hmaxL2 hmaxD2 hbc hl15 hd15 hfibL hfibD
          hblnear
        omega
  have htot := dyn_compress_total_fit (pbsz := 4 * litBuf) (bv0 := bv) hlb1 rfl hn hbv hdist hopt_lt
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hpre k hk
    rw [TreesFlushBlock.symPrefixBits_eq_symCumBits]
    omega
  · rw [TreesFlushBlock.symPrefixBits_eq_symCumBits]; omega

/-- **Dynamic-arm capacity for every `litBuf`, closed, with the bit-length facts in the form proved
at the model level** (`Math.BlNearOpt4`): `BlTreeNearOpt 1 2` when all literal/length and distance
lengths are `≤ 11` (`≤ 15` RLE symbols used), `BlTreeNearOpt 1 1` when they are `≤ 12`. -/
theorem tfb_dyn_caps_closed2 {pblk : Block}
    {litBuf n bv maxL maxD blcodes pend2 bv2 : Nat} {lLen dLen blLen : Nat → Nat}
    (hlb1 : 128 ≤ litBuf) (hlb2 : litBuf ≤ 32768)
    (hn : n ≤ litBuf - 1) (hbv : bv ≤ 16)
    (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hbl7 : ∀ b < 19, blLen b ≤ 7)
    (hkrL : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hkrD : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hnear : DynTreeNearOpt pblk litBuf n lLen dLen)
    (hdumL : DummyOnly (symLtreeFreq pblk litBuf n) lLen 286)
    (hdumD : DummyOnly (symDtreeFreq pblk litBuf n) dLen 30)
    (hshL : DummyShape (symLtreeFreq pblk litBuf n) lLen 286)
    (hshD : DummyShape (symDtreeFreq pblk litBuf n) dLen 30)
    (hdne : DistNonempty dLen)
    (hfibL : FibDepth (symLtreeFreq pblk litBuf n) lLen 286)
    (hfibD : FibDepth (symDtreeFreq pblk litBuf n) dLen 30)
    (hfwL : FibWeight (symLtreeFreq pblk litBuf n) lLen 286)
    (hfwD : FibWeight (symDtreeFreq pblk litBuf n) dLen 30)
    (hbl2 : (∀ i < 286, lLen i ≤ 11) → (∀ i < 30, dLen i ≤ 11) →
      BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD)
    (hbl1 : (∀ i < 286, lLen i ≤ 12) → (∀ i < 30, dLen i ≤ 12) →
      BlTreeNearOpt 1 1 lLen dLen blLen maxL maxD)
    (hopt_lt :
      (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256)
    (hpos : 8 * pend2 + bv2 =
      bv + 3 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen)) :
    (∀ k < n, pend2 + (bv2 + symPrefixBits lLen dLen pblk litBuf k) / 8 ≤ litBuf + 3 * k) ∧
    8 * pend2 + bv2 + symPrefixBits lLen dLen pblk litBuf n + lLen 256 ≤ 8 * (4 * litBuf) := by
  have hpre : ∀ k < n,
      bv + 3 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf k < 8 * (litBuf + 3 * k) := by
    by_cases hbig : 384 ≤ litBuf
    · exact dyn_compress_prefix_safe' (bv0 := bv) hlb1 hlb2 hn hbv hmaxL1 hmaxL2 hmaxD2 hbc hdist
        hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear
        (TreesFlushBlock.tfb_hdr_large hbig hmaxL2 hmaxD2 hbc (fun i hi => hl15 i (by omega))
          (fun i hi => hd15 i (by omega)) hbl7)
    · apply TreesHdrSmallPrefix.dyn_compress_prefix_safe_small (by omega) hdist hl_act hd_act hl15
        hd15 hkrL hkrD hnear
      have hWD := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
      have hWL := TreesNearOpt.symLtreeFreq_weight_le pblk litBuf n
      by_cases h375 : 375 ≤ litBuf
      · have hL12 : ∀ i < 286, lLen i ≤ 12 := fun i hi => by
          by_cases h0 : lLen i = 0
          · omega
          · have h1 := hfibL i hi h0
            apply Classical.byContradiction; intro hgt
            have := fib_mono (show 15 ≤ lLen i + 2 by omega)
            rw [show fib 15 = 610 by decide] at this; omega
        have hD12 : ∀ i < 30, dLen i ≤ 12 := fun i hi => by
          by_cases h0 : dLen i = 0
          · omega
          · have h1 := hfibD i hi h0
            apply Classical.byContradiction; intro hgt
            have := fib_mono (show 15 ≤ dLen i + 2 by omega)
            rw [show fib 15 = 610 by decide] at this; omega
        have hl : ∀ i ≤ maxL, lLen i ≤ 15 := fun i hi => hl15 i (by omega)
        have hd : ∀ i ≤ maxD, dLen i ≤ 15 := fun i hi => hd15 i (by omega)
        have h := hdr_le_perpos (gN := 1) (gD := 1) (alt := fun _ => 5) (c := 5) (K := 15) hl hd hl hd
          (hbl1 hL12 hD12) (fun _ _ => ⟨by decide, by decide⟩) alt5_kraft (fun _ _ => Nat.le_refl _)
          (by decide) (by decide) (by decide)
        omega
      have hblnear : BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD :=
        hbl2 (len_le_11_of_fibDepth hfibL (by omega)) (len_le_11_of_fibDepth hfibD (by omega))
      by_cases h252 : litBuf < 252
      · exact hdrTiny_closed hlb1 h252 hn hbv hmaxL1 hmaxL2 hmaxD2 hbc hdist hl_act hd_act hkrL
          hkrD hdumL hdumD hshL hshD hdne hfibL hfibD hfwL hfwD hblnear hopt_lt
      · have hm := hdr_mid (pblk := pblk) (n := n) (blcodes := blcodes) (lLen := lLen)
          (dLen := dLen) (blLen := blLen) (by omega) hn hmaxL2 hmaxD2 hbc hl15 hd15 hfibL hfibD
          hblnear
        omega
  have htot := dyn_compress_total_fit (pbsz := 4 * litBuf) (bv0 := bv) hlb1 rfl hn hbv hdist hopt_lt
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hpre k hk
    rw [TreesFlushBlock.symPrefixBits_eq_symCumBits]
    omega
  · rw [TreesFlushBlock.symPrefixBits_eq_symCumBits]; omega

end Zlib.Proof.HdrSmall
