import Zlib.Proof.Trees.HdrSmallPrefix
import Zlib.Proof.Trees.Flush.Block.Arith

/-!
# Dynamic-arm capacity for every `litBuf` without `HdrSmallObl` (`Zlib.Proof.TreesHdrSmallFinal`)

`tfb_dyn_caps_named` has the conclusion of `TreesFlushBlock.tfb_dyn_caps` (both
`CompressBlockPre` capacity conjuncts of the dynamic arm), with `HdrSmallObl` replaced by:

* the named `build_tree` / `build_bl_tree` facts `FibDepth` (both trees) and `BlTreeNearOpt 1 2`
  (`TreesHdrSmall`), used for `252 ≤ litBuf < 384` (`hdr_mid`);
* `HdrTinyObl`: the header bound for `128 ≤ litBuf < 252` in the **sharpened** form required by
  `dyn_compress_prefix_safe_small` (`bv0 + 4 + hdr + n + M < 8 * litBuf`, i.e. about
  `876 - M` bits at `litBuf = 128`, instead of the false-as-stated `hdr + 19 ≤ 768`), under the
  named facts `DummyOnly`, `FibDepth`, `FibWeight`, `BlTreeNearOpt 1 2` and the arm selection.

For `litBuf ≥ 384` the original route (`tfb_hdr_large`, `dyn_compress_prefix_safe'`) is used.
-/

namespace Zlib.Proof.TreesHdrSmallFinal

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesScan
  Zlib.Proof.TreesSend Zlib.Proof.TreesCompress Zlib.Proof.TreesFlushBlock
  Zlib.Proof.TreesHdrSmall Zlib.Proof.TreesHdrSmallPrefix

/-- **Named fact (not yet exported).** Huffman weight/depth relation of the `build_tree`
lengths: a used symbol `i` strictly shallower than a used symbol `j` has weight
`≥ fib (len j - len i + 1)` (forced dummies count with weight 1). -/
def FibWeight (freq len : Nat → Nat) (N : Nat) : Prop :=
  ∀ i < N, ∀ j < N, len i ≠ 0 → len j ≠ 0 → len i < len j →
    fib (len j - len i + 1) ≤ max (freq i) 1

/-- **Remaining open obligation** (`memLevel 1` range `128 ≤ litBuf < 252`), in the sharpened
form: header bits plus `n` plus the number of matches below `8 * litBuf - bv0 - 4`. -/
def HdrTinyObl : Prop :=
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
    bv0 + 4 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        n + rs (symDtreeFreq pblk litBuf n) 30 < 8 * litBuf

/-- **Dynamic-arm capacity for every `litBuf`** (shape of `tfb_dyn_caps`, no `HdrSmallObl`). -/
theorem tfb_dyn_caps_named (hTiny : HdrTinyObl) {pblk : Block}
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
    8 * pend2 + bv2 + symPrefixBits lLen dLen pblk litBuf n + lLen 256 ≤ 8 * (4 * litBuf) := by
  have hpre : ∀ k < n,
      bv + 3 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf k < 8 * (litBuf + 3 * k) := by
    by_cases hbig : 384 ≤ litBuf
    · exact dyn_compress_prefix_safe' (bv0 := bv) hlb1 hlb2 hn hbv hmaxL1 hmaxL2 hmaxD2 hbc hdist
        hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear
        (tfb_hdr_large hbig hmaxL2 hmaxD2 hbc (fun i hi => hl15 i (by omega))
          (fun i hi => hd15 i (by omega)) hbl7)
    · have hsmall : 384 > litBuf := by omega
      apply dyn_compress_prefix_safe_small (by omega) hdist hl_act hd_act hl15 hd15 hkrL hkrD hnear
      have hWD := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
      by_cases h252 : litBuf < 252
      · exact hTiny pblk litBuf n bv maxL maxD blcodes lLen dLen blLen hlb1 h252 hn hbv hmaxL1
          hmaxL2 hmaxD2 hbc hdist hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hdumL hdumD
          hfibL hfibD hfwL hfwD hblnear hopt_lt
      · have hm := hdr_mid (pblk := pblk) (n := n) (blcodes := blcodes) (lLen := lLen)
          (dLen := dLen) (blLen := blLen) (by omega) hn hmaxL2 hmaxD2 hbc hl15 hd15 hfibL hfibD
          hblnear
        omega
  have htot := dyn_compress_total_fit (pbsz := 4 * litBuf) (bv0 := bv) hlb1 rfl hn hbv hdist hopt_lt
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hpre k hk
    rw [symPrefixBits_eq_symCumBits]
    omega
  · rw [symPrefixBits_eq_symCumBits]; omega

end Zlib.Proof.TreesHdrSmallFinal
