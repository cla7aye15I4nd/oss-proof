import Zlib.Proof.Trees.Flush.Block.Frame

/-!
# `_tr_flush_block`: pure arithmetic of the three arms (`Zlib.Proof.TreesFlushBlockArith`)

Pure (memory-free) facts used by stages (ii)-(v):

* `symPrefixBits_eq_symCumBits`: the `compress_block` bit model of `TreesCompress` coincides with
  the `send_all_trees`/fit model of `TreesSend`.
* `tfb_lenb_lt`: `opt_lenb < static_lenb` (byte rounding) implies `opt_len < static_len`.
* `tfb_stored_room` (stage iii): the `_tr_stored_block` room for `level > 0`.
* `tfb_static_caps` (stage iv): both `CompressBlockPre` capacity conjuncts for static trees after the
  3-bit block header.
* `tfb_hdr_large` (stage v): `hhdr` of `dyn_compress_prefix_safe'` for `litBuf ≥ 384`;
  `tfb_hhdr` combines it with `HdrSmallObl`.
* `tfb_dyn_caps` (stage v): both `CompressBlockPre` capacity conjuncts for the dynamic trees after
  the header and `send_all_trees`.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesScan
  Zlib.Proof.TreesSend Zlib.Proof.TreesCompress

theorem symPrefixBits_eq_symCumBits (L D : Nat → Nat) (pblk : Block) (litBuf : Nat) :
    ∀ k, symPrefixBits L D pblk litBuf k = symCumBits L D pblk litBuf k
  | 0 => rfl
  | k + 1 => by
    rw [symPrefixBits_succ, symPrefixBits_eq_symCumBits L D pblk litBuf k]
    have h1 : ∀ x : Nat, ¬ (x + 257 < 257) := fun x => by omega
    simp [symCumBits, symEmitBits, symStepBits, lengthCodeNat, distCodeOf, extraLbitsAt,
      extraDbitsAt, extraLbitsNat, extraDbitsNat, h1]

theorem tfb_lenb_lt {opt st : Nat} (h : (opt + 3 + 7) / 8 < (st + 3 + 7) / 8) : opt < st := by
  omega

/-- Stage (iii): the room for `_tr_stored_block` when `level > 0` (`pending = 0`). The final
`opt_lenb` is at most `static_lenb = (static_len + 10) >> 3`. -/
theorem tfb_stored_room {pblk : Block} {litBuf n bv storedLen optLenb : Nat}
    (hlb : 128 ≤ litBuf) (hn : n ≤ litBuf - 1) (hbv : bv ≤ 16)
    (hdist : ∀ k < n, symDistAt pblk litBuf k ≤ 32768)
    (hopt : optLenb ≤ (symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256 + 3 + 7) / 8)
    (hsl : storedLen + 4 ≤ optLenb) :
    0 + (bv + 10) / 8 + 4 + storedLen ≤ 4 * litBuf := by
  have hle := static_symCumBits_le_31 n hdist
  have h256 : staticLtreeLen 256 = 7 := by decide
  rw [h256] at hopt
  have h31 : 31 * n ≤ 31 * (litBuf - 1) := Nat.mul_le_mul_left _ hn
  omega

/-- Stage (iv): `CompressBlockPre` capacity conjuncts for the static trees, at the bit position
`8 * pend1 + bv1 = bv + 3` (after the `STATIC_TREES` header, `pending = 0` before it). -/
theorem tfb_static_caps {pblk : Block} {litBuf n bv pend1 bv1 : Nat}
    (hlb : 128 ≤ litBuf) (hn : n ≤ litBuf - 1) (hbv : bv ≤ 16)
    (hdist : ∀ k < n, symDistAt pblk litBuf k ≤ 32768)
    (hpos : 8 * pend1 + bv1 = bv + 3) :
    (∀ k < n, pend1 + (bv1 + symPrefixBits staticLtreeLen staticDtreeLen pblk litBuf k) / 8 ≤ litBuf + 3 * k) ∧
    8 * pend1 + bv1 + symPrefixBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256 ≤
      8 * (4 * litBuf) := by
  obtain ⟨hpre, htot⟩ := static_compress_bounds (pbsz := 4 * litBuf) hlb rfl hn hbv hdist
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hpre k (Nat.le_of_lt hk)
    rw [symPrefixBits_eq_symCumBits]
    omega
  · rw [symPrefixBits_eq_symCumBits]; omega

/-- Stage (v): `hhdr` for `litBuf ≥ 384` from the per-tree RLE bound `≤ 7` bits per code length. -/
theorem tfb_hdr_large {litBuf maxL maxD blcodes : Nat} {lLen dLen blLen : Nat → Nat}
    (hlb : 384 ≤ litBuf) (hmaxL : maxL ≤ 285) (hmaxD : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hl15 : ∀ i ≤ maxL, lLen i ≤ 15) (hd15 : ∀ i ≤ maxD, dLen i ≤ 15) (hbl7 : ∀ b < 19, blLen b ≤ 7) :
    (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) + 19 ≤
      6 * litBuf := by
  have hL := rleTotalBits_le_7 hl15 hbl7
  have hD := rleTotalBits_le_7 hd15 hbl7
  omega

/-- Stage (v): `hhdr` for every `litBuf`, from `tfb_hdr_large` and the open obligation `HdrSmallObl`. -/
theorem tfb_hhdr (hHdrSmall : HdrSmallObl) {pblk : Block}
    {litBuf n bv0 maxL maxD blcodes : Nat} {lLen dLen blLen : Nat → Nat}
    (hlb1 : 128 ≤ litBuf) (hlb2 : litBuf ≤ 32768)
    (hn : n ≤ litBuf - 1) (hbv0 : bv0 ≤ 16)
    (hmaxL1 : 256 ≤ maxL) (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hbl7 : ∀ b < 19, blLen b ≤ 7)
    (hkrL : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hkrD : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hnear : DynTreeNearOpt pblk litBuf n lLen dLen)
    (hopt_lt :
      (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256) :
    (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) + 19 ≤
      6 * litBuf := by
  by_cases hsm : litBuf < 384
  · exact hHdrSmall pblk litBuf n bv0 maxL maxD blcodes lLen dLen blLen hlb1 hlb2 hsm hn hbv0
      hmaxL1 hmaxL2 hmaxD2 hbc hdist hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hopt_lt
  · exact tfb_hdr_large (by omega) hmaxL2 hmaxD2 hbc (fun i hi => hl15 i (by omega))
      (fun i hi => hd15 i (by omega)) hbl7

/-- Stage (v): `CompressBlockPre` capacity conjuncts for the dynamic trees, at the bit position
`8 * pend2 + bv2 = bv + 3 + hdr` (after the `DYN_TREES` header and `send_all_trees`). -/
theorem tfb_dyn_caps (hHdrSmall : HdrSmallObl) {pblk : Block}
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
    (hopt_lt :
      (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256)
    (hpos : 8 * pend2 + bv2 =
      bv + 3 + (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen)) :
    (∀ k < n, pend2 + (bv2 + symPrefixBits lLen dLen pblk litBuf k) / 8 ≤ litBuf + 3 * k) ∧
    8 * pend2 + bv2 + symPrefixBits lLen dLen pblk litBuf n + lLen 256 ≤ 8 * (4 * litBuf) := by
  have hhdr := tfb_hhdr (bv0 := bv) hHdrSmall hlb1 hlb2 hn hbv hmaxL1 hmaxL2 hmaxD2 hbc hdist
    hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hopt_lt
  have hpre := dyn_compress_prefix_safe' (bv0 := bv) hlb1 hlb2 hn hbv hmaxL1 hmaxL2 hmaxD2 hbc hdist
    hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hhdr
  have htot := dyn_compress_total_fit (pbsz := 4 * litBuf) (bv0 := bv) hlb1 rfl hn hbv hdist hopt_lt
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hpre k hk
    rw [symPrefixBits_eq_symCumBits]
    omega
  · rw [symPrefixBits_eq_symCumBits]; omega

/-- Stage (v): `send_all_trees` capacity (`SendAllTreesPre` last conjunct) after the 3-bit header. -/
theorem tfb_sendall_cap {pblk : Block} {litBuf n bv pend1 bv1 optLen : Nat}
    (hlb : 128 ≤ litBuf) (hn : n ≤ litBuf - 1) (hbv : bv ≤ 16)
    (hdist : ∀ k < n, symDistAt pblk litBuf k ≤ 32768)
    (hpos : 8 * pend1 + bv1 = bv + 3) {hdr : Nat}
    (hopt_lt : hdr ≤ optLen)
    (hlt : optLen < symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256) :
    8 * pend1 + bv1 + hdr ≤ 8 * (4 * litBuf) := by
  have htot := dyn_compress_total_fit (pbsz := 4 * litBuf) (bv0 := bv) hlb rfl hn hbv hdist hlt
  omega

end Zlib.Proof.TreesFlushBlock
