import Zlib.Proof.Trees.Flush.Block.Frame
import Zlib.Proof.Math.HdrSmall

/-!
# Small-buffer dynamic header bound: named tree facts and reductions (`Zlib.Proof.TreesHdrSmall`)

`TreesFlushBlock.HdrSmallObl` quantifies over an arbitrary bit-length code `blLen` (only
`blLen b ≤ 7`). In that form it is false (checked by script, not in Lean): the counterexample in
the docstring of `TreesSend.dyn_compress_prefix_safe` (`litBuf = 128`, `blLen ≡ 7`, 43 distinct
literals and 84 matches with length code 284 and distance code 29, Huffman `lLen`/`dLen`)
satisfies all of its hypotheses, including `DynTreeNearOpt` and the arm selection `hopt_lt`
(`2984 < 2993`), but has header `1016`, and `1016 + 19 ≤ 768` fails. A proof therefore needs
facts that `build_tree` / `build_bl_tree` establish but do not export yet (named here):

* `BlTreeNearOpt gN gD`: the bit-length lengths are near-optimal for the RLE symbol frequencies
  `blFreq` (the `build_bl_tree` input), gap `gN / gD` bits per RLE symbol, against every
  comparison code in the shape of the `BuildTreePost` near-optimality conjuncts.
* `DummyOnly`: only the forced dummy leaves of `build_tree` (indices `≤ 2`) get a nonzero length
  without frequency.
* `FibDepth`: the Fibonacci depth bound `fib (ℓ + 2) ≤ Σ freq + 2` of the Huffman lengths.

Contents: the corrected obligation `HdrSmallObl'` (`HdrSmallOblUpTo 384`); header reductions
`hdr_le_alt`, `hdr_le_sh`, `hdr_le_perpos`; the branch `252 ≤ litBuf` (`hdr_mid`, no arm
selection needed) and the reduction `hdrSmallObl'_of_lt252` of `HdrSmallObl'` to its
`litBuf < 252` part; RLE coverage lemmas (`rleTotalFreq_weighted_le`, `rle_cov_nonzero`,
`rle_cov_zero`); the arm selection in frequency form (`hopt_freq`).
-/

namespace Zlib.Proof.TreesHdrSmall

open Zlib.Proof.Math.Trees Zlib.Proof.Math.HdrSmall Zlib.Proof.TreesScan
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesSend Zlib.Proof.TreesCompress Zlib.Proof

/-- RLE symbol frequencies of both trees: the frequencies `build_bl_tree` builds the bit-length
tree from (`BuildBlTreePost`). -/
def blFreq (lLen dLen : Nat → Nat) (maxL maxD : Nat) (b : Nat) : Nat :=
  rleTotalFreq lLen maxL b + rleTotalFreq dLen maxD b

/-- **Named fact (not yet exported).** Near-optimality of the bit-length lengths `blLen` for
`blFreq`, with gap `gN / gD` per RLE symbol, against every comparison code in the shape of the
`BuildTreePost` conjuncts (lengths `1 … 16` on all 19 symbols, Kraft at scale `2 ^ 16`). -/
def BlTreeNearOpt (gN gD : Nat) (lLen dLen blLen : Nat → Nat) (maxL maxD : Nat) : Prop :=
  ∀ alt : Nat → Nat, (∀ b < 19, 1 ≤ alt b ∧ alt b ≤ 16) →
    rs (fun b => 2 ^ (16 - alt b)) 19 ≤ 2 ^ 16 →
    gD * rs (fun b => blFreq lLen dLen maxL maxD b * blLen b) 19 ≤
      gD * rs (fun b => blFreq lLen dLen maxL maxD b * alt b) 19 +
        gN * rs (blFreq lLen dLen maxL maxD) 19

/-- **Named fact (not yet exported).** A symbol without frequency has length `0` unless it is one
of `build_tree`'s forced dummies (`node = max_code < 2 ? ++max_code : 0`, so index `≤ 2`). -/
def DummyOnly (freq len : Nat → Nat) (N : Nat) : Prop :=
  ∀ i < N, freq i = 0 → len i ≠ 0 → i ≤ 2

/-! ## Header reduction -/

/-- RLE bits of both trees as one frequency-weighted sum over the 19 RLE symbols. -/
theorem rleBits_both_eq {lLen dLen blLen : Nat → Nat} {maxL maxD : Nat}
    (hl : ∀ i ≤ maxL, lLen i ≤ 15) (hd : ∀ i ≤ maxD, dLen i ≤ 15) :
    rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen =
      rs (fun b => blFreq lLen dLen maxL maxD b * (blLen b + extraBlbitsNat b)) 19 := by
  rw [rleTotalBits_eq_opt hl, rleTotalBits_eq_opt hd, ← rs_add]
  exact rs_congr (fun b _ => by unfold blFreq; rw [Nat.add_mul])

theorem blFreq_sum_le {lLen dLen : Nat → Nat} {maxL maxD : Nat}
    (hl : ∀ i ≤ maxL, lLen i ≤ 15) (hd : ∀ i ≤ maxD, dLen i ≤ 15) :
    rs (blFreq lLen dLen maxL maxD) 19 ≤ maxL + 1 + (maxD + 1) := by
  have h1 := rleTotalFreq_sum_le hl
  have h2 := rleTotalFreq_sum_le hd
  have : rs (blFreq lLen dLen maxL maxD) 19 =
      rs (rleTotalFreq lLen maxL) 19 + rs (rleTotalFreq dLen maxD) 19 := by
    rw [← rs_add]; rfl
  omega

/-- **Header against any comparison code.** -/
theorem hdr_le_alt {gN gD : Nat} {lLen dLen blLen : Nat → Nat} {maxL maxD : Nat}
    (hl : ∀ i ≤ maxL, lLen i ≤ 15) (hd : ∀ i ≤ maxD, dLen i ≤ 15)
    (hbl : BlTreeNearOpt gN gD lLen dLen blLen maxL maxD)
    (alt : Nat → Nat) (halt : ∀ b < 19, 1 ≤ alt b ∧ alt b ≤ 16)
    (hkr : rs (fun b => 2 ^ (16 - alt b)) 19 ≤ 2 ^ 16) :
    gD * (rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) ≤
      gD * rs (fun b => blFreq lLen dLen maxL maxD b * (alt b + extraBlbitsNat b)) 19 +
        gN * rs (blFreq lLen dLen maxL maxD) 19 := by
  rw [rleBits_both_eq hl hd]
  have hsplit : ∀ c : Nat → Nat, rs (fun b => blFreq lLen dLen maxL maxD b * (c b + extraBlbitsNat b)) 19 =
      rs (fun b => blFreq lLen dLen maxL maxD b * c b) 19 +
        rs (fun b => blFreq lLen dLen maxL maxD b * extraBlbitsNat b) 19 := fun c => by
    rw [← rs_add]; exact rs_congr (fun b _ => Nat.mul_add _ _ _)
  rw [hsplit blLen, hsplit alt, Nat.mul_add, Nat.mul_add]
  have := hbl alt halt hkr
  omega

/-- **Header against the adaptive comparison code** `shLen W (blFreq b)`, `W = Σ blFreq`. -/
theorem hdr_le_sh {gN gD : Nat} {lLen dLen blLen : Nat → Nat} {maxL maxD : Nat}
    (hmaxL : maxL ≤ 285) (hmaxD : maxD ≤ 29)
    (hl : ∀ i ≤ maxL, lLen i ≤ 15) (hd : ∀ i ≤ maxD, dLen i ≤ 15)
    (hbl : BlTreeNearOpt gN gD lLen dLen blLen maxL maxD) :
    gD * (rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) ≤
      gD * rs (fun b => blFreq lLen dLen maxL maxD b *
          (shLen (rs (blFreq lLen dLen maxL maxD) 19) (blFreq lLen dLen maxL maxD b) +
            extraBlbitsNat b)) 19 +
        gN * rs (blFreq lLen dLen maxL maxD) 19 := by
  have hW := blFreq_sum_le hl hd
  have hW' : rs (blFreq lLen dLen maxL maxD) 19 ≤ 316 := by omega
  apply hdr_le_alt hl hd hbl
  · intro b hb
    exact ⟨shLen_pos, shLen_le_16 (Nat.le_trans (le_rs hb) (Nat.le_refl _)) (by omega)⟩
  · exact shLen_kraft (Nat.le_refl _) (by omega)

/-! ## Per-position RLE bound for a fixed comparison code -/

/-- One RLE flush costs at most `c` bits per covered position under a comparison code `alt`
with `alt b ≤ c` on the lengths `b ≤ K` that occur, `alt 16 + 2 + c ≤ 3 c`, `alt 17 + 3 ≤ 3 c`,
`alt 18 + 7 ≤ 11 c`. -/
theorem rleFlushBits_le_c {cur : Nat} {prev : Int} {c1 minCnt : Nat} {alt : Nat → Nat} {c K : Nat}
    (hcur : cur ≤ K) (hmin3 : 3 ≤ minCnt)
    (hc11 : cur = 0 → ¬ c1 ≤ 10 → 11 ≤ c1)
    (hK : ∀ b ≤ K, alt b ≤ c) (h16 : alt 16 + 2 + c ≤ 3 * c) (h17 : alt 17 + 3 ≤ 3 * c)
    (h18 : alt 18 + 7 ≤ 11 * c) :
    rleFlushBits cur prev c1 minCnt alt ≤ c * c1 := by
  have hb_cur := hK cur hcur
  unfold rleFlushBits
  by_cases hc : c1 < minCnt
  · rw [ite_eq_left hc]
    exact Nat.mul_comm c1 (alt cur) ▸ Nat.mul_le_mul_right c1 hb_cur
  · rw [ite_eq_right hc]
    have h3 : c * 3 ≤ c * c1 := Nat.mul_le_mul_left c (by omega)
    by_cases hcz : cur ≠ 0
    · rw [ite_eq_left hcz]
      by_cases hp : (cur : Int) ≠ prev
      · rw [ite_eq_left hp]; omega
      · rw [ite_eq_right hp]; omega
    · have hc0 : cur = 0 := Classical.not_not.mp hcz
      rw [ite_eq_right hcz]
      by_cases h10 : c1 ≤ 10
      · rw [ite_eq_left h10]; omega
      · have h11 : c * 11 ≤ c * c1 := Nat.mul_le_mul_left c (hc11 hc0 h10)
        rw [ite_eq_right h10]; omega

theorem rleBitsRun_le_c {lenFn : Nat → Nat} {maxCode : Nat} {alt : Nat → Nat} {c K : Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) (hlenK : ∀ i ≤ maxCode, lenFn i ≤ K)
    (hK : ∀ b ≤ K, alt b ≤ c) (h16 : alt 16 + 2 + c ≤ 3 * c) (h17 : alt 17 + 3 ≤ 3 * c)
    (h18 : alt 18 + 7 ≤ 11 * c) :
    ∀ n ≤ maxCode + 1,
      rleBitsRun lenFn maxCode alt n + c * (rleRun lenFn maxCode n).1.count ≤ c * n
  | 0, _ => by simp [rleBitsRun, rleRun, rleInit]
  | n + 1, hn => by
    have ih := rleBitsRun_le_c hlen hlenK hK h16 h17 h18 n (by omega)
    have hok := rleRun_ok hlen n (by omega)
    have hcur : (rleRun lenFn maxCode n).1.nextlen ≤ K := by
      rw [hok.2.2.1]; unfold rleExtLen; simp only [show n ≤ maxCode by omega, ↓reduceIte]
      exact hlenK n (by omega)
    simp only [rleBitsRun, rleRun, rleStep]
    by_cases hcont : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
        (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)
    · simp only [ite_eq_left hcont, Nat.mul_succ]; omega
    · simp only [ite_eq_right hcont, rleNextAfterFlush, Nat.mul_zero, Nat.add_zero]
      have hfb := rleFlushBits_le_c (alt := alt) (c := c)
        (cur := (rleRun lenFn maxCode n).1.nextlen)
        (prev := (rleRun lenFn maxCode n).1.prevlen)
        (c1 := (rleRun lenFn maxCode n).1.count + 1)
        (minCnt := (rleRun lenFn maxCode n).1.minCnt)
        hcur hok.2.2.2.2.2.2.1
        (fun _ h10 => by omega) hK h16 h17 h18
      rw [Nat.mul_succ] at hfb
      rw [Nat.mul_succ]; omega

theorem rleTotalBits_le_c {lenFn : Nat → Nat} {maxCode : Nat} {alt : Nat → Nat} {c K : Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) (hlenK : ∀ i ≤ maxCode, lenFn i ≤ K)
    (hK : ∀ b ≤ K, alt b ≤ c) (h16 : alt 16 + 2 + c ≤ 3 * c) (h17 : alt 17 + 3 ≤ 3 * c)
    (h18 : alt 18 + 7 ≤ 11 * c) :
    rleTotalBits lenFn maxCode alt ≤ c * (maxCode + 1) := by
  have h := rleBitsRun_le_c hlen hlenK hK h16 h17 h18 (maxCode + 1) (Nat.le_refl _)
  unfold rleTotalBits; omega

/-! ## The branch `252 ≤ litBuf` -/

/-- **Named fact (not yet exported).** Fibonacci depth bound of the `build_tree` lengths:
a used length `ℓ` has `fib (ℓ + 2) ≤ Σ freq + 2` (`huffLen_fib` on the Huffman depths, which
`gen_bitlen` keeps when `Σ freq < 2584`; the `+ 2` covers the forced dummies of weight 1). -/
def FibDepth (freq len : Nat → Nat) (N : Nat) : Prop :=
  ∀ i < N, len i ≠ 0 → fib (len i + 2) ≤ rs freq N + 2

theorem fib_14 : fib 14 = 377 := by decide

theorem len_le_11_of_fibDepth {freq len : Nat → Nat} {N : Nat} (h : FibDepth freq len N)
    (hW : rs freq N + 2 < 377) : ∀ i < N, len i ≤ 11 := by
  intro i hi
  by_cases h0 : len i = 0
  · omega
  · have h1 := h i hi h0
    apply Classical.byContradiction; intro hgt
    have := fib_mono (show 14 ≤ len i + 2 by omega)
    rw [fib_14] at this; omega

/-- The comparison code of the `252 ≤ litBuf < 305` branch: 4 bits on `0 … 11, 16, 17, 18`. -/
def alt4 (b : Nat) : Nat := if b ≤ 11 ∨ 16 ≤ b then 4 else 16

theorem alt4_kraft : rs (fun b => 2 ^ (16 - alt4 b)) 19 ≤ 2 ^ 16 := by decide

theorem alt5_kraft : rs (fun _ => 2 ^ (16 - 5)) 19 ≤ 2 ^ 16 := by decide

/-- Header of both trees in bits against the code `alt` that costs `≤ c` per RLE position. -/
theorem hdr_le_perpos {gN gD : Nat} {lLen dLen blLen : Nat → Nat} {maxL maxD : Nat}
    {alt : Nat → Nat} {c K : Nat}
    (hl : ∀ i ≤ maxL, lLen i ≤ 15) (hd : ∀ i ≤ maxD, dLen i ≤ 15)
    (hlK : ∀ i ≤ maxL, lLen i ≤ K) (hdK : ∀ i ≤ maxD, dLen i ≤ K)
    (hbl : BlTreeNearOpt gN gD lLen dLen blLen maxL maxD)
    (halt : ∀ b < 19, 1 ≤ alt b ∧ alt b ≤ 16)
    (hkr : rs (fun b => 2 ^ (16 - alt b)) 19 ≤ 2 ^ 16)
    (hK : ∀ b ≤ K, alt b ≤ c) (h16 : alt 16 + 2 + c ≤ 3 * c) (h17 : alt 17 + 3 ≤ 3 * c)
    (h18 : alt 18 + 7 ≤ 11 * c) :
    gD * (rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) ≤
      gD * (c * (maxL + 1) + c * (maxD + 1)) + gN * (maxL + 1 + (maxD + 1)) := by
  have h1 := hdr_le_alt hl hd hbl alt halt hkr
  rw [← rleBits_both_eq hl hd] at h1
  have hL := rleTotalBits_le_c hl hlK hK h16 h17 h18
  have hD := rleTotalBits_le_c hd hdK hK h16 h17 h18
  have hW := blFreq_sum_le hl hd
  have e1 := Nat.mul_le_mul_left gD (Nat.add_le_add hL hD)
  have e2 := Nat.mul_le_mul_left gN hW
  omega

/-- **`hhdr` for `252 ≤ litBuf`** (in particular `memLevel 2`, `litBuf = 256`) from the two named
facts `FibDepth` and `BlTreeNearOpt 1 2` (gap half a bit per RLE symbol); the arm selection is not
needed. Case `litBuf ≥ 305`: 5 bits on all 19 RLE symbols; case `252 ≤ litBuf < 305`: all lengths
are `≤ 11`, so 4 bits on `0 … 11, 16, 17, 18`. Either way every RLE position costs `≤ c` bits. -/
theorem hdr_mid {pblk : Machine.Block} {litBuf n maxL maxD blcodes : Nat} {lLen dLen blLen : Nat → Nat}
    (hlb1 : 252 ≤ litBuf) (hn : n ≤ litBuf - 1)
    (hmaxL2 : maxL ≤ 285) (hmaxD2 : maxD ≤ 29) (hbc : blcodes ≤ 19)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hfibL : FibDepth (symLtreeFreq pblk litBuf n) lLen 286)
    (hfibD : FibDepth (symDtreeFreq pblk litBuf n) dLen 30)
    (hbl : BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD) :
    (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) + 19 ≤
      6 * litBuf := by
  have hl : ∀ i ≤ maxL, lLen i ≤ 15 := fun i hi => hl15 i (by omega)
  have hd : ∀ i ≤ maxD, dLen i ≤ 15 := fun i hi => hd15 i (by omega)
  by_cases hbig : 305 ≤ litBuf
  · have h := hdr_le_perpos (gN := 1) (gD := 2) (alt := fun _ => 5) (c := 5) (K := 15) hl hd hl hd hbl
      (fun _ _ => ⟨by decide, by decide⟩) alt5_kraft (fun _ _ => Nat.le_refl _)
      (by decide) (by decide) (by decide)
    omega
  · have hWL := TreesNearOpt.symLtreeFreq_weight_le pblk litBuf n
    have hWD := TreesNearOpt.symDtreeFreq_weight_le pblk litBuf n
    have hL11 := len_le_11_of_fibDepth hfibL (by omega)
    have hD11 := len_le_11_of_fibDepth hfibD (by omega)
    have h := hdr_le_perpos (gN := 1) (gD := 2) (alt := alt4) (c := 4) (K := 11) hl hd
      (fun i hi => hL11 i (by omega)) (fun i hi => hD11 i (by omega)) hbl
      (fun b _ => by unfold alt4; split <;> omega) alt4_kraft
      (fun b hb => by unfold alt4; simp [hb])
      (by decide) (by decide) (by decide)
    omega

/-! ## Corrected obligation and reduction to `litBuf < 252` -/

theorem blTreeNearOpt_half {gN gD : Nat} {lLen dLen blLen : Nat → Nat} {maxL maxD : Nat}
    (hgD : 0 < gD) (hg : 2 * gN ≤ gD) (h : BlTreeNearOpt gN gD lLen dLen blLen maxL maxD) :
    BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD := by
  intro alt halt hkr
  have h1 := h alt halt hkr
  generalize rs (fun b => blFreq lLen dLen maxL maxD b * blLen b) 19 = X at h1 ⊢
  generalize rs (fun b => blFreq lLen dLen maxL maxD b * alt b) 19 = Y at h1 ⊢
  generalize rs (blFreq lLen dLen maxL maxD) 19 = W at h1 ⊢
  have h2 : 2 * (gD * X) ≤ 2 * (gD * Y) + 2 * (gN * W) := by omega
  have h3 : 2 * (gN * W) ≤ gD * W := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W hg
  have e1 : gD * (2 * X) ≤ gD * (2 * Y + W) := by
    rw [Nat.mul_add, Nat.mul_left_comm gD 2 X, Nat.mul_left_comm gD 2 Y]; omega
  have := Nat.le_of_mul_le_mul_left e1 hgD
  omega

/-- The hypotheses of `HdrSmallObl`, restricted to `128 ≤ litBuf < litTop`, plus the named tree
facts `DummyOnly`, `FibDepth` (both trees) and `BlTreeNearOpt gN gD`. -/
def HdrSmallOblUpTo (litTop gN gD : Nat) : Prop :=
  ∀ (pblk : Machine.Block) (litBuf n bv0 maxL maxD blcodes : Nat) (lLen dLen blLen : Nat → Nat),
    128 ≤ litBuf → litBuf ≤ 32768 → litBuf < litTop →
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
    BlTreeNearOpt gN gD lLen dLen blLen maxL maxD →
    (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) +
        symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256 →
    (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) + 19 ≤
      6 * litBuf

/-- **The corrected obligation** (`HdrSmallObl` plus the named tree facts): the range
`128 ≤ litBuf < 384`. -/
abbrev HdrSmallObl' (gN gD : Nat) : Prop := HdrSmallOblUpTo 384 gN gD

/-- **Reduction.** With bit-length gap at most half a bit per RLE symbol, the corrected
obligation follows from its `litBuf < 252` part (`memLevel 1`); `hdr_mid` covers the rest. -/
theorem hdrSmallObl'_of_lt252 {gN gD : Nat} (hgD : 0 < gD) (hg : 2 * gN ≤ gD)
    (hsmall : HdrSmallOblUpTo 252 gN gD) : HdrSmallObl' gN gD := by
  intro pblk litBuf n bv0 maxL maxD blcodes lLen dLen blLen hlb1 hlb2 _ hn hbv0 hmaxL1
    hmaxL2 hmaxD2 hbc hdist hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hdumL hdumD hfibL
    hfibD hbl hopt
  by_cases h252 : litBuf < 252
  · exact hsmall pblk litBuf n bv0 maxL maxD blcodes lLen dLen blLen hlb1 hlb2 h252 hn hbv0
      hmaxL1 hmaxL2 hmaxD2 hbc hdist hl_act hd_act hl15 hd15 hbl7 hkrL hkrD hnear hdumL hdumD
      hfibL hfibD hbl hopt
  · exact hdr_mid (by omega) hn hmaxL2 hmaxD2 hbc hl15 hd15 hfibL hfibD
      (blTreeNearOpt_half hgD hg hbl)

/-! ## Weighted RLE coverage -/

/-- **Weighted RLE coverage.** If every flush of a chunk of `c1` positions of value `cur` has
`κ`-weight `≤ c1 * pot cur` (stated through `rleFlushBits`, extras cancelling), then the
`κ`-weighted RLE frequencies are bounded by the `pot`-sum over the positions. -/
theorem rleRun_weighted_le {lenFn : Nat → Nat} {maxCode : Nat} {κ pot : Nat → Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15)
    (hchunk : ∀ (cur : Nat) (prev : Int) (c1 minCnt : Nat), cur ≤ 15 → 3 ≤ minCnt →
      (cur = 0 → ¬ c1 ≤ 10 → 11 ≤ c1) → (cur ≠ 0 → (cur : Int) ≠ prev → 4 ≤ minCnt) →
      rleFlushBits cur prev c1 minCnt κ ≤ c1 * pot cur + rleFlushBits cur prev c1 minCnt (fun _ => 0)) :
    ∀ n ≤ maxCode + 1,
      rs (fun s => (rleRun lenFn maxCode n).2 s * κ s) 19 +
          (rleRun lenFn maxCode n).1.count * pot (rleRun lenFn maxCode n).1.nextlen ≤
        rs (fun i => pot (lenFn i)) n
  | 0, _ => by simp [rleRun, rleInit, rs_eq_zero]
  | n + 1, hn => by
    have ih := rleRun_weighted_le hlen hchunk n (by omega)
    have hok := rleRun_ok hlen n (by omega)
    have hnx : (rleRun lenFn maxCode n).1.nextlen = lenFn n := by
      rw [hok.2.2.1]; unfold rleExtLen; simp only [show n ≤ maxCode by omega, ↓reduceIte]
    have hcur : (rleRun lenFn maxCode n).1.nextlen ≤ 15 := by rw [hnx]; exact hlen n (by omega)
    simp only [rleRun, rleStep]
    rw [rs_succ (fun i => pot (lenFn i)) n]
    rw [hnx] at ih
    by_cases hcont : (rleRun lenFn maxCode n).1.count + 1 < (rleRun lenFn maxCode n).1.maxCnt ∧
        (rleRun lenFn maxCode n).1.nextlen = rleExtLen lenFn maxCode (n + 1)
    · simp only [ite_eq_left hcont]
      have hnx2 : rleExtLen lenFn maxCode (n + 1) = lenFn n := by rw [← hcont.2, hnx]
      rw [hnx2]; simp only [Nat.add_zero, Nat.succ_mul]
      omega
    · simp only [ite_eq_right hcont, rleNextAfterFlush, Nat.zero_mul, Nat.add_zero]
      rw [hnx]
      have hcur' : lenFn n ≤ 15 := hlen n (by omega)
      have hch := hchunk (lenFn n) (rleRun lenFn maxCode n).1.prevlen
        ((rleRun lenFn maxCode n).1.count + 1)
        (rleRun lenFn maxCode n).1.minCnt hcur' hok.2.2.2.2.2.2.1 (fun _ h10 => by omega)
        (fun hnz hnp => by
          have := (hok.2.2.2.2.2.2.2.2.2.2.2 ⟨by rw [hnx]; exact hnz, by rw [hnx]; exact hnp⟩).2
          omega)
      have hopt := rleFlushBits_eq_opt (prev := (rleRun lenFn maxCode n).1.prevlen)
        (c1 := (rleRun lenFn maxCode n).1.count + 1)
        (minCnt := (rleRun lenFn maxCode n).1.minCnt) (blLen := κ) hcur'
      have hopt0 := rleFlushBits_eq_opt (prev := (rleRun lenFn maxCode n).1.prevlen)
        (c1 := (rleRun lenFn maxCode n).1.count + 1)
        (minCnt := (rleRun lenFn maxCode n).1.minCnt) (blLen := fun _ => 0) hcur'
      have hsplit : rs (fun b => rleFlushFreq (lenFn n) (rleRun lenFn maxCode n).1.prevlen
            ((rleRun lenFn maxCode n).1.count + 1) (rleRun lenFn maxCode n).1.minCnt b *
            (κ b + extraBlbitsNat b)) 19 =
          rs (fun b => rleFlushFreq (lenFn n) (rleRun lenFn maxCode n).1.prevlen
            ((rleRun lenFn maxCode n).1.count + 1) (rleRun lenFn maxCode n).1.minCnt b * κ b) 19 +
          rs (fun b => rleFlushFreq (lenFn n) (rleRun lenFn maxCode n).1.prevlen
            ((rleRun lenFn maxCode n).1.count + 1) (rleRun lenFn maxCode n).1.minCnt b *
            (0 + extraBlbitsNat b)) 19 := by
        rw [← rs_add]; exact rs_congr (fun b _ => by simp only [Nat.zero_add]; rw [Nat.mul_add])
      have hadd : rs (fun s => ((rleRun lenFn maxCode n).2 s +
            rleFlushFreq (lenFn n) (rleRun lenFn maxCode n).1.prevlen
              ((rleRun lenFn maxCode n).1.count + 1) (rleRun lenFn maxCode n).1.minCnt s) * κ s) 19 =
          rs (fun s => (rleRun lenFn maxCode n).2 s * κ s) 19 +
          rs (fun s => rleFlushFreq (lenFn n) (rleRun lenFn maxCode n).1.prevlen
              ((rleRun lenFn maxCode n).1.count + 1) (rleRun lenFn maxCode n).1.minCnt s * κ s) 19 := by
        rw [← rs_add]; exact rs_congr (fun b _ => Nat.add_mul _ _ _)
      rw [hadd]
      rw [Nat.succ_mul] at hch
      omega

theorem rleTotalFreq_weighted_le {lenFn : Nat → Nat} {maxCode : Nat} {κ pot : Nat → Nat}
    (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15)
    (hchunk : ∀ (cur : Nat) (prev : Int) (c1 minCnt : Nat), cur ≤ 15 → 3 ≤ minCnt →
      (cur = 0 → ¬ c1 ≤ 10 → 11 ≤ c1) → (cur ≠ 0 → (cur : Int) ≠ prev → 4 ≤ minCnt) →
      rleFlushBits cur prev c1 minCnt κ ≤ c1 * pot cur + rleFlushBits cur prev c1 minCnt (fun _ => 0)) :
    rs (fun s => rleTotalFreq lenFn maxCode s * κ s) 19 ≤ rs (fun i => pot (lenFn i)) (maxCode + 1) := by
  have h := rleRun_weighted_le hlen hchunk (maxCode + 1) (Nat.le_refl _)
  unfold rleTotalFreq; omega

/-- Nonzero coverage: `Σ_{1 ≤ s ≤ 15} φ s + 3 φ 16 ≤ #{i ≤ maxCode : len i ≠ 0}`. -/
theorem rle_cov_nonzero {lenFn : Nat → Nat} {maxCode : Nat} (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) :
    rs (fun s => rleTotalFreq lenFn maxCode s *
        (if 1 ≤ s ∧ s ≤ 15 then 1 else if s = 16 then 3 else 0)) 19 ≤
      rs (fun i => if lenFn i = 0 then 0 else 1) (maxCode + 1) := by
  apply rleTotalFreq_weighted_le (κ := fun s => if 1 ≤ s ∧ s ≤ 15 then 1 else if s = 16 then 3 else 0)
    (pot := fun v => if v = 0 then 0 else 1) hlen
  intro cur prev c1 minCnt hcur hmin3 hc11 hmin4
  unfold rleFlushBits
  by_cases hc : c1 < minCnt
  · simp only [hc, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    apply Nat.mul_le_mul_left
    by_cases h0 : cur = 0
    · simp [h0]
    · simp [h0, show 1 ≤ cur ∧ cur ≤ 15 from ⟨by omega, hcur⟩]
  · simp only [hc, ↓reduceIte]
    by_cases hcz : cur ≠ 0
    · have h1 : 1 * c1 ≤ c1 * 1 := by omega
      simp only [hcz, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hp : (cur : Int) ≠ prev
      · have := hmin4 hcz hp
        simp only [hp, not_false_eq_true, ↓reduceIte, show 1 ≤ cur ∧ cur ≤ 15 from ⟨by omega, hcur⟩]
        simp; omega
      · simp only [hp, ↓reduceIte]; simp; omega
    · have hc0 : cur = 0 := by omega
      simp only [hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      split <;> simp

/-- Zero coverage: `φ 0 + 3 φ 17 + 11 φ 18 ≤ #{i ≤ maxCode : len i = 0}`. -/
theorem rle_cov_zero {lenFn : Nat → Nat} {maxCode : Nat} (hlen : ∀ i ≤ maxCode, lenFn i ≤ 15) :
    rs (fun s => rleTotalFreq lenFn maxCode s *
        (if s = 0 then 1 else if s = 17 then 3 else if s = 18 then 11 else 0)) 19 ≤
      rs (fun i => if lenFn i = 0 then 1 else 0) (maxCode + 1) := by
  apply rleTotalFreq_weighted_le
    (κ := fun s => if s = 0 then 1 else if s = 17 then 3 else if s = 18 then 11 else 0)
    (pot := fun v => if v = 0 then 1 else 0) hlen
  intro cur prev c1 minCnt hcur hmin3 hc11 hmin4
  unfold rleFlushBits
  by_cases hc : c1 < minCnt
  · simp only [hc, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    apply Nat.mul_le_mul_left
    by_cases h0 : cur = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, show cur ≠ 17 by omega, show cur ≠ 18 by omega]; omega
  · simp only [hc, ↓reduceIte]
    by_cases hcz : cur ≠ 0
    · simp only [hcz, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hp : (cur : Int) ≠ prev
      · simp only [hp, not_false_eq_true, ↓reduceIte, show cur ≠ 17 by omega,
          show cur ≠ 18 by omega]; simp
      · simp only [hp, ↓reduceIte]; simp
    · have hc0 : cur = 0 := by omega
      simp only [hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases h10 : c1 ≤ 10
      · simp only [h10, ↓reduceIte]; simp; omega
      · have := hc11 hc0 h10; simp only [h10, ↓reduceIte]; simp; omega

/-! ## Arm selection in frequency form -/

theorem rs_mul_add_split (F a b : Nat → Nat) (N : Nat) :
    rs (fun i => F i * (a i + b i)) N = rs (fun i => F i * a i) N + rs (fun i => F i * b i) N := by
  rw [← rs_add]; exact rs_congr (fun _ _ => Nat.mul_add _ _ _)

/-- **Arm selection, frequency form.** `hopt_lt` with the extra bits cancelled:
`hdr + Σ F·lLen + Σ G·dLen < Σ F·static + 5 Σ G` (`F`, `G` the tree frequencies; `F` counts EOB). -/
theorem hopt_freq {pblk : Machine.Block} {litBuf n hdr : Nat} {lLen dLen : Nat → Nat}
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hopt : hdr + symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256) :
    hdr + rs (fun i => symLtreeFreq pblk litBuf n i * lLen i) 286 +
        rs (fun i => symDtreeFreq pblk litBuf n i * dLen i) 30 <
      rs (fun i => symLtreeFreq pblk litBuf n i * staticLtreeLen i) 286 +
        rs (fun i => symDtreeFreq pblk litBuf n i * 5) 30 := by
  have h1 := symCumBits_eq_freq_sum lLen dLen pblk litBuf n hdist
  have h2 := symCumBits_eq_freq_sum staticLtreeLen staticDtreeLen pblk litBuf n hdist
  rw [rs_mul_add_split, rs_mul_add_split] at h1 h2
  simp only [staticDtreeLen] at h2
  omega

end Zlib.Proof.TreesHdrSmall
