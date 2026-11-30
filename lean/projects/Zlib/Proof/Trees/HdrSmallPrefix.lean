import Zlib.Proof.Trees.HdrSmall

/-!
# Sharpened dynamic prefix bound for small buffers (`Zlib.Proof.TreesHdrSmallPrefix`)

Re-derivation (the originals in `TreesSend` are private) of the geometric prefix bound of
`TreesSend.geometric_pref_bound`, with the exact suffix penalty: one bit per remaining symbol in
the literal/length tree plus one per remaining match in the distance tree (the original states
two bits per remaining literal). This gives `dyn_compress_prefix_safe_small`: the prefix
non-overlap holds whenever `bv0 + 4 + hdr + n + M < 8 * litBuf` (`M` = matches), instead of
`hdr + 19 ≤ 6 * litBuf`.
-/

namespace Zlib.Proof.TreesHdrSmallPrefix

set_option maxRecDepth 4096

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
  Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesScan
  Zlib.Proof.TreesSend


theorem symLcAt_lt256 (pblk : Block) (litBuf k : Nat) : symLcAt pblk litBuf k < 256 := by
  unfold symLcAt
  cases pblk.bytes (litBuf + 3 * k + 2) with
  | byte u => exact u.toBitVec.isLt
  | _ => exact (by decide : (0 : Nat) < 256)

theorem lcode_lt_29 {lc : Nat} (hlc : lc < 256) :
    (Zlib.Tables.treesH_vals__length_code[lc]!).toNat < 29 := by
  have hall : (List.range 256).all (fun x => decide ((Zlib.Tables.treesH_vals__length_code[x]!).toNat < 29)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall lc (List.mem_range.mpr hlc))

theorem dcode_lt_30 {dm1 : Nat} (hdm1 : dm1 < 32768) :
    (Zlib.Tables.treesH_vals__dist_code[if dm1 < 256 then dm1 else 256 + dm1 / 128]!).toNat < 30 := by
  have hall : (List.range 512).all (fun j => decide ((Zlib.Tables.treesH_vals__dist_code[j]!).toNat < 30)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall (if dm1 < 256 then dm1 else 256 + dm1 / 128)
    (List.mem_range.mpr (by split <;> omega)))


def litCount (pblk : Block) (litBuf : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => litCount pblk litBuf k + if symDistAt pblk litBuf k = 0 then 1 else 0

def matCount (pblk : Block) (litBuf : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => matCount pblk litBuf k + if symDistAt pblk litBuf k = 0 then 0 else 1

theorem lit_add_mat_eq (pblk : Block) (litBuf : Nat) :
    ∀ k, litCount pblk litBuf k + matCount pblk litBuf k = k
  | 0 => rfl
  | k + 1 => by have := lit_add_mat_eq pblk litBuf k; unfold litCount matCount; split <;> omega

theorem rs_le_rs {N : Nat} {F G : Nat → Nat} (h : ∀ i < N, F i ≤ G i) : rs F N ≤ rs G N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih => rw [rs_succ, rs_succ]; exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h N (Nat.lt_succ_self N))

theorem symFreq_counts (pblk : Block) (litBuf : Nat)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768) :
    ∀ m ≤ n,
      rs (symLtreeFreq pblk litBuf m) 256 = litCount pblk litBuf m ∧
      symLtreeFreq pblk litBuf m 256 = 1 ∧
      rs (fun c => symLtreeFreq pblk litBuf m (257 + c)) 29 = matCount pblk litBuf m ∧
      rs (symDtreeFreq pblk litBuf m) 30 = matCount pblk litBuf m
  | 0, _ => by
    refine ⟨rs_eq_zero (fun i hi => by simp [symLtreeFreq, show i ≠ 256 by omega]), by simp [symLtreeFreq],
      rs_eq_zero (fun c _ => by simp [symLtreeFreq, show 257 + c ≠ 256 by omega]),
      rs_eq_zero (fun _ _ => by simp [symDtreeFreq])⟩
  | m + 1, hm => by
    obtain ⟨hl256, he256, hm29, hd30⟩ := symFreq_counts pblk litBuf hdist m (by omega)
    have hlc := symLcAt_lt256 pblk litBuf m
    rw [litCount, matCount]
    by_cases hd0 : symDistAt pblk litBuf m = 0
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ite_eq_left hd0, ← hl256, rs_congr (G := fun i => symLtreeFreq pblk litBuf m i +
            (if i = symLcAt pblk litBuf m then 1 else 0))
          (fun i _ => by
            simp only [symLtreeFreq, hd0, beq_self_eq_true, ↓reduceIte]
            by_cases e : symLcAt pblk litBuf m = i
            · rw [ite_eq_left e, ite_eq_left e.symm]
            · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm)])]
        rw [rs_add, rs_single, ite_eq_left hlc]
      · simp only [symLtreeFreq, hd0, beq_self_eq_true, ↓reduceIte, he256]
        rw [ite_eq_right (show ¬ symLcAt pblk litBuf m = 256 by omega)]
      · have h3 : rs (fun c => symLtreeFreq pblk litBuf (m + 1) (257 + c)) 29 =
            rs (fun c => symLtreeFreq pblk litBuf m (257 + c)) 29 := rs_congr (fun c _ => by
          rw [symLtreeFreq]
          simp only [hd0, beq_self_eq_true, ↓reduceIte]
          rw [ite_eq_right (show ¬ symLcAt pblk litBuf m = 257 + c by omega), Nat.add_zero])
        rw [ite_eq_left hd0, Nat.add_zero, h3]; exact hm29
      · have h4 : rs (symDtreeFreq pblk litBuf (m + 1)) 30 = rs (symDtreeFreq pblk litBuf m) 30 :=
          rs_congr (fun d _ => by rw [symDtreeFreq]; simp [hd0])
        rw [ite_eq_left hd0, Nat.add_zero, h4]; exact hd30
    · let lcode := (Zlib.Tables.treesH_vals__length_code[symLcAt pblk litBuf m]!).toNat
      let dm1 := symDistAt pblk litBuf m - 1
      let dcode := (Zlib.Tables.treesH_vals__dist_code[if dm1 < 256 then dm1 else 256 + dm1 / 128]!).toNat
      have hlc29 := lcode_lt_29 hlc
      have hdc30 := dcode_lt_30 (dm1 := dm1) (by have := hdist m (by omega); omega)
      have hbeq : (symDistAt pblk litBuf m == 0) = false := beq_false_of_ne hd0
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : rs (symLtreeFreq pblk litBuf (m + 1)) 256 = rs (symLtreeFreq pblk litBuf m) 256 :=
          rs_congr (fun i hi => by
            rw [symLtreeFreq]
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right (show ¬ lcode + 257 = i by omega), Nat.add_zero])
        rw [ite_eq_right hd0, Nat.add_zero, h1]; exact hl256
      · simp only [symLtreeFreq, hbeq, Bool.false_eq_true, ↓reduceIte, he256]
        rw [ite_eq_right (show ¬ lcode + 257 = 256 by omega)]
      · rw [ite_eq_right hd0, ← hm29, rs_congr (G := fun c => symLtreeFreq pblk litBuf m (257 + c) +
            (if c = lcode then 1 else 0))
          (fun c _ => by
            simp only [symLtreeFreq, hbeq, Bool.false_eq_true, ↓reduceIte]
            change _ + (if lcode + 257 = 257 + c then 1 else 0) = _
            by_cases e : c = lcode; (subst e; simp [Nat.add_comm]); simp [e, show lcode + 257 ≠ 257 + c by omega])]
        rw [rs_add, rs_single, ite_eq_left hlc29]
      · rw [ite_eq_right hd0, ← hd30, rs_congr (G := fun d => symDtreeFreq pblk litBuf m d +
            (if d = dcode then 1 else 0))
          (fun d _ => by
            simp only [symDtreeFreq]
            rw [ite_eq_left (show symDistAt pblk litBuf m ≠ 0 from hd0)]
            by_cases e : dcode = d
            · rw [ite_eq_left e, ite_eq_left e.symm]
            · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm)])]
        rw [rs_add, rs_single, ite_eq_left hdc30]

theorem symFreq_mono {pblk : Block} {litBuf a b : Nat} (hab : a ≤ b) :
    (∀ i, symLtreeFreq pblk litBuf a i ≤ symLtreeFreq pblk litBuf b i) ∧
    (∀ d, symDtreeFreq pblk litBuf a d ≤ symDtreeFreq pblk litBuf b d) ∧
    litCount pblk litBuf a ≤ litCount pblk litBuf b ∧
    matCount pblk litBuf a ≤ matCount pblk litBuf b := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction q with
  | zero => exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | succ q ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    refine ⟨fun i => ?_, fun d => ?_, ?_, ?_⟩
    · rw [← Nat.add_assoc]; simp only [symLtreeFreq]; have := h1 i; omega
    · rw [← Nat.add_assoc]; simp only [symDtreeFreq]; have := h2 d; omega
    · rw [← Nat.add_assoc, litCount]; omega
    · rw [← Nat.add_assoc, matCount]; omega

theorem geometric_pref_bound_sharp {pblk : Block} {litBuf n : Nat} {lLen dLen : Nat → Nat}
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hksL0 : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hksD0 : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hopt : DynTreeNearOpt pblk litBuf n lLen dLen)
    {k : Nat} (hk : k ≤ n) :
    symCumBits lLen dLen pblk litBuf k ≤
      11 * litCount pblk litBuf k + 26 * matCount pblk litBuf k +
      (litCount pblk litBuf n - litCount pblk litBuf k) +
      2 * (matCount pblk litBuf n - matCount pblk litBuf k) +
      1 + 2 * (if litBuf ≤ 2582 then 0 else 2 * litBuf) := by
  let baseL : Nat → Nat := fun i => if i < 257 then 11 else 10 - extraLbitsNat i
  let altL : Nat → Nat := fun i => if lLen i = 0 then baseL i else min (lLen i + 1) (baseL i)
  let baseD : Nat → Nat := fun d => 16 - extraDbitsNat d
  let altD : Nat → Nat := fun d => if dLen d = 0 then baseD d else min (dLen d + 1) (baseD d)
  have hbaseL_rng : ∀ i < 286, 1 ≤ baseL i ∧ baseL i ≤ 16 := fun i hi => by
    dsimp only [baseL]; split; omega; (have := extraLbitsNat_le i hi; omega)
  have hbaseD_rng : ∀ d < 30, 1 ≤ baseD d ∧ baseD d ≤ 16 := fun d hd => by
    dsimp only [baseD]; have := extraDbitsNat_le d hd; omega
  have haltL_rng : ∀ i < 286, 1 ≤ altL i ∧ altL i ≤ 16 := fun i hi => by
    have := hbaseL_rng i hi; have := hl15 i hi; dsimp only [altL]; split <;> omega
  have haltD_rng : ∀ d < 30, 1 ≤ altD d ∧ altD d ≤ 16 := fun d hd => by
    have := hbaseD_rng d hd; have := hd15 d hd; dsimp only [altD]; split <;> omega
  have hpow_min : ∀ a b : Nat, 2 ^ (16 - min a b) ≤ 2 ^ (16 - a) + 2 ^ (16 - b) := fun a b => by
    by_cases h : a ≤ b
    · rw [Nat.min_eq_left h]; exact Nat.le_add_right _ _
    · rw [Nat.min_eq_right (by omega)]; exact Nat.le_add_left _ _
  have hks_baseL : rs (fun i => 2 ^ (16 - baseL i)) 286 = 24672 := by decide
  have hks_baseD : rs (fun d => 2 ^ (16 - baseD d)) 30 = 32768 := by decide
  have hks_altL : rs (fun i => 2 ^ (16 - altL i)) 286 ≤ 2 ^ 16 := by
    have hle := rs_le_rs (N := 286) (F := fun i => 2 ^ (16 - altL i))
      (G := fun i => (if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) + 2 ^ (16 - baseL i)) (fun i hi => by
        dsimp only [altL]; split
        · omega
        · have := hpow_min (lLen i + 1) (baseL i); rw [show 16 - (lLen i + 1) = 15 - lLen i by omega] at this; omega)
    rw [rs_add, hks_baseL] at hle; omega
  have hks_altD : rs (fun d => 2 ^ (16 - altD d)) 30 ≤ 2 ^ 16 := by
    have hle := rs_le_rs (N := 30) (F := fun d => 2 ^ (16 - altD d))
      (G := fun d => (if dLen d = 0 then 0 else 2 ^ (15 - dLen d)) + 2 ^ (16 - baseD d)) (fun d hd => by
        dsimp only [altD]; split
        · omega
        · have := hpow_min (dLen d + 1) (baseD d); rw [show 16 - (dLen d + 1) = 15 - dLen d by omega] at this; omega)
    rw [rs_add, hks_baseD] at hle; omega
  have hnearL := hopt.1 altL haltL_rng hks_altL
  have hnearD := hopt.2 altD haltD_rng hks_altD
  obtain ⟨hfL_le, hfD_le, hl_mono, hm_mono⟩ := symFreq_mono (pblk := pblk) (litBuf := litBuf) hk
  have hcanL : rs (fun i => symLtreeFreq pblk litBuf k i * lLen i) 286 ≤
      rs (fun i => symLtreeFreq pblk litBuf k i * baseL i) 286 +
      rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 +
      (if litBuf ≤ 2582 then 0 else 2 * litBuf) := by
    have h1 := rs_le_rs (N := 286) (F := fun i => symLtreeFreq pblk litBuf n i * altL i)
      (G := fun i => symLtreeFreq pblk litBuf k i * baseL i +
        (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * (lLen i + 1)) (fun i hi => by
        by_cases hfnz : symLtreeFreq pblk litBuf n i = 0
        · have hfkz : symLtreeFreq pblk litBuf k i = 0 := by have := hfL_le i; omega
          simp [hfnz, hfkz]
        · have hlpos := (hl_act i hi hfnz).1
          have ha1 : altL i ≤ baseL i := by dsimp only [altL]; rw [ite_eq_right (by omega)]; exact Nat.min_le_right _ _
          have ha2 : altL i ≤ lLen i + 1 := by dsimp only [altL]; rw [ite_eq_right (by omega)]; exact Nat.min_le_left _ _
          obtain ⟨δ, hδ⟩ : ∃ δ, symLtreeFreq pblk litBuf n i = symLtreeFreq pblk litBuf k i + δ :=
            ⟨_, (Nat.add_sub_of_le (hfL_le i)).symm⟩
          rw [hδ, Nat.add_sub_cancel_left, Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ ha1) (Nat.mul_le_mul_left _ ha2))
    rw [rs_add] at h1
    have hs1 : rs (fun i => symLtreeFreq pblk litBuf n i * lLen i) 286 =
        rs (fun i => symLtreeFreq pblk litBuf k i * lLen i) 286 +
        rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * lLen i) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => by rw [← Nat.add_mul, Nat.add_sub_of_le (hfL_le i)])
    have hs2 : rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * (lLen i + 1)) 286 =
        rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * lLen i) 286 +
        rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => by rw [Nat.mul_add, Nat.mul_one])
    omega
  have hcanD : rs (fun d => symDtreeFreq pblk litBuf k d * dLen d) 30 ≤
      rs (fun d => symDtreeFreq pblk litBuf k d * baseD d) 30 +
      rs (fun d => symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) 30 +
      (if litBuf ≤ 2582 then 0 else 2 * litBuf) := by
    have h1 := rs_le_rs (N := 30) (F := fun d => symDtreeFreq pblk litBuf n d * altD d)
      (G := fun d => symDtreeFreq pblk litBuf k d * baseD d +
        (symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) * (dLen d + 1)) (fun d hd => by
        by_cases hfnz : symDtreeFreq pblk litBuf n d = 0
        · have hfkz : symDtreeFreq pblk litBuf k d = 0 := by have := hfD_le d; omega
          simp [hfnz, hfkz]
        · have hdpos := (hd_act d hd hfnz).1
          have ha1 : altD d ≤ baseD d := by dsimp only [altD]; rw [ite_eq_right (by omega)]; exact Nat.min_le_right _ _
          have ha2 : altD d ≤ dLen d + 1 := by dsimp only [altD]; rw [ite_eq_right (by omega)]; exact Nat.min_le_left _ _
          obtain ⟨δ, hδ⟩ : ∃ δ, symDtreeFreq pblk litBuf n d = symDtreeFreq pblk litBuf k d + δ :=
            ⟨_, (Nat.add_sub_of_le (hfD_le d)).symm⟩
          rw [hδ, Nat.add_sub_cancel_left, Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ ha1) (Nat.mul_le_mul_left _ ha2))
    rw [rs_add] at h1
    have hs1 : rs (fun d => symDtreeFreq pblk litBuf n d * dLen d) 30 =
        rs (fun d => symDtreeFreq pblk litBuf k d * dLen d) 30 +
        rs (fun d => (symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) * dLen d) 30 := by
      rw [← rs_add]; exact rs_congr (fun d _ => by rw [← Nat.add_mul, Nat.add_sub_of_le (hfD_le d)])
    have hs2 : rs (fun d => (symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) * (dLen d + 1)) 30 =
        rs (fun d => (symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) * dLen d) 30 +
        rs (fun d => symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) 30 := by
      rw [← rs_add]; exact rs_congr (fun d _ => by rw [Nat.mul_add, Nat.mul_one])
    omega
  obtain ⟨hlk256, hek256, hmk29, hdk30⟩ := symFreq_counts pblk litBuf hdist k hk
  obtain ⟨hln256, hen256, hmn29, hdn30⟩ := symFreq_counts pblk litBuf hdist n (Nat.le_refl _)
  have hcanL2 : rs (fun i => symLtreeFreq pblk litBuf k i * lLen i) 286 + 10 ≤
      rs (fun i => symLtreeFreq pblk litBuf k i * baseL i) 286 + lLen 256 +
      rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 +
      (if litBuf ≤ 2582 then 0 else 2 * litBuf) := by
    let bL' : Nat → Nat := fun i => if i = 256 then lLen i + 1 else baseL i
    have h1 := rs_le_rs (N := 286) (F := fun i => symLtreeFreq pblk litBuf n i * altL i)
      (G := fun i => symLtreeFreq pblk litBuf k i * bL' i +
        (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * (lLen i + 1)) (fun i hi => by
        by_cases hfnz : symLtreeFreq pblk litBuf n i = 0
        · have hfkz : symLtreeFreq pblk litBuf k i = 0 := by have := hfL_le i; omega
          simp [hfnz, hfkz]
        · have hlpos := (hl_act i hi hfnz).1
          have ha1 : altL i ≤ baseL i := by dsimp only [altL]; rw [ite_eq_right (by omega)]; exact Nat.min_le_right _ _
          have ha2 : altL i ≤ lLen i + 1 := by dsimp only [altL]; rw [ite_eq_right (by omega)]; exact Nat.min_le_left _ _
          have ha1' : altL i ≤ bL' i := by
            by_cases h256 : i = 256
            · have : bL' i = lLen i + 1 := ite_eq_left h256
              rw [this]; exact ha2
            · have : bL' i = baseL i := ite_eq_right h256
              rw [this]; exact ha1
          obtain ⟨δ, hδ⟩ : ∃ δ, symLtreeFreq pblk litBuf n i = symLtreeFreq pblk litBuf k i + δ :=
            ⟨_, (Nat.add_sub_of_le (hfL_le i)).symm⟩
          rw [hδ, Nat.add_sub_cancel_left, Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ ha1') (Nat.mul_le_mul_left _ ha2))
    rw [rs_add] at h1
    have hs1 : rs (fun i => symLtreeFreq pblk litBuf n i * lLen i) 286 =
        rs (fun i => symLtreeFreq pblk litBuf k i * lLen i) 286 +
        rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * lLen i) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => by rw [← Nat.add_mul, Nat.add_sub_of_le (hfL_le i)])
    have hs2 : rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * (lLen i + 1)) 286 =
        rs (fun i => (symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) * lLen i) 286 +
        rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => by rw [Nat.mul_add, Nat.mul_one])
    have e := rs_congr (n := 286)
      (F := fun i => symLtreeFreq pblk litBuf k i * bL' i + (if i = 256 then symLtreeFreq pblk litBuf k i * baseL i else 0))
      (G := fun i => symLtreeFreq pblk litBuf k i * baseL i + (if i = 256 then symLtreeFreq pblk litBuf k i * (lLen i + 1) else 0))
      (fun i _ => by
        by_cases h256 : i = 256
        · have hb : bL' i = lLen i + 1 := ite_eq_left h256
          rw [hb, ite_eq_left h256, ite_eq_left h256]; exact Nat.add_comm _ _
        · have hb : bL' i = baseL i := ite_eq_right h256
          rw [hb, ite_eq_right h256, ite_eq_right h256])
    rw [rs_add, rs_add, rs_single, rs_single] at e
    simp only [ite_eq_left (show 256 < 286 by decide), hek256, Nat.one_mul] at e
    have hb256 : baseL 256 = 11 := rfl
    omega
  have hfL_sum_eq : ∀ m, rs (symLtreeFreq pblk litBuf m) 286 =
      rs (symLtreeFreq pblk litBuf m) 256 + symLtreeFreq pblk litBuf m 256 +
      rs (fun c => symLtreeFreq pblk litBuf m (257 + c)) 29 := fun m => by
    rw [show (286 : Nat) = 256 + (1 + 29) by decide, rs_split, rs_split]
    have e1 : rs (fun i => symLtreeFreq pblk litBuf m (256 + i)) 1 = symLtreeFreq pblk litBuf m 256 := by
      simp [rs_succ]
    have e2 : rs (fun i => symLtreeFreq pblk litBuf m (256 + (1 + i))) 29 =
        rs (fun c => symLtreeFreq pblk litBuf m (257 + c)) 29 :=
      rs_congr (fun c _ => by rw [show 256 + (1 + c) = 257 + c by omega])
    rw [e1, e2]; omega
  have hsubL : rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 = n - k := by
    have : rs (symLtreeFreq pblk litBuf k) 286 +
        rs (fun i => symLtreeFreq pblk litBuf n i - symLtreeFreq pblk litBuf k i) 286 =
        rs (symLtreeFreq pblk litBuf n) 286 := by
      rw [← rs_add]; exact rs_congr (fun i _ => Nat.add_sub_of_le (hfL_le i))
    rw [hfL_sum_eq k, hfL_sum_eq n, hlk256, hek256, hmk29, hln256, hen256, hmn29] at this
    have := lit_add_mat_eq pblk litBuf k; have := lit_add_mat_eq pblk litBuf n; omega
  have hsubD : rs (fun d => symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) 30 =
      matCount pblk litBuf n - matCount pblk litBuf k := by
    have : rs (symDtreeFreq pblk litBuf k) 30 +
        rs (fun d => symDtreeFreq pblk litBuf n d - symDtreeFreq pblk litBuf k d) 30 =
        rs (symDtreeFreq pblk litBuf n) 30 := by
      rw [← rs_add]; exact rs_congr (fun d _ => Nat.add_sub_of_le (hfD_le d))
    rw [hdk30, hdn30] at this; omega
  have hbase_cum : ∀ m ≤ k, symCumBits baseL baseD pblk litBuf m =
      11 * litCount pblk litBuf m + 26 * matCount pblk litBuf m := by
    intro m hm; induction m with
    | zero => simp [symCumBits, litCount, matCount]
    | succ m ih =>
      rw [symCumBits, litCount, matCount, ih (by omega)]
      have hlc := symLcAt_lt256 pblk litBuf m
      by_cases hd0 : symDistAt pblk litBuf m = 0
      · simp only [symStepBits, hd0, ↓reduceIte, baseL, show symLcAt pblk litBuf m < 257 by omega]; omega
      · have hd_le := hdist m (by omega); have hlc29 := lcode_lt_29 hlc
        have hdc30 := dcode_lt_30 (dm1 := symDistAt pblk litBuf m - 1) (by omega)
        have hel := extraLbitsNat_le ((Zlib.Tables.treesH_vals__length_code[symLcAt pblk litBuf m]!).toNat + 257) (by omega)
        have hed := extraDbitsNat_le _ hdc30
        simp only [symStepBits, hd0, ↓reduceIte, baseL, baseD,
          show ¬((Zlib.Tables.treesH_vals__length_code[symLcAt pblk litBuf m]!).toNat + 257 < 257) by omega]
        omega
  have hcum_dyn := symCumBits_eq_freq_sum lLen dLen pblk litBuf k (fun j hj => hdist j (by omega))
  have hcum_base := symCumBits_eq_freq_sum baseL baseD pblk litBuf k (fun j hj => hdist j (by omega))
  have hdist_mul : ∀ (N : Nat) (f a b : Nat → Nat),
      rs (fun i => f i * (a i + b i)) N = rs (fun i => f i * a i) N + rs (fun i => f i * b i) N :=
    fun N f a b => by rw [← rs_add]; exact rs_congr (fun i _ => Nat.mul_add _ _ _)
  rw [hdist_mul, hdist_mul] at hcum_dyn hcum_base
  rw [hbase_cum k (Nat.le_refl _), show baseL 256 = 11 from rfl] at hcum_base
  have hl256_1 := (hl_act 256 (by decide) (by rw [hen256]; decide)).1
  have := lit_add_mat_eq pblk litBuf k; have := lit_add_mat_eq pblk litBuf n
  omega


/-- **Sharpened prefix non-overlap** (`litBuf ≤ 2582`): for dynamic trees satisfying the
`build_tree` code-length facts, the bit position before symbol `k < n` stays below
`8 * (litBuf + 3 * k)` as soon as `bv0 + 4 + hdr + n + M < 8 * litBuf`, `M` the number of matches
(`= Σ dist-tree frequencies`). Compare `dyn_compress_prefix_safe'`: `hdr + 19 ≤ 6 * litBuf`. -/
theorem dyn_compress_prefix_safe_small {pblk : Block}
    {litBuf n bv0 hdr : Nat} {lLen dLen : Nat → Nat}
    (hlb2 : litBuf ≤ 2582)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hl15 : ∀ i < 286, lLen i ≤ 15) (hd15 : ∀ i < 30, dLen i ≤ 15)
    (hkrL : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15)
    (hkrD : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15)
    (hnear : DynTreeNearOpt pblk litBuf n lLen dLen)
    (hhdr : bv0 + 4 + hdr + n + rs (symDtreeFreq pblk litBuf n) 30 < 8 * litBuf) :
    ∀ k < n, bv0 + 3 + hdr + symCumBits lLen dLen pblk litBuf k < 8 * (litBuf + 3 * k) := by
  intro k hk
  have hlm_n := lit_add_mat_eq pblk litBuf n
  have hlm_k := lit_add_mat_eq pblk litBuf k
  obtain ⟨-, -, hLp_le, hMp_le⟩ := symFreq_mono (pblk := pblk) (litBuf := litBuf) (Nat.le_of_lt hk)
  have hM := (symFreq_counts pblk litBuf hdist n (Nat.le_refl _)).2.2.2
  have hg := geometric_pref_bound_sharp hdist hl_act hd_act hl15 hd15 hkrL hkrD hnear (Nat.le_of_lt hk)
  rw [ite_eq_left hlb2] at hg
  omega

end Zlib.Proof.TreesHdrSmallPrefix
