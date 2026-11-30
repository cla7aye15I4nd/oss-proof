import Zlib.Proof.Trees.HdrSmallVOf

/-!
# Fields of `LPCons` for the block quantities `vOf` (`Zlib.Proof.TreesHdrSmallFields`)

Regrouping of per-symbol sums by length (`regroup_cnt`, `regroup_wt`) and the `LPCons` fields
that follow from them and from the named tree facts.
-/

namespace Zlib.Proof.HdrSmall

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesScan Zlib.Proof.TreesSend Zlib.Proof.TreesHdrSmall
  Zlib.Proof.TreesHdrSmallFinal Zlib.Proof.TreesBitlenSetup

theorem S11_add (f g : Nat → Nat) : S11 (fun l => f l + g l) = S11 f + S11 g := by
  simp only [S11]; omega

/-- Adding one unit at length `k ∈ [1, 11]` to a length-indexed sum. -/
theorem S11_single (g : Nat → Nat) {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 11) :
    S11 (fun l => g l * (if k = l then 1 else 0)) = g k := by
  unfold S11
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
    k = 11 by omega) with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem S11_single' (g : Nat → Nat) {k : Nat} (hk : 11 < k ∨ k = 0) :
    S11 (fun l => g l * (if k = l then 1 else 0)) = 0 := by
  simp only [S11]
  have h1 : k ≠ 1 := by omega
  have h2 : k ≠ 2 := by omega
  have h3 : k ≠ 3 := by omega
  have h4 : k ≠ 4 := by omega
  have h5 : k ≠ 5 := by omega
  have h6 : k ≠ 6 := by omega
  have h7 : k ≠ 7 := by omega
  have h8 : k ≠ 8 := by omega
  have h9 : k ≠ 9 := by omega
  have h10 : k ≠ 10 := by omega
  have h11 : k ≠ 11 := by omega
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem cntIn_succ (len : Nat → Nat) (lo N l : Nat) :
    cntIn len lo (N + 1) l = cntIn len lo N l + if lo ≤ N ∧ len N = l then 1 else 0 := rfl

theorem wtIn_succ (F len : Nat → Nat) (lo N l : Nat) :
    wtIn F len lo (N + 1) l = wtIn F len lo N l + if lo ≤ N ∧ len N = l then F N else 0 := rfl

/-- **Regrouping by length.** For lengths `≤ 11` on `[lo, N)` and `g 0 = 0`:
`Σ_{lo ≤ i < N} g (len i) = Σ_{l = 1}^{11} g l * cntIn len lo N l`. -/
theorem regroup_cnt (len g : Nat → Nat) (lo : Nat) (hg0 : g 0 = 0) :
    ∀ N, (∀ i < N, lo ≤ i → len i ≤ 11) →
      rs (fun i => if lo ≤ i then g (len i) else 0) N = S11 (fun l => g l * cntIn len lo N l)
  | 0, _ => by simp [S11, cntIn]
  | N + 1, h => by
    rw [rs_succ, regroup_cnt len g lo hg0 N (fun i hi => h i (by omega))]
    have pt : ∀ l, g l * cntIn len lo (N + 1) l =
        g l * cntIn len lo N l + g l * (if len N = l then (if lo ≤ N then 1 else 0) else 0) := by
      intro l; rw [cntIn_succ]
      by_cases h1 : len N = l <;> by_cases h2 : lo ≤ N <;> simp [h1, h2, Nat.mul_add]
    have e : S11 (fun l => g l * cntIn len lo (N + 1) l) =
        S11 (fun l => g l * cntIn len lo N l) +
          S11 (fun l => g l * (if len N = l then (if lo ≤ N then 1 else 0) else 0)) := by
      simp only [S11, pt]; omega
    rw [e]
    by_cases hlo : lo ≤ N
    · simp only [hlo, ↓reduceIte]
      have h11 := h N (by omega) hlo
      by_cases h0 : len N = 0
      · rw [h0, hg0, S11_single' g (k := 0) (Or.inr rfl)]
      · rw [S11_single g (by omega) h11]
    · simp only [hlo, ↓reduceIte, Nat.add_zero]
      unfold S11; simp

/-- **Weighted regrouping.** For lengths `≤ 11`, and `F i ≠ 0 → len i ≠ 0` on `[lo, N)`:
`Σ_{lo ≤ i < N} F i * g (len i) = Σ_l g l * wtIn F len lo N l` (any `g`). -/
theorem regroup_wt (F len g : Nat → Nat) (lo : Nat) :
    ∀ N, (∀ i < N, lo ≤ i → len i ≤ 11) → (∀ i < N, lo ≤ i → F i ≠ 0 → len i ≠ 0) →
      rs (fun i => if lo ≤ i then F i * g (len i) else 0) N = S11 (fun l => g l * wtIn F len lo N l)
  | 0, _, _ => by simp [S11, wtIn]
  | N + 1, h, hF => by
    rw [rs_succ, regroup_wt F len g lo N (fun i hi => h i (by omega)) (fun i hi => hF i (by omega))]
    have pt : ∀ l, g l * wtIn F len lo (N + 1) l =
        g l * wtIn F len lo N l + (F N * g l) * (if len N = l then (if lo ≤ N then 1 else 0) else 0) := by
      intro l; rw [wtIn_succ]
      by_cases h1 : len N = l <;> by_cases h2 : lo ≤ N <;> simp [h1, h2, Nat.mul_add, Nat.mul_comm]
    have e : S11 (fun l => g l * wtIn F len lo (N + 1) l) =
        S11 (fun l => g l * wtIn F len lo N l) +
          S11 (fun l => (F N * g l) * (if len N = l then (if lo ≤ N then 1 else 0) else 0)) := by
      simp only [S11, pt]; omega
    rw [e]
    by_cases hlo : lo ≤ N
    · simp only [hlo, ↓reduceIte]
      have h11 := h N (by omega) hlo
      by_cases h0 : len N = 0
      · have hF0 : F N = 0 := Classical.byContradiction fun hc => hF N (by omega) hlo hc h0
        rw [hF0, Nat.zero_mul]
        unfold S11; simp
      · rw [S11_single (fun l => F N * g l) (by omega) h11]
    · simp only [hlo, ↓reduceIte, Nat.add_zero]
      unfold S11; simp

/-! ## Range splitting -/

theorem cntIn_empty (len : Nat → Nat) (a l : Nat) : cntIn len a a l = 0 :=
  rs_eq_zero (fun i hi => ite_eq_right (fun h => absurd h.1 (by omega)))

theorem wtIn_empty (F len : Nat → Nat) (a l : Nat) : wtIn F len a a l = 0 :=
  rs_eq_zero (fun i hi => ite_eq_right (fun h => absurd h.1 (by omega)))

theorem cntIn_split (len : Nat → Nat) (l lo a : Nat) (hla : lo ≤ a) :
    ∀ N, a ≤ N → cntIn len lo N l = cntIn len lo a l + cntIn len a N l
  | 0, h => by
    have ha : a = 0 := by omega
    subst ha; rw [cntIn_empty]; omega
  | N + 1, h => by
    by_cases ha : a = N + 1
    · subst ha; rw [cntIn_empty]; omega
    · rw [cntIn_succ, cntIn_succ, cntIn_split len l lo a hla N (by omega)]
      by_cases hc : len N = l
      · rw [ite_eq_left ⟨by omega, hc⟩, ite_eq_left ⟨by omega, hc⟩]; omega
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2)]; omega

theorem wtIn_split (F len : Nat → Nat) (l lo a : Nat) (hla : lo ≤ a) :
    ∀ N, a ≤ N → wtIn F len lo N l = wtIn F len lo a l + wtIn F len a N l
  | 0, h => by
    have ha : a = 0 := by omega
    subst ha; rw [wtIn_empty]; omega
  | N + 1, h => by
    by_cases ha : a = N + 1
    · subst ha; rw [wtIn_empty]; omega
    · rw [wtIn_succ, wtIn_succ, wtIn_split F len l lo a hla N (by omega)]
      by_cases hc : len N = l
      · rw [ite_eq_left ⟨by omega, hc⟩, ite_eq_left ⟨by omega, hc⟩]; omega
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc h.2)]; omega

theorem cntIn_one (len : Nat → Nat) (a l : Nat) :
    cntIn len a (a + 1) l = if len a = l then 1 else 0 := by
  rw [cntIn_succ, cntIn_empty, Nat.zero_add]
  by_cases hc : len a = l
  · rw [ite_eq_left ⟨Nat.le_refl _, hc⟩, ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc h.2), ite_eq_right hc]

theorem wtIn_one (F len : Nat → Nat) (a l : Nat) :
    wtIn F len a (a + 1) l = if len a = l then F a else 0 := by
  rw [wtIn_succ, wtIn_empty, Nat.zero_add]
  by_cases hc : len a = l
  · rw [ite_eq_left ⟨Nat.le_refl _, hc⟩, ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc h.2), ite_eq_right hc]

/-- The literal/length tree splits into literals, end-of-block, length codes. -/
theorem cntIn_lit (len : Nat → Nat) (l : Nat) :
    cntIn len 0 286 l = cntIn len 0 256 l + (if len 256 = l then 1 else 0) + cntIn len 257 286 l := by
  rw [cntIn_split len l 0 256 (by omega) 286 (by omega),
    cntIn_split len l 256 257 (by omega) 286 (by omega), cntIn_one]; omega

theorem wtIn_lit (F len : Nat → Nat) (l : Nat) :
    wtIn F len 0 286 l = wtIn F len 0 256 l + (if len 256 = l then F 256 else 0) + wtIn F len 257 286 l := by
  rw [wtIn_split F len l 0 256 (by omega) 286 (by omega),
    wtIn_split F len l 256 257 (by omega) 286 (by omega), wtIn_one]; omega

theorem rs_ite_true (f : Nat → Nat) (N : Nat) : rs (fun i => if 0 ≤ i then f i else 0) N = rs f N :=
  rs_congr (fun i _ => by simp)

/-! ## Kraft by length counts -/

theorem kraft_by_len {len : Nat → Nat} {N : Nat} (h11 : ∀ i < N, len i ≤ 11)
    (hkr : rs (fun i => if len i = 0 then 0 else 2 ^ (15 - len i)) N ≤ 2 ^ 15) :
    S11 (fun l => cntIn len 0 N l * 2 ^ (11 - l)) ≤ 2 ^ 11 := by
  have hr := regroup_cnt len (fun l => if l = 0 then 0 else 2 ^ (15 - l)) 0 (by simp) N
    (fun i hi _ => h11 i hi)
  rw [rs_ite_true] at hr
  have e : S11 (fun l => (if l = 0 then 0 else 2 ^ (15 - l)) * cntIn len 0 N l) =
      16 * S11 (fun l => cntIn len 0 N l * 2 ^ (11 - l)) := by
    simp only [S11]; simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte]; omega
  have : rs (fun i => (fun l => if l = 0 then 0 else 2 ^ (15 - l)) (len i)) N =
      rs (fun i => if len i = 0 then 0 else 2 ^ (15 - len i)) N := rfl
  omega

/-! ## Fields of `LPCons` for `vOf` -/

section Fields
variable {pblk : Machine.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

theorem f_kraftL (h11 : ∀ i < 286, lLen i ≤ 11)
    (hkr : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15) :
    S11 (fun l => ((vOf pblk litBuf n maxL maxD hdr lLen dLen).hA l +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB l +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).e l) * 2 ^ (11 - l)) ≤ 2 ^ 11 := by
  have hk := kraft_by_len h11 hkr
  rw [vOf_hA, vOf_hB, vOf_e]
  have e : ∀ l, cntIn lLen 0 286 l = cntIn lLen 0 256 l + (if lLen 256 = l then 1 else 0) +
      cntIn lLen 257 286 l := cntIn_lit lLen
  simp only [S11, e] at hk ⊢
  simp only [Nat.one_ne_zero, show (2:Nat) ≠ 0 by decide, show (3:Nat) ≠ 0 by decide,
    show (4:Nat) ≠ 0 by decide, show (5:Nat) ≠ 0 by decide, show (6:Nat) ≠ 0 by decide,
    show (7:Nat) ≠ 0 by decide, show (8:Nat) ≠ 0 by decide, show (9:Nat) ≠ 0 by decide,
    show (10:Nat) ≠ 0 by decide, show (11:Nat) ≠ 0 by decide, ↓reduceIte]
  generalize (2 : Nat) ^ (11 - 1) = p1 at hk ⊢
  generalize (2 : Nat) ^ (11 - 2) = p2 at hk ⊢
  generalize (2 : Nat) ^ (11 - 3) = p3 at hk ⊢
  generalize (2 : Nat) ^ (11 - 4) = p4 at hk ⊢
  generalize (2 : Nat) ^ (11 - 5) = p5 at hk ⊢
  generalize (2 : Nat) ^ (11 - 6) = p6 at hk ⊢
  generalize (2 : Nat) ^ (11 - 7) = p7 at hk ⊢
  generalize (2 : Nat) ^ (11 - 8) = p8 at hk ⊢
  generalize (2 : Nat) ^ (11 - 9) = p9 at hk ⊢
  generalize (2 : Nat) ^ (11 - 10) = p10 at hk ⊢
  generalize (2 : Nat) ^ (11 - 11) = p11 at hk ⊢
  simp only [Nat.add_mul] at hk ⊢
  omega

theorem f_kraftD (h11 : ∀ i < 30, dLen i ≤ 11)
    (hkr : rs (fun i => if dLen i = 0 then 0 else 2 ^ (15 - dLen i)) 30 ≤ 2 ^ 15) :
    S11 (fun l => (vOf pblk litBuf n maxL maxD hdr lLen dLen).hD l * 2 ^ (11 - l)) ≤ 2 ^ 11 := by
  rw [vOf_hD]; exact kraft_by_len h11 hkr

theorem f_sumA (h11 : ∀ i < 286, lLen i ≤ 11)
    (hact : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15) :
    S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).wA =
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).Lc := by
  have hr := regroup_wt (symLtreeFreq pblk litBuf n) lLen (fun _ => 1) 0 256
    (fun i hi _ => h11 i (by omega)) (fun i hi _ hF => by have := (hact i (by omega) hF).1; omega)
  simp only [Nat.mul_one, Nat.one_mul, rs_ite_true] at hr
  rw [vOf_wA, vOf_Lc]; exact hr.symm

theorem f_sumB (h11 : ∀ i < 286, lLen i ≤ 11)
    (hact : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768) :
    S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).wB =
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).M := by
  have hr := regroup_wt (symLtreeFreq pblk litBuf n) lLen (fun _ => 1) 257 286
    (fun i hi _ => h11 i hi) (fun i hi _ hF => by have := (hact i hi hF).1; omega)
  simp only [Nat.mul_one, Nat.one_mul] at hr
  obtain ⟨_, _, hm29, hd30⟩ := TreesHdrSmallPrefix.symFreq_counts pblk litBuf hdist n (Nat.le_refl _)
  have e1 : rs (fun i => if 257 ≤ i then symLtreeFreq pblk litBuf n i else 0) 286 =
      rs (fun c => symLtreeFreq pblk litBuf n (257 + c)) 29 := by
    rw [show (286 : Nat) = 257 + 29 by decide, rs_split]
    rw [rs_eq_zero (fun i hi => ite_eq_right (by omega)), Nat.zero_add]
    exact rs_congr (fun c _ => ite_eq_left (by omega))
  rw [vOf_wB, vOf_M, ← hr, e1, hm29, ← hd30]

theorem f_sumD (h11 : ∀ i < 30, dLen i ≤ 11)
    (hact : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15) :
    S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).wD =
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).M := by
  have hr := regroup_wt (symDtreeFreq pblk litBuf n) dLen (fun _ => 1) 0 30
    (fun i hi _ => h11 i hi) (fun i hi _ hF => by have := (hact i hi hF).1; omega)
  simp only [Nat.mul_one, Nat.one_mul, rs_ite_true] at hr
  rw [vOf_wD, vOf_M]; exact hr.symm

theorem f_nsum (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768) :
    (vOf pblk litBuf n maxL maxD hdr lLen dLen).Lc + (vOf pblk litBuf n maxL maxD hdr lLen dLen).M =
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).n := by
  obtain ⟨hl, _, _, hd⟩ := TreesHdrSmallPrefix.symFreq_counts pblk litBuf hdist n (Nat.le_refl _)
  have := TreesHdrSmallPrefix.lit_add_mat_eq pblk litBuf n
  rw [vOf_Lc, vOf_M, vOf_n]; omega

theorem f_eob (h1 : 1 ≤ lLen 256) (h11 : lLen 256 ≤ 11) :
    S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).e = 1 := by
  rw [vOf_e]
  have := S11_single (fun _ => 1) h1 h11
  simp only [Nat.one_mul] at this; exact this

theorem f_wub {F len : Nat → Nat} {lo N : Nat} (hF : ∀ i < N, F i ≤ 251) (l : Nat) :
    wtIn F len lo N l ≤ 251 * cntIn len lo N l := by
  unfold wtIn cntIn; rw [← rs_mul]
  exact rs_le (fun i hi => by split <;> simp [hF i hi])

theorem f_dep {len : Nat → Nat} {lo N D : Nat} (hD : ∀ i < N, len i ≤ D) :
    ∀ l, D < l → cntIn len lo N l = 0 := fun l hl =>
  rs_eq_zero (fun i hi => ite_eq_right (fun h => by have := hD i hi; omega))

end Fields

section Fields2
variable {pblk : Machine.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

theorem cnt_pos {len : Nat → Nat} {lo N i l : Nat} (hlo : lo ≤ i) (hi : i < N) (hl : len i = l) :
    1 ≤ cntIn len lo N l := by
  have := le_rs (F := fun i => if lo ≤ i ∧ len i = l then 1 else 0) hi
  simp only [hlo, hl, and_self, ↓reduceIte] at this; exact this

/-- `FibWeight` per region. -/
theorem f_fw {F len : Nat → Nat} {lo N M D j : Nat} (hNM : N ≤ M) (hfw : FibWeight F len M)
    (hD : ∀ i < N, len i ≤ D) (hj : j < M) (hjD : len j = D)
    (hFl : ∀ i < N, F i ≠ 0 → len i ≠ 0) :
    ∀ l, l ≤ D → fib (D - l + 1) * cntIn len lo N l ≤ wtIn F len lo N l + fib (D - l + 1) * dumIn F len lo N l := by
  intro l hl
  unfold cntIn wtIn dumIn
  rw [← rs_mul, ← rs_mul, ← rs_add]
  apply rs_le; intro i hi
  by_cases hc : lo ≤ i ∧ len i = l
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases hF0 : F i = 0
    · rw [ite_eq_left ⟨hc.1, hc.2, hF0⟩]; omega
    · rw [ite_eq_right (fun h => hF0 h.2.2)]
      have hl0 := hFl i hi hF0
      by_cases hlD : l = D
      · subst hlD; simp only [Nat.sub_self, Nat.zero_add, show fib 1 = 1 from rfl]; omega
      · have := hfw i (by omega) j hj (by omega) (by omega) (by have := hD i hi; omega)
        rw [hjD, hc.2] at this
        have : max (F i) 1 = F i := Nat.max_eq_left (by omega)
        omega
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]; omega

theorem f_maxL {j D : Nat} (hj : j < 286) (hjD : lLen j = D) (hj0 : lLen j ≠ 0) :
    1 ≤ (vOf pblk litBuf n maxL maxD hdr lLen dLen).hA D +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB D +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).e D := by
  rw [vOf_hA, vOf_hB, vOf_e]
  by_cases h1 : j < 256
  · have := cnt_pos (lo := 0) (N := 256) (Nat.zero_le j) h1 hjD; omega
  · by_cases h2 : j = 256
    · subst h2; simp only [hjD, ↓reduceIte]; omega
    · have := cnt_pos (lo := 257) (N := 286) (by omega) hj hjD
      simp only [show D ≠ 0 by omega, ↓reduceIte]; omega

theorem f_maxD {j : Nat} (hj : j < 30) (hjD : dLen j = max 1 (mx dLen 30)) :
    1 ≤ (vOf pblk litBuf n maxL maxD hdr lLen dLen).hD (max 1 (mx dLen 30)) := by
  rw [vOf_hD]; exact cnt_pos (Nat.zero_le j) hj hjD

theorem f_depE (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hfw : FibWeight (symLtreeFreq pblk litBuf n) lLen 286) (h256 : 1 ≤ lLen 256)
    {j D : Nat} (hj : j < 286) (hjD : lLen j = D) (hle : lLen 256 ≤ D) :
    ∀ l, (D < l ∨ 1 < fib (D - l + 1)) →
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).e l = 0 := by
  intro l hl
  rw [vOf_e]
  apply ite_eq_right; intro he
  have hF := (TreesHdrSmallPrefix.symFreq_counts pblk litBuf hdist n (Nat.le_refl _)).2.1
  rcases hl with hl | hl
  · omega
  · by_cases hlt : lLen 256 < lLen j
    · have := hfw 256 (by decide) j hj (by omega) (by omega) hlt
      rw [hF, hjD, he] at this; simp at this; omega
    · have : D - l + 1 = 1 := by omega
      rw [this] at hl; exact absurd hl (by decide)

theorem f_fibdepL (hfib : FibDepth (symLtreeFreq pblk litBuf n) lLen 286) {j D : Nat} (hj : j < 286)
    (hjD : lLen j = D) (h0 : lLen j ≠ 0) :
    fib (D + 2) ≤ (vOf pblk litBuf n maxL maxD hdr lLen dLen).n + 3 := by
  have := hfib j hj h0
  have hW := TreesNearOpt.symLtreeFreq_weight_le pblk litBuf n
  rw [vOf_n, ← hjD]; omega

theorem f_fibdepD (hfib : FibDepth (symDtreeFreq pblk litBuf n) dLen 30) {j : Nat} (hj : j < 30)
    (hjD : dLen j = mx dLen 30) :
    fib (max 1 (mx dLen 30) + 2) ≤ (vOf pblk litBuf n maxL maxD hdr lLen dLen).M + 2 := by
  rw [vOf_M]
  by_cases h0 : mx dLen 30 = 0
  · rw [h0]; simp only [show max 1 0 = 1 from rfl, show fib 3 = 2 from rfl]; omega
  · have := hfib j hj (by omega)
    rw [hjD] at this; rw [show max 1 (mx dLen 30) = mx dLen 30 by omega]; exact this

end Fields2

section Fields3
variable {pblk : Machine.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

/-- Per-length RLE coverage: symbol `l ≤ 15` is emitted at most as often as positions hold `l`. -/
theorem rle_cov_len {len : Nat → Nat} {maxCode : Nat} (hlen : ∀ i ≤ maxCode, len i ≤ 15)
    {l : Nat} (hl : l ≤ 15) :
    rleTotalFreq len maxCode l ≤ cntIn len 0 (maxCode + 1) l := by
  have h := rleTotalFreq_weighted_le (κ := fun s => if s = l then 1 else 0)
    (pot := fun v => if v = l then 1 else 0) hlen (by
      intro cur prev c1 minCnt hcur hmin3 hc11 hmin4
      unfold rleFlushBits
      by_cases hc : c1 < minCnt
      · simp only [hc, ↓reduceIte, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _
      · simp only [hc, ↓reduceIte]
        have h16 : (16 = l) = False := by simp; omega
        have h17 : (17 = l) = False := by simp; omega
        have h18 : (18 = l) = False := by simp; omega
        by_cases hcz : cur ≠ 0
        · simp only [hcz, ne_eq, not_false_eq_true, ↓reduceIte, h16]
          by_cases hp : (cur : Int) ≠ prev
          · simp only [hp, not_false_eq_true, ↓reduceIte]
            by_cases hcl : cur = l
            · simp only [hcl, ↓reduceIte]; omega
            · simp only [hcl, ↓reduceIte]; omega
          · simp only [hp, ↓reduceIte]; omega
        · have hc0 : cur = 0 := by omega
          simp only [hc0, ne_eq, not_true_eq_false, ↓reduceIte, h17, h18]
          split <;> omega)
  have e1 : rs (fun s => rleTotalFreq len maxCode s * (if s = l then 1 else 0)) 19 =
      rleTotalFreq len maxCode l := by
    rw [rs_congr (G := fun s => if s = l then rleTotalFreq len maxCode l else 0)
      (fun s _ => by by_cases h : s = l <;> simp [h]), rs_single, ite_eq_left (by omega)]
  have e2 : rs (fun i => if len i = l then 1 else 0) (maxCode + 1) = cntIn len 0 (maxCode + 1) l :=
    rs_congr (fun i _ => by simp)
  rw [e1] at h; rw [← e2]; exact h

theorem cntIn_mono_hi (len : Nat → Nat) (l : Nat) {a N : Nat} (h : a ≤ N) :
    cntIn len 0 a l ≤ cntIn len 0 N l := by
  rw [cntIn_split len l 0 a (Nat.zero_le _) N h]; omega

theorem f_covL (hl15 : ∀ i < 286, lLen i ≤ 15) (hmaxL : maxL ≤ 285) :
    ∀ l, (vOf pblk litBuf n maxL maxD hdr lLen dLen).qL l ≤
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).hA l +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB l +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).e l := by
  intro l
  rw [vOf_qL, vOf_hA, vOf_hB, vOf_e]
  simp only
  by_cases hl : 1 ≤ l ∧ l ≤ 15
  · rw [ite_eq_left hl, ite_eq_right (show ¬ l = 0 by omega)]
    have h1 := rle_cov_len (len := lLen) (maxCode := maxL) (fun i hi => hl15 i (by omega)) hl.2
    have h2 := cntIn_mono_hi lLen l (show maxL + 1 ≤ 286 by omega)
    rw [cntIn_lit] at h2; omega
  · rw [ite_eq_right hl]; omega

theorem f_covD (hd15 : ∀ i < 30, dLen i ≤ 15) (hmaxD : maxD ≤ 29) :
    ∀ l, (vOf pblk litBuf n maxL maxD hdr lLen dLen).qD l ≤
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).hD l := by
  intro l
  rw [vOf_qD, vOf_hD]
  simp only
  by_cases hl : l ≤ 15
  · rw [ite_eq_left hl]
    have h1 := rle_cov_len (len := dLen) (maxCode := maxD) (fun i hi => hd15 i (by omega)) hl
    have h2 := cntIn_mono_hi dLen l (show maxD + 1 ≤ 30 by omega)
    omega
  · rw [ite_eq_right hl]; omega

end Fields3

section Fields4
variable {pblk : Machine.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

theorem rs_19_split (f : Nat → Nat) :
    rs f 19 = f 0 + S11 f + (f 12 + f 13 + f 14 + f 15) + f 16 + f 17 + f 18 := by
  simp only [S11, rs_succ, rs_zero]; omega

theorem rs_mono_hi (F : Nat → Nat) {a b : Nat} (h : a ≤ b) : rs F a ≤ rs F b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rs_split]; omega

/-- Nonzero positions `≤ maxCode` are at most the length counts `1 … 11` over `[0, N)`. -/
theorem nz_le_S11 {len : Nat → Nat} {maxCode N : Nat} (hN : maxCode + 1 ≤ N)
    (h11 : ∀ i < N, len i ≤ 11) :
    rs (fun i => if len i = 0 then 0 else 1) (maxCode + 1) ≤ S11 (cntIn len 0 N) := by
  have hr := regroup_cnt len (fun l => if l = 0 then 0 else 1) 0 (by simp) N (fun i hi _ => h11 i hi)
  rw [rs_ite_true] at hr
  have hm := rs_mono_hi (fun i => if len i = 0 then 0 else 1) hN
  have e : S11 (fun l => (if l = 0 then 0 else 1) * cntIn len 0 N l) = S11 (cntIn len 0 N) := by
    simp only [S11]; simp
  have : rs (fun i => (fun l => if l = 0 then 0 else 1) (len i)) N =
      rs (fun i => if len i = 0 then 0 else 1) N := rfl
  omega

theorem f_covLnz (hl11 : ∀ i < 286, lLen i ≤ 11) (hmaxL : maxL ≤ 285) :
    S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).qL +
        3 * (vOf pblk litBuf n maxL maxD hdr lLen dLen).qL16 ≤
      S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).hA +
        S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB +
        S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).e := by
  have h := rle_cov_nonzero (lenFn := lLen) (maxCode := maxL) (fun i hi => by have := hl11 i (by omega); omega)
  rw [rs_19_split] at h
  have hn := nz_le_S11 (len := lLen) (maxCode := maxL) (N := 286) (by omega) hl11
  rw [vOf_qL, vOf_qL16, vOf_hA, vOf_hB, vOf_e]
  simp only [S11, cntIn_lit] at hn
  simp only [S11] at h ⊢
  simp only [Nat.one_ne_zero, show (2:Nat) ≠ 0 by decide, show (3:Nat) ≠ 0 by decide,
    show (4:Nat) ≠ 0 by decide, show (5:Nat) ≠ 0 by decide, show (6:Nat) ≠ 0 by decide,
    show (7:Nat) ≠ 0 by decide, show (8:Nat) ≠ 0 by decide, show (9:Nat) ≠ 0 by decide,
    show (10:Nat) ≠ 0 by decide, show (11:Nat) ≠ 0 by decide, ↓reduceIte] at h ⊢
  simp only [show (1 : Nat) ≤ 15 from by decide, show (2 : Nat) ≤ 15 from by decide,
    show (3 : Nat) ≤ 15 from by decide, show (4 : Nat) ≤ 15 from by decide,
    show (5 : Nat) ≤ 15 from by decide, show (6 : Nat) ≤ 15 from by decide,
    show (7 : Nat) ≤ 15 from by decide, show (8 : Nat) ≤ 15 from by decide,
    show (9 : Nat) ≤ 15 from by decide, show (10 : Nat) ≤ 15 from by decide,
    show (11 : Nat) ≤ 15 from by decide, ↓reduceIte, and_self, Nat.mul_one, Nat.reduceLeDiff,
    Nat.reduceEqDiff, and_false, and_true, Nat.mul_zero] at h ⊢
  omega

theorem f_covDnz (hd11 : ∀ i < 30, dLen i ≤ 11) (hmaxD : maxD ≤ 29) :
    S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).qD +
        3 * (vOf pblk litBuf n maxL maxD hdr lLen dLen).qD16 ≤
      S11 (vOf pblk litBuf n maxL maxD hdr lLen dLen).hD := by
  have h := rle_cov_nonzero (lenFn := dLen) (maxCode := maxD) (fun i hi => by have := hd11 i (by omega); omega)
  rw [rs_19_split] at h
  have hn := nz_le_S11 (len := dLen) (maxCode := maxD) (N := 30) (by omega) hd11
  rw [vOf_qD, vOf_qD16, vOf_hD]
  simp only [S11] at h hn ⊢
  simp only [↓reduceIte, and_self, Nat.mul_one, Nat.reduceLeDiff, Nat.reduceEqDiff,
    and_false, and_true, Nat.mul_zero] at h ⊢
  omega

end Fields4

section Fields5
variable {pblk : Machine.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

set_option maxRecDepth 100000 in
theorem stL_bounds : ∀ i < 286, staticLtreeLen i ≤ (if i < 256 then 9 else if i = 256 then 7 else 8) := by
  decide

theorem stL_sum (F : Nat → Nat) :
    rs (fun i => F i * staticLtreeLen i) 286 ≤
      9 * rs F 256 + 7 * F 256 + 8 * rs (fun c => F (257 + c)) 29 := by
  have h1 : rs (fun i => F i * staticLtreeLen i) 286 ≤
      rs (fun i => F i * (if i < 256 then 9 else if i = 256 then 7 else 8)) 286 :=
    rs_le (fun i hi => Nat.mul_le_mul_left _ (stL_bounds i hi))
  have e : rs (fun i => F i * (if i < 256 then 9 else if i = 256 then 7 else 8)) 286 =
      9 * rs F 256 + 7 * F 256 + 8 * rs (fun c => F (257 + c)) 29 := by
    rw [show (286 : Nat) = 256 + (1 + 29) by decide, rs_split, rs_split]
    have e1 : rs (fun i => F i * (if i < 256 then 9 else if i = 256 then 7 else 8)) 256 = 9 * rs F 256 := by
      rw [← rs_mul]; exact rs_congr (fun i hi => by rw [ite_eq_left hi, Nat.mul_comm])
    have e2 : rs (fun i => F (256 + i) * (if 256 + i < 256 then 9 else if 256 + i = 256 then 7 else 8)) 1 =
        7 * F 256 := by simp [rs_succ, Nat.mul_comm]
    have e3 : rs (fun i => F (256 + (1 + i)) *
        (if 256 + (1 + i) < 256 then 9 else if 256 + (1 + i) = 256 then 7 else 8)) 29 =
        8 * rs (fun c => F (257 + c)) 29 := by
      rw [← rs_mul]; exact rs_congr (fun c _ => by
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.mul_comm, show 256 + (1 + c) = 257 + c by omega])
    rw [e1, e2, e3]; omega
  omega

theorem f_hopt (hl11 : ∀ i < 286, lLen i ≤ 11) (hd11 : ∀ i < 30, dLen i ≤ 11)
    (hl_act : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ lLen i ∧ lLen i ≤ 15)
    (hd_act : ∀ i < 30, symDtreeFreq pblk litBuf n i ≠ 0 → 1 ≤ dLen i ∧ dLen i ≤ 15)
    (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hopt : hdr + symCumBits lLen dLen pblk litBuf n + lLen 256 <
      symCumBits staticLtreeLen staticDtreeLen pblk litBuf n + staticLtreeLen 256) :
    (vOf pblk litBuf n maxL maxD hdr lLen dLen).H + 1 +
        S11 (fun l => l * ((vOf pblk litBuf n maxL maxD hdr lLen dLen).wA l +
          (vOf pblk litBuf n maxL maxD hdr lLen dLen).wB l +
          (vOf pblk litBuf n maxL maxD hdr lLen dLen).wD l +
          (vOf pblk litBuf n maxL maxD hdr lLen dLen).e l)) ≤
      S11 (fun l => 9 * (vOf pblk litBuf n maxL maxD hdr lLen dLen).wA l +
        8 * (vOf pblk litBuf n maxL maxD hdr lLen dLen).wB l +
        5 * (vOf pblk litBuf n maxL maxD hdr lLen dLen).wD l +
        7 * (vOf pblk litBuf n maxL maxD hdr lLen dLen).e l) := by
  have hf := hopt_freq hdist hopt
  obtain ⟨hcL, hF256, hcM, hcD⟩ := TreesHdrSmallPrefix.symFreq_counts pblk litBuf hdist n (Nat.le_refl _)
  have hl256 := (hl_act 256 (by decide) (by omega)).1
  have rL := regroup_wt (symLtreeFreq pblk litBuf n) lLen (fun l => l) 0 286
    (fun i hi _ => hl11 i hi) (fun i hi _ hF => by have := (hl_act i hi hF).1; omega)
  have rD := regroup_wt (symDtreeFreq pblk litBuf n) dLen (fun l => l) 0 30
    (fun i hi _ => hd11 i hi) (fun i hi _ hF => by have := (hd_act i hi hF).1; omega)
  rw [rs_ite_true] at rL rD
  have hst := stL_sum (symLtreeFreq pblk litBuf n)
  have hsD : rs (fun i => symDtreeFreq pblk litBuf n i * 5) 30 = 5 * rs (symDtreeFreq pblk litBuf n) 30 := by
    rw [← rs_mul]; exact rs_congr (fun i _ => Nat.mul_comm _ _)
  have sA := f_sumA (pblk := pblk) (litBuf := litBuf) (n := n) (maxL := maxL) (maxD := maxD) (hdr := hdr)
    (lLen := lLen) (dLen := dLen) hl11 hl_act
  have sB := f_sumB (pblk := pblk) (litBuf := litBuf) (n := n) (maxL := maxL) (maxD := maxD) (hdr := hdr)
    (lLen := lLen) (dLen := dLen) hl11 hl_act hdist
  have sD := f_sumD (pblk := pblk) (litBuf := litBuf) (n := n) (maxL := maxL) (maxD := maxD) (hdr := hdr)
    (lLen := lLen) (dLen := dLen) hd11 hd_act
  rw [vOf_wA, vOf_Lc] at sA; rw [vOf_wB, vOf_M] at sB; rw [vOf_wD, vOf_M] at sD
  rw [vOf_H, vOf_wA, vOf_wB, vOf_wD, vOf_e]
  have he : ∀ l, wtIn (symLtreeFreq pblk litBuf n) lLen 0 286 l =
      wtIn (symLtreeFreq pblk litBuf n) lLen 0 256 l + (if lLen 256 = l then 1 else 0) +
        wtIn (symLtreeFreq pblk litBuf n) lLen 257 286 l := fun l => by
    rw [wtIn_lit, hF256]
  have heob := S11_single (fun _ => 1) hl256 (hl11 256 (by decide))
  simp only [Nat.one_mul] at heob
  have hdyn : rs (fun i => symLtreeFreq pblk litBuf n i * lLen i) 286 =
      S11 (fun l => l * wtIn (symLtreeFreq pblk litBuf n) lLen 0 286 l) := rL
  rw [hdyn] at hf
  have hdynD : rs (fun i => symDtreeFreq pblk litBuf n i * dLen i) 30 =
      S11 (fun l => l * wtIn (symDtreeFreq pblk litBuf n) dLen 0 30 l) := rD
  rw [hdynD] at hf
  simp only [S11, he] at hf sA sB sD heob ⊢
  omega

end Fields5

section Fields6
variable {pblk : Machine.Block} {litBuf n maxL maxD : Nat} {lLen dLen : Nat → Nat}

theorem rleRun_freq_mono (len : Nat → Nat) (maxCode s : Nat) :
    ∀ a b, a ≤ b → (rleRun len maxCode a).2 s ≤ (rleRun len maxCode b).2 s
  | a, 0, h => by have : a = 0 := by omega
                  subst this; exact Nat.le_refl _
  | a, b + 1, h => by
    by_cases hab : a = b + 1
    · subst hab; exact Nat.le_refl _
    · have := rleRun_freq_mono len maxCode s a b (by omega)
      simp only [rleRun, rleStep]
      split <;> simp only <;> omega

theorem rleA_le (len : Nat → Nat) {maxL : Nat} (h : 255 ≤ maxL) (s : Nat) :
    rleA len maxL s ≤ rleTotalFreq len maxL s := by
  unfold rleA rleTotalFreq; exact rleRun_freq_mono len maxL s 256 (maxL + 1) (by omega)

theorem rle_zero_hi {len : Nat → Nat} {maxCode : Nat} (hlen : ∀ i ≤ maxCode, len i ≤ 11)
    {s : Nat} (hs1 : 12 ≤ s) (hs2 : s ≤ 15) : rleTotalFreq len maxCode s = 0 := by
  have h := rle_cov_len (len := len) (maxCode := maxCode) (fun i hi => by have := hlen i hi; omega) hs2
  have : cntIn len 0 (maxCode + 1) s = 0 :=
    rs_eq_zero (fun i hi => ite_eq_right (fun h => by have := hlen i (by omega); omega))
  omega

theorem pt_mul (p q c : Nat) : 2 * (p * (q + c)) + p = (2 * (q + c) + 1) * p := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 * (q + c)) p, Nat.mul_left_comm]

theorem xbl_vals : extraBlbitsNat 0 = 0 ∧ extraBlbitsNat 1 = 0 ∧ extraBlbitsNat 2 = 0 ∧
    extraBlbitsNat 3 = 0 ∧ extraBlbitsNat 4 = 0 ∧ extraBlbitsNat 5 = 0 ∧ extraBlbitsNat 6 = 0 ∧
    extraBlbitsNat 7 = 0 ∧ extraBlbitsNat 8 = 0 ∧ extraBlbitsNat 9 = 0 ∧ extraBlbitsNat 10 = 0 ∧
    extraBlbitsNat 11 = 0 ∧ extraBlbitsNat 16 = 2 ∧ extraBlbitsNat 17 = 3 ∧ extraBlbitsNat 18 = 7 := by
  decide

theorem f_hdr {blLen : Nat → Nat} {blcodes : Nat} (hbc : blcodes ≤ 19) (hmaxL1 : 256 ≤ maxL)
    (hl11 : ∀ i < 286, lLen i ≤ 11) (hd11 : ∀ i < 30, dLen i ≤ 11)
    (hmaxL : maxL ≤ 285) (hmaxD : maxD ≤ 29)
    (hbl : BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD) :
    ∀ a : Nat → Nat, (∀ b < 19, 1 ≤ a b ∧ a b ≤ 16) → rs (fun b => 2 ^ (16 - a b)) 19 ≤ 2 ^ 16 →
      2 * (vOf pblk litBuf n maxL maxD
        (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) lLen dLen).H ≤
      142 + altCost a (vOf pblk litBuf n maxL maxD
        (14 + 3 * blcodes + rleTotalBits lLen maxL blLen + rleTotalBits dLen maxD blLen) lLen dLen) := by
  intro a halt hkr
  have hl : ∀ i ≤ maxL, lLen i ≤ 15 := fun i hi => by have := hl11 i (by omega); omega
  have hd : ∀ i ≤ maxD, dLen i ≤ 15 := fun i hi => by have := hd11 i (by omega); omega
  have h1 := hdr_le_alt hl hd hbl a halt hkr
  have e : 2 * rs (fun b => blFreq lLen dLen maxL maxD b * (a b + extraBlbitsNat b)) 19 +
      1 * rs (blFreq lLen dLen maxL maxD) 19 =
      rs (fun b => (2 * (a b + extraBlbitsNat b) + 1) * blFreq lLen dLen maxL maxD b) 19 := by
    rw [Nat.one_mul, ← rs_mul, ← rs_add]; exact rs_congr (fun b _ => pt_mul _ _ _)
  rw [e, rs_19_split] at h1
  have hL := fun s (h1 : 12 ≤ s) (h2 : s ≤ 15) =>
    rle_zero_hi (len := lLen) (maxCode := maxL) (fun i hi => hl11 i (by omega)) h1 h2
  have hD := fun s (h1 : 12 ≤ s) (h2 : s ≤ 15) =>
    rle_zero_hi (len := dLen) (maxCode := maxD) (fun i hi => hd11 i (by omega)) h1 h2
  have hA0 := rleA_le lLen (maxL := maxL) (by omega) 0
  have hA17 := rleA_le lLen (maxL := maxL) (by omega) 17
  have hA18 := rleA_le lLen (maxL := maxL) (by omega) 18
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x16, x17, x18⟩ := xbl_vals
  unfold altCost
  rw [vOf_H, vOf_qL, vOf_qD, vOf_qL16, vOf_qD16, vOf_z0A, vOf_z0B, vOf_z0D, vOf_z17A, vOf_z17B,
    vOf_z17D, vOf_z18A, vOf_z18B, vOf_z18D]
  rw [show rleA lLen maxL 0 + (rleTotalFreq lLen maxL 0 - rleA lLen maxL 0) = rleTotalFreq lLen maxL 0 by omega,
    show rleA lLen maxL 17 + (rleTotalFreq lLen maxL 17 - rleA lLen maxL 17) = rleTotalFreq lLen maxL 17 by omega,
    show rleA lLen maxL 18 + (rleTotalFreq lLen maxL 18 - rleA lLen maxL 18) = rleTotalFreq lLen maxL 18 by omega]
  simp only [S11, blFreq, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x16, x17, x18,
    hL 12 (by decide) (by decide), hL 13 (by decide) (by decide), hL 14 (by decide) (by decide),
    hL 15 (by decide) (by decide), hD 12 (by decide) (by decide), hD 13 (by decide) (by decide),
    hD 14 (by decide) (by decide), hD 15 (by decide) (by decide), Nat.add_zero, Nat.mul_zero,
    Nat.reduceLeDiff, and_self, ↓reduceIte] at h1 ⊢
  omega

end Fields6

section Fields7
variable {pblk : Machine.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

theorem f_fwB {D j : Nat} (hfw : FibWeight (symLtreeFreq pblk litBuf n) lLen 286)
    (hD : ∀ i < 286, lLen i ≤ D) (hj : j < 286) (hjD : lLen j = D)
    (hFl : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → lLen i ≠ 0)
    (hdum : DummyOnly (symLtreeFreq pblk litBuf n) lLen 286) :
    ∀ l, l ≤ D → fib (D - l + 1) * (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB l ≤
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).wB l := by
  intro l hl
  rw [vOf_hB, vOf_wB]
  by_cases hl0 : l = 0
  · subst hl0; simp only [↓reduceIte, Nat.mul_zero]; exact Nat.zero_le _
  · simp only [hl0, ↓reduceIte]
    have h1 := f_fw (lo := 257) (Nat.le_refl 286) hfw hD hj hjD hFl l hl
    have h2 : dumIn (symLtreeFreq pblk litBuf n) lLen 257 286 l = 0 :=
      rs_eq_zero (fun i hi => ite_eq_right (fun h => by
        have := hdum i hi h.2.2 (by rw [h.2.1]; exact hl0); omega))
    rw [h2, Nat.mul_zero, Nat.add_zero] at h1; omega

theorem f_wubB (hFL : ∀ i < 286, symLtreeFreq pblk litBuf n i ≤ 251)
    (hFl : ∀ i < 286, symLtreeFreq pblk litBuf n i ≠ 0 → lLen i ≠ 0) :
    ∀ l, (vOf pblk litBuf n maxL maxD hdr lLen dLen).wB l ≤
      251 * (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB l := by
  intro l
  rw [vOf_wB, vOf_hB]
  by_cases hl0 : l = 0
  · subst hl0
    simp only [↓reduceIte, Nat.mul_zero]
    apply Nat.le_of_eq
    exact rs_eq_zero (fun i hi => by
      by_cases hc : 257 ≤ i ∧ lLen i = 0
      · rw [ite_eq_left hc]
        exact Classical.byContradiction fun hF => hFl i hi hF hc.2
      · rw [ite_eq_right hc])
  · simp only [hl0, ↓reduceIte]; exact f_wub hFL l

theorem f_depB {D : Nat} (hD : ∀ i < 286, lLen i ≤ D) :
    ∀ l, D < l → (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB l = 0 := by
  intro l hl
  rw [vOf_hB]
  simp only [show l ≠ 0 by omega, ↓reduceIte]
  exact f_dep hD l hl

end Fields7

end Zlib.Proof.HdrSmall
