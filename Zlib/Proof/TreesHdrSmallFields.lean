import Zlib.Proof.TreesHdrSmallVOf

/-!
# Fields of `LPCons` for the block quantities `vOf` (`Zlib.Proof.TreesHdrSmallFields`)

Regrouping of per-symbol sums by length (`regroup_cnt`, `regroup_wt`) and the `LPCons` fields
that follow from them and from the named tree facts.
-/

namespace Zlib.Proof.HdrSmall

open C99 C99.Sem C99.Proof Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesScan Zlib.Proof.TreesSend Zlib.Proof.TreesHdrSmall
  Zlib.Proof.TreesHdrSmallFinal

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
variable {pblk : C99.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

theorem f_kraftL (h11 : ∀ i < 286, lLen i ≤ 11)
    (hkr : rs (fun i => if lLen i = 0 then 0 else 2 ^ (15 - lLen i)) 286 ≤ 2 ^ 15) :
    S11 (fun l => ((vOf pblk litBuf n maxL maxD hdr lLen dLen).hA l +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB l +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).e l) * 2 ^ (11 - l)) ≤ 2 ^ 11 := by
  have hk := kraft_by_len h11 hkr
  rw [vOf_hA, vOf_hB, vOf_e]
  have e : (fun l => (cntIn lLen 0 256 l + cntIn lLen 257 286 l + (if lLen 256 = l then 1 else 0)) *
      2 ^ (11 - l)) = fun l => cntIn lLen 0 286 l * 2 ^ (11 - l) :=
    funext (fun l => by rw [cntIn_lit]; congr 1; omega)
  rw [e]; exact hk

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
variable {pblk : C99.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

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

theorem f_maxL {j : Nat} (hj : j < 286) (hjD : lLen j = mx lLen 286) :
    1 ≤ (vOf pblk litBuf n maxL maxD hdr lLen dLen).hA (mx lLen 286) +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).hB (mx lLen 286) +
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).e (mx lLen 286) := by
  rw [vOf_hA, vOf_hB, vOf_e]
  by_cases h1 : j < 256
  · have := cnt_pos (lo := 0) (N := 256) (Nat.zero_le j) h1 hjD; omega
  · by_cases h2 : j = 256
    · subst h2; simp only [hjD, ↓reduceIte]; omega
    · have := cnt_pos (lo := 257) (N := 286) (by omega) hj hjD; omega

theorem f_maxD {j : Nat} (hj : j < 30) (hjD : dLen j = max 1 (mx dLen 30)) :
    1 ≤ (vOf pblk litBuf n maxL maxD hdr lLen dLen).hD (max 1 (mx dLen 30)) := by
  rw [vOf_hD]; exact cnt_pos (Nat.zero_le j) hj hjD

theorem f_depE (hdist : ∀ j < n, symDistAt pblk litBuf j ≤ 32768)
    (hfw : FibWeight (symLtreeFreq pblk litBuf n) lLen 286) (h256 : 1 ≤ lLen 256)
    {j : Nat} (hj : j < 286) (hjD : lLen j = mx lLen 286) :
    ∀ l, (mx lLen 286 < l ∨ 1 < fib (mx lLen 286 - l + 1)) →
      (vOf pblk litBuf n maxL maxD hdr lLen dLen).e l = 0 := by
  intro l hl
  rw [vOf_e]
  apply ite_eq_right; intro he
  have hle := le_mx lLen 286 256 (by decide)
  have hF := (TreesHdrSmallPrefix.symFreq_counts pblk litBuf hdist n (Nat.le_refl _)).2.1
  rcases hl with hl | hl
  · omega
  · by_cases hlt : lLen 256 < lLen j
    · have := hfw 256 (by decide) j hj (by omega) (by omega) hlt
      rw [hF, hjD, he] at this; simp at this; omega
    · have : mx lLen 286 - l + 1 = 1 := by omega
      rw [this] at hl; exact absurd hl (by decide)

theorem f_fibdepL (hfib : FibDepth (symLtreeFreq pblk litBuf n) lLen 286) {j : Nat} (hj : j < 286)
    (hjD : lLen j = mx lLen 286) (h0 : lLen j ≠ 0) :
    fib (mx lLen 286 + 2) ≤ (vOf pblk litBuf n maxL maxD hdr lLen dLen).n + 3 := by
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
variable {pblk : C99.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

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
  by_cases hl : l ≤ 15
  · rw [ite_eq_left hl]
    have h1 := rle_cov_len (len := lLen) (maxCode := maxL) (fun i hi => hl15 i (by omega)) hl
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
variable {pblk : C99.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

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
variable {pblk : C99.Block} {litBuf n maxL maxD hdr : Nat} {lLen dLen : Nat → Nat}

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

end Zlib.Proof.HdrSmall
