import Zlib.Proof.Math.Trees

/-!
# Small-buffer dynamic header bound: pure building blocks (`Zlib.Proof.Math.HdrSmall`)

Pure lemmas toward the `send_all_trees` header bound for `litBuf ∈ {128, 256}`
(`HdrSmallObl`, `Zlib/Proof/TreesFlushBlockFrame.lean`).

* `shLen`, `shLen_spec`, `shLen_kraft`: an adaptive (Shannon-type) comparison code. For target
  weights `q` with `Σ q ≤ Q`, symbol `s` gets the least `k` with `Q < q s * 2 ^ k` (or `16` when
  `q s = 0`); these lengths satisfy the scale-`2 ^ 16` Kraft inequality over all `N` symbols
  (unused ones at length `16`) as long as `N * (Q + 1) ≤ 2 ^ 16`. This is the shape of the
  comparison codes accepted by the near-optimality conjuncts of `BuildTreePost`.
* `kraft_tangent`, `kraft_tangent_sum`: the integer tangent bound `t + 1 ≤ ℓ + 2 ^ (t - ℓ)`,
  summed under Kraft: `(t + 1) * #{ℓ i ≠ 0} ≤ Σ ℓ i + 2 ^ t` (data-cost lower bound).
-/

namespace Zlib.Proof.Math.HdrSmall

open Zlib.Proof.Math.Trees

/-! ## 1. Adaptive comparison code -/

/-- Shannon-type length of a symbol of target weight `f` against total `Q`. -/
def shLen (Q f : Nat) : Nat := if f = 0 then 16 else Nat.log2 (Q / f) + 1

theorem shLen_zero (Q : Nat) : shLen Q 0 = 16 := by simp [shLen]

/-- For `0 < f ≤ Q < 2 ^ 16`: `1 ≤ shLen ≤ 16`, `f * 2 ^ (shLen - 1) ≤ Q < f * 2 ^ shLen`. -/
theorem shLen_spec {Q f : Nat} (hf : f ≠ 0) (hfQ : f ≤ Q) (hQ : Q < 2 ^ 16) :
    1 ≤ shLen Q f ∧ shLen Q f ≤ 16 ∧
      f * 2 ^ (shLen Q f - 1) ≤ Q ∧ Q < f * 2 ^ shLen Q f := by
  have hfp : 0 < f := Nat.pos_of_ne_zero hf
  have hq1 : 1 ≤ Q / f := (Nat.le_div_iff_mul_le hfp).2 (by omega)
  have hqQ : Q / f ≤ Q := Nat.div_le_self Q f
  have hq0 : Q / f ≠ 0 := by omega
  simp only [shLen, hf, ↓reduceIte, Nat.add_sub_cancel]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have := (Nat.log2_lt hq0 (k := 16)).2 (by omega); omega
  · have h1 := Nat.log2_self_le hq0
    have h2 : f * (Q / f) ≤ Q := Nat.mul_div_le Q f
    exact Nat.le_trans (Nat.mul_le_mul_left f h1) h2
  · have h1 : Q / f < 2 ^ ((Q / f).log2 + 1) := Nat.lt_log2_self
    have h2 : Q < f * (Q / f + 1) := by
      have := Nat.div_add_mod Q f
      have := Nat.mod_lt Q hfp
      rw [Nat.mul_add, Nat.mul_one]; omega
    exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left f h1)

theorem shLen_le_16 {Q f : Nat} (hfQ : f ≤ Q) (hQ : Q < 2 ^ 16) : shLen Q f ≤ 16 := by
  by_cases hf : f = 0
  · subst hf; simp [shLen]
  · exact (shLen_spec hf hfQ hQ).2.1

theorem shLen_pos {Q f : Nat} : 1 ≤ shLen Q f := by
  unfold shLen; split <;> omega

/-- Per-symbol Kraft term: `(Q + 1) * 2 ^ (16 - shLen Q f) ≤ f * 2 ^ 16 + [f = 0] * (Q + 1)`. -/
theorem shLen_term {Q f : Nat} (hfQ : f ≤ Q) (hQ : Q < 2 ^ 16) :
    (Q + 1) * 2 ^ (16 - shLen Q f) ≤ f * 2 ^ 16 + (if f = 0 then Q + 1 else 0) := by
  by_cases hf : f = 0
  · subst hf; simp [shLen]
  · obtain ⟨_, h16, _, hlt⟩ := shLen_spec hf hfQ hQ
    simp only [hf, ↓reduceIte, Nat.add_zero]
    have hpow : 2 ^ shLen Q f * 2 ^ (16 - shLen Q f) = 2 ^ 16 := by
      rw [← Nat.pow_add]; congr 1; omega
    have : (Q + 1) * 2 ^ (16 - shLen Q f) ≤ (f * 2 ^ shLen Q f) * 2 ^ (16 - shLen Q f) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.mul_assoc, hpow] at this; exact this

theorem rs_ite_zero_le (q : Nat → Nat) (c : Nat) :
    ∀ N, rs (fun s => if q s = 0 then c else 0) N ≤ c * N
  | 0 => by simp
  | N + 1 => by
    rw [rs_succ, Nat.mul_succ]
    have := rs_ite_zero_le q c N
    split <;> omega

/-- **Kraft inequality of the adaptive code** (scale `2 ^ 16`, all `N` symbols). -/
theorem shLen_kraft {q : Nat → Nat} {N Q : Nat} (hsum : rs q N ≤ Q)
    (hNQ : N * (Q + 1) ≤ 2 ^ 16) :
    rs (fun s => 2 ^ (16 - shLen Q (q s))) N ≤ 2 ^ 16 := by
  rcases N with _ | N
  · simp
  have hQ : Q < 2 ^ 16 := by
    have : Q + 1 ≤ (N + 1) * (Q + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hle : ∀ s < N + 1, q s ≤ Q := fun s hs => Nat.le_trans (le_rs hs) hsum
  have hterm : rs (fun s => (Q + 1) * 2 ^ (16 - shLen Q (q s))) (N + 1) ≤
      rs (fun s => q s * 2 ^ 16 + (if q s = 0 then Q + 1 else 0)) (N + 1) :=
    rs_le (fun s hs => shLen_term (hle s hs) hQ)
  rw [rs_mul, rs_add] at hterm
  have h1 : rs (fun s => q s * 2 ^ 16) (N + 1) = 2 ^ 16 * rs q (N + 1) := by
    rw [← rs_mul]; exact rs_congr (fun _ _ => Nat.mul_comm _ _)
  have h2 := rs_ite_zero_le q (Q + 1) (N + 1)
  rw [h1] at hterm
  have h3 : 2 ^ 16 * rs q (N + 1) ≤ 2 ^ 16 * Q := Nat.mul_le_mul_left _ hsum
  have h4 : (Q + 1) * rs (fun s => 2 ^ (16 - shLen Q (q s))) (N + 1) ≤ (Q + 1) * 2 ^ 16 := by
    have : (Q + 1) * (N + 1) = (N + 1) * (Q + 1) := Nat.mul_comm _ _
    have : (Q + 1) * 2 ^ 16 = 2 ^ 16 * Q + 2 ^ 16 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-! ## 2. Kraft tangent lower bound -/

theorem succ_le_two_pow (j : Nat) : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self

/-- `2 ^ 15 * (t + 1) ≤ 2 ^ 15 * ℓ + 2 ^ t * 2 ^ (15 - ℓ)` for `ℓ ≤ 15`. -/
theorem kraft_tangent {l t : Nat} (hl : l ≤ 15) :
    2 ^ 15 * (t + 1) ≤ 2 ^ 15 * l + 2 ^ t * 2 ^ (15 - l) := by
  by_cases hlt : t + 1 ≤ l
  · have := Nat.mul_le_mul_left (2 ^ 15) hlt; omega
  · have e : 2 ^ t * 2 ^ (15 - l) = 2 ^ 15 * 2 ^ (t - l) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have := succ_le_two_pow (t - l); omega

/-- Summed tangent bound: if the nonzero `len i ≤ 15` (`i < N`) satisfy Kraft at scale `2 ^ 15`,
then `(t + 1) * #{len i ≠ 0} ≤ Σ len i + 2 ^ t`. -/
theorem kraft_tangent_sum {len : Nat → Nat} {N : Nat} (t : Nat) (h15 : ∀ i < N, len i ≤ 15)
    (hkr : rs (fun i => if len i = 0 then 0 else 2 ^ (15 - len i)) N ≤ 2 ^ 15) :
    (t + 1) * rs (fun i => if len i = 0 then 0 else 1) N ≤ rs len N + 2 ^ t := by
  have hpt : ∀ i < N, 2 ^ 15 * ((t + 1) * (if len i = 0 then 0 else 1)) ≤
      2 ^ 15 * len i + 2 ^ t * (if len i = 0 then 0 else 2 ^ (15 - len i)) := by
    intro i hi
    by_cases h0 : len i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Nat.mul_one]; exact kraft_tangent (h15 i hi)
  have hs := rs_le hpt
  rw [rs_add, rs_mul, rs_mul, rs_mul, rs_mul] at hs
  have hk := Nat.mul_le_mul_left (2 ^ t) hkr
  have e : 2 ^ t * 2 ^ 15 = 2 ^ 15 * 2 ^ t := Nat.mul_comm _ _
  have h2 : 2 ^ 15 * ((t + 1) * rs (fun i => if len i = 0 then 0 else 1) N) ≤
      2 ^ 15 * (rs len N + 2 ^ t) := by rw [Nat.mul_add]; omega
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

end Zlib.Proof.Math.HdrSmall
