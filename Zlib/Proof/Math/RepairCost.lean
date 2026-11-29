import Zlib.Proof.Math.HuffmanOpt

/-!
# Cost of `gen_bitlen`'s length limit (`Zlib.Proof.Math.RepairCost`)

Pure facts toward bounding how much the 15-bit length limit of `gen_bitlen` (clamp, overflow
repair loop `repairIter`, frequency-ordered reassignment) can cost relative to the unconstrained
Huffman depths, for the `litBuf > 2582` branch of `DynTreeNearOpt` (`Zlib/Proof/TreesSend.lean`).

- `prefix_arith`: the final arithmetic step of `dyn_compress_prefix_safe` with separate gaps
  `gL`, `gD` for the two trees; it goes through iff-style whenever `gL + gD + 2302 ≤ 6 * litBuf`
  (using the 2283-bit header bound), so `gL = gD = 2 * litBuf` is tolerated for `litBuf ≥ 1151`.
- `cost_clamp_le`: clamping lengths to `L` never increases the cost.
- `cum`, `repairStep_cum`: one repair iteration at level `b = deepest c (L - 1)` lowers the
  cumulative count `#{len ≤ t}` by one at `t = b`, raises it by one for `b < t < L`, and leaves it
  unchanged for `t < b`.
- `scost`, `repairStep_scost`, `repairIter_scost`: the frequency-ordered assignment cost of a
  count vector rises by at most one weight per repair step (`repairCharge`).
- `cost_eq_scost`, `limited_cost_le`: for monotone (sorted) depth assignments,
  `cost z ≤ cost h + repairCharge` (final lengths `z` vs. unclamped depths `h`).
- `repairCharge_eq_walk`: the step-`k` charge is `w (T_k - 1)` where `T_k = #{len ≤ L - 1}`
  moves by `-1` (step at level `L - 1`) or `+1` (step below).
- `nearOpt_of_limited`: `cost len ≤ cost huff + g` on the used symbols gives the
  `DynTreeNearOpt` conjunct with gap `g` (via `huffLen_opt`).
-/

namespace Zlib.Proof.Math.RepairCost

open Zlib.Proof.Math.Trees
open Zlib.Proof.Math.HuffmanOpt

/-! ## 1. Downstream tolerance -/

/-- Final step of `dyn_compress_prefix_safe` (`geometric_pref_bound` form) with gaps `gL`, `gD`.
`H` is the tree header (`≤ 14 + 3 * 19 + 7 * 286 + 7 * 30 = 2283`). -/
theorem prefix_arith {litBuf n k bv0 H cb Lk Mk Ln Mn gL gD : Nat}
    (hn : n ≤ litBuf - 1) (hk : k < n) (hbv0 : bv0 ≤ 16) (hH : H ≤ 2283)
    (hLMk : Lk + Mk = k) (hLMn : Ln + Mn = n) (hLle : Lk ≤ Ln) (hMle : Mk ≤ Mn)
    (hcum : cb ≤ 11 * Lk + 26 * Mk + 2 * (Ln - Lk) + 2 * (Mn - Mk) + 1 + gL + gD)
    (hgap : gL + gD + 2302 ≤ 6 * litBuf) :
    bv0 + 3 + H + cb < 8 * (litBuf + 3 * k) := by
  omega

/-- The proposed gap `2 * litBuf` per tree is tolerated by `prefix_arith` once `litBuf ≥ 1151`
(in particular for `litBuf > 2582`). -/
theorem two_litBuf_tolerated {litBuf : Nat} (h : 1151 ≤ litBuf) :
    2 * litBuf + 2 * litBuf + 2302 ≤ 6 * litBuf := by
  omega

/-! ## 2. Clamping -/

theorem cost_clamp_le (w h : Nat → Nat) (L m : Nat) :
    cost w (fun i => min (h i) L) m ≤ cost w h m :=
  rs_le (fun _ _ => Nat.mul_le_mul_left _ (Nat.min_le_left _ _))

/-! ## 3. Cumulative counts under one repair step -/

/-- `cum c t = #{codes of length ≤ t}` for a `bl_count` vector `c`. -/
def cum (c : Nat → Nat) (t : Nat) : Nat := rs c (t + 1)

theorem rs_ind_le (k n : Nat) : rs (fun x => ind (x = k)) n = if k < n then 1 else 0 := by
  by_cases h : k < n
  · rw [ite_eq_left h]; exact rs_ind_eq k n h
  · rw [ite_eq_right h]
    exact rs_eq_zero (fun x hx => by unfold ind; rw [ite_eq_right (by omega)])

theorem repairStep_cum (c : Nat → Nat) (L : Nat) (hL : 1 ≤ L)
    (hcb : 1 ≤ c (deepest c (L - 1))) (hcL : 1 ≤ c L) (t : Nat) (ht : t < L) :
    cum (repairStep L c) t + (if deepest c (L - 1) ≤ t then 1 else 0) =
      cum c t + (if deepest c (L - 1) + 1 ≤ t then 2 else 0) := by
  have hrel := repairStep_rel c L hL hcb hcL
  dsimp only at hrel
  have e := rs_congr (n := t + 1)
    (F := fun x => repairStep L c x + ind (x = deepest c (L - 1)) + ind (x = L))
    (G := fun x => c x + 2 * ind (x = deepest c (L - 1) + 1)) (fun x _ => hrel x)
  rw [rs_add, rs_add, rs_add, rs_mul, rs_ind_le, rs_ind_le, rs_ind_le] at e
  rw [ite_eq_right (show ¬ L < t + 1 by omega), Nat.add_zero] at e
  unfold cum
  split <;> split <;> split at e <;> split at e <;> omega

/-! ## 4. Sorted-assignment cost of a count vector -/

theorem rs_mono_n (F : Nat → Nat) {a b : Nat} (h : a ≤ b) : rs F a ≤ rs F b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rs_split]; exact Nat.le_add_right _ _

/-- Cost of assigning the lengths counted by `c` (all `≤ L`) to the weights `w 0 ≥ w 1 ≥ …`
in order (shortest lengths to the first, heaviest, symbols):
`Σ_{t < L} (Σ_{j < m} w j - Σ_{j < #{len ≤ t}} w j)`. -/
def scost (w : Nat → Nat) (m : Nat) (c : Nat → Nat) (L : Nat) : Nat :=
  rs (fun t => rs w m - rs w (min (cum c t) m)) L

/-- **One repair step costs at most one weight**: the weight at sorted position
`#{len ≤ b} - 1` (the lightest symbol currently at length `≤ b`, `b = deepest c (L - 1)`). -/
theorem repairStep_scost (w : Nat → Nat) (m : Nat) (c : Nat → Nat) (L : Nat) (hL : 1 ≤ L)
    (hcb : 1 ≤ c (deepest c (L - 1))) (hcL : 1 ≤ c L) :
    scost w m (repairStep L c) L ≤
      scost w m c L + w (cum c (deepest c (L - 1)) - 1) := by
  have hbL : deepest c (L - 1) < L := by have := deepest_le c (L - 1); omega
  have hcum1 : 1 ≤ cum c (deepest c (L - 1)) := by
    have := le_rs (F := c) (n := deepest c (L - 1) + 1) (i := deepest c (L - 1)) (by omega)
    unfold cum; omega
  unfold scost
  have key : ∀ t < L, rs w m - rs w (min (cum (repairStep L c) t) m) ≤
      (rs w m - rs w (min (cum c t) m)) +
        (if t = deepest c (L - 1) then w (cum c (deepest c (L - 1)) - 1) else 0) := by
    intro t ht
    have hr := repairStep_cum c L hL hcb hcL t ht
    have hA := rs_mono_n w (Nat.min_le_right (cum (repairStep L c) t) m)
    have hB := rs_mono_n w (Nat.min_le_right (cum c t) m)
    by_cases h1 : deepest c (L - 1) ≤ t
    · by_cases h2 : deepest c (L - 1) + 1 ≤ t
      · rw [ite_eq_left h1, ite_eq_left h2] at hr
        rw [ite_eq_right (show ¬ t = deepest c (L - 1) by omega), Nat.add_zero]
        have := rs_mono_n w (show min (cum c t) m ≤ min (cum (repairStep L c) t) m by omega)
        omega
      · rw [ite_eq_left h1, ite_eq_right h2] at hr
        have ht' : t = deepest c (L - 1) := by omega
        rw [ite_eq_left ht']
        subst ht'
        by_cases hm : cum c (deepest c (L - 1)) ≤ m
        · rw [Nat.min_eq_left hm, Nat.min_eq_left (show cum (repairStep L c) (deepest c (L - 1)) ≤ m by omega)]
          rw [Nat.min_eq_left hm] at hB
          have e : cum c (deepest c (L - 1)) = cum (repairStep L c) (deepest c (L - 1)) + 1 := by omega
          have hs := rs_succ w (cum (repairStep L c) (deepest c (L - 1)))
          rw [← e] at hs
          rw [show cum c (deepest c (L - 1)) - 1 = cum (repairStep L c) (deepest c (L - 1)) by omega]
          omega
        · have h3 : min (cum (repairStep L c) (deepest c (L - 1))) m = m := Nat.min_eq_right (by omega)
          have h4 : min (cum c (deepest c (L - 1))) m = m := Nat.min_eq_right (by omega)
          rw [h3, h4]; omega
    · rw [ite_eq_right h1, ite_eq_right (show ¬ deepest c (L - 1) + 1 ≤ t by omega)] at hr
      rw [ite_eq_right (show ¬ t = deepest c (L - 1) by omega), Nat.add_zero]
      have e : cum (repairStep L c) t = cum c t := by omega
      rw [e]; exact Nat.le_refl _
  have h := rs_le key
  rw [rs_add, rs_single, ite_eq_left hbL] at h
  exact h

/-- Iterating `repairStep_scost`: `M` repair steps cost at most the sum of the `M` weights
charged by the individual steps (`repairCharge`). -/
def repairCharge (w : Nat → Nat) (L : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | M + 1, c => w (cum c (deepest c (L - 1)) - 1) + repairCharge w L M (repairStep L c)

theorem repairIter_scost (w : Nat → Nat) (m : Nat) {L : Nat} (hL : 1 ≤ L) :
    ∀ M c, kc c L = 2 ^ L + M → rs c (L + 1) ≤ 2 ^ L → c 0 = 0 → M + 1 ≤ c L →
      scost w m (repairIter L M c) L ≤ scost w m c L + repairCharge w L M c
  | 0, c, _, _, _, _ => by simp [repairIter, repairCharge]
  | M + 1, c, hk, htot, h0, hcL => by
    have hs := repairStep_spec hL (R := M + 1) (by omega) hk htot h0 hcL
    dsimp only at hs
    have ih := repairIter_scost w m hL M (repairStep L c) (by omega)
      (by rw [hs.2.2.2.2.1]; exact htot) hs.2.2.2.2.2.1 hs.2.2.2.2.2.2
    have h1 := repairStep_scost w m c L hL hs.2.2.1 (by omega)
    simp only [repairIter, repairCharge]
    omega

/-! ## 5. `scost` is the cost of a monotone (sorted) length assignment -/

theorem rs_lt_ind (a d L : Nat) (hd : d ≤ L) :
    rs (fun t => if t < d then a else 0) L = a * d := by
  induction L with
  | zero => rw [show d = 0 by omega]; rfl
  | succ L ih =>
    rw [rs_succ]
    by_cases h : d ≤ L
    · rw [ih h, ite_eq_right (by omega), Nat.add_zero]
    · have hd' : d = L + 1 := by omega
      rw [ite_eq_left (by omega)]
      have : rs (fun t => if t < d then a else 0) L = a * L :=
        (rs_congr (G := fun _ => a) (fun t ht => ite_eq_left (by omega))).trans
          (by rw [rs_const, Nat.mul_comm])
      rw [this, hd', Nat.mul_succ]

/-- For monotone `d`, the symbols with `d i ≤ t` form a prefix of length `#{i < m | d i ≤ t}`. -/
theorem prefix_sum (w d : Nat → Nat) (t : Nat) :
    ∀ m, (∀ i j, i ≤ j → j < m → d i ≤ d j) →
      rs (fun i => if d i ≤ t then w i else 0) m =
        rs w (rs (fun i => if d i ≤ t then 1 else 0) m)
  | 0, _ => rfl
  | m + 1, hmono => by
    have ih := prefix_sum w d t m (fun i j hij hj => hmono i j hij (by omega))
    rw [rs_succ, rs_succ, ih]
    by_cases h : d m ≤ t
    · have hall : ∀ i < m, d i ≤ t := fun i hi => Nat.le_trans (hmono i m (by omega) (by omega)) h
      have hc : rs (fun i => if d i ≤ t then 1 else 0) m = m :=
        (rs_congr (G := fun _ => 1) (fun i hi => ite_eq_left (hall i hi))).trans
          (by rw [rs_const, Nat.one_mul])
      rw [ite_eq_left h, ite_eq_left h, hc, rs_succ]
    · rw [ite_eq_right h, ite_eq_right h, Nat.add_zero, Nat.add_zero]

theorem cum_cnt (d : Nat → Nat) (m t : Nat) :
    cum (fun x => cnt d m x) t = rs (fun i => if d i ≤ t then 1 else 0) m := by
  unfold cum cnt
  rw [rs_swap (fun x i => if d i = x then 1 else 0)]
  apply rs_congr; intro i _
  rw [rs_congr (G := fun x => if x = d i then 1 else 0) (fun x _ => by
    by_cases e : d i = x
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (fun h => e h.symm)]), rs_single]
  by_cases h : d i ≤ t
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- **Sorted cost identity.** If `d` is monotone on `[0, m)` with values `≤ L`, its cost equals
`scost` of its length counts. (No order assumption on `w` is needed for the identity.) -/
theorem cost_eq_scost {w d : Nat → Nat} {m L : Nat}
    (hmono : ∀ i j, i ≤ j → j < m → d i ≤ d j) (hL : ∀ i < m, d i ≤ L) :
    cost w d m = scost w m (fun x => cnt d m x) L := by
  unfold cost scost
  have e1 : rs (fun i => w i * d i) m = rs (fun i => rs (fun t => if t < d i then w i else 0) L) m :=
    rs_congr (fun i hi => (rs_lt_ind (w i) (d i) L (hL i hi)).symm)
  rw [e1, ← rs_swap (fun t i => if t < d i then w i else 0)]
  apply rs_congr; intro t _
  have hpart : rs (fun i => if t < d i then w i else 0) m + rs (fun i => if d i ≤ t then w i else 0) m =
      rs w m := by
    rw [← rs_add]; apply rs_congr; intro i _
    by_cases h : t < d i
    · rw [ite_eq_left h, ite_eq_right (by omega), Nat.add_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega), Nat.zero_add]
  have hN : rs (fun i => if d i ≤ t then 1 else 0) m ≤ m := by
    have := rs_le (n := m) (F := fun i => if d i ≤ t then 1 else 0) (G := fun _ => 1)
      (fun i _ => by split <;> omega)
    rw [rs_const, Nat.one_mul] at this; exact this
  rw [cum_cnt, Nat.min_eq_left hN, ← prefix_sum w d t m hmono]
  omega

theorem scost_congr (w : Nat → Nat) (m L : Nat) {c c' : Nat → Nat} (h : ∀ x, c x = c' x) :
    scost w m c L = scost w m c' L := by
  rw [show c = c' from funext h]

/-! ## 6. Length-limited cost versus unclamped depths -/

/-- **Repair cost decomposition.** Let `h` be (unclamped) depths and `z` the final lengths, both
monotone in the symbol order, `z ≤ L`, where the length counts of `z` are those produced by
`M` repair steps (`repairIter`) from the counts of `min h L` (the `gen_bitlen` pass-1 clamp),
and `M` is the Kraft excess of the clamped counts. Then the cost of `z` exceeds the cost of `h`
by at most the per-step charges. -/
theorem limited_cost_le {w h z : Nat → Nat} {m L M : Nat} (hL : 1 ≤ L)
    (hmh : ∀ i j, i ≤ j → j < m → h i ≤ h j)
    (hmz : ∀ i j, i ≤ j → j < m → z i ≤ z j) (hzL : ∀ i < m, z i ≤ L)
    (hZ : ∀ x, cnt z m x = repairIter L M (fun x => cnt (fun i => min (h i) L) m x) x)
    (hk : kc (fun x => cnt (fun i => min (h i) L) m x) L = 2 ^ L + M)
    (htot : rs (fun x => cnt (fun i => min (h i) L) m x) (L + 1) ≤ 2 ^ L)
    (h0 : cnt (fun i => min (h i) L) m 0 = 0)
    (hcL : M + 1 ≤ cnt (fun i => min (h i) L) m L) :
    cost w z m ≤ cost w h m + repairCharge w L M (fun x => cnt (fun i => min (h i) L) m x) := by
  have e1 := cost_eq_scost (w := w) hmz hzL
  have e2 := cost_eq_scost (w := w) (d := fun i => min (h i) L) (m := m) (L := L)
    (fun i j hij hj => by have := hmh i j hij hj; omega) (fun i _ => Nat.min_le_right _ _)
  have hr := repairIter_scost w m hL M _ hk htot h0 hcL
  have hc := cost_clamp_le w h L m
  rw [scost_congr w m L hZ] at e1
  omega

/-! ## 7. The charge is read off `T = #{len ≤ L - 1}` -/

theorem deepest_gap (c : Nat → Nat) : ∀ B x, deepest c B < x → x ≤ B → c x = 0
  | 0, x, h1, h2 => by simp only [deepest] at h1; omega
  | B + 1, x, h1, h2 => by
    unfold deepest at h1
    by_cases hc : c (B + 1) ≠ 0
    · rw [ite_eq_left hc] at h1; omega
    · rw [ite_eq_right hc] at h1
      by_cases e : x = B + 1
      · subst e; exact Classical.not_not.mp hc
      · exact deepest_gap c B x h1 (by omega)

theorem cum_deepest (c : Nat → Nat) (B : Nat) : cum c (deepest c B) = cum c B := by
  have hle := deepest_le c B
  unfold cum
  have e := rs_split c (deepest c B + 1) (B - deepest c B)
  have z : rs (fun i => c (deepest c B + 1 + i)) (B - deepest c B) = 0 :=
    rs_eq_zero (fun i hi => deepest_gap c B (deepest c B + 1 + i) (by omega) (by omega))
  rw [show (deepest c B + 1) + (B - deepest c B) = B + 1 by omega, z, Nat.add_zero] at e
  exact e.symm

/-- `T` after one repair step: `T' + 1 = T + 2 * [b < L - 1]`. -/
theorem repairStep_top (c : Nat → Nat) (L : Nat) (hL : 1 ≤ L)
    (hcb : 1 ≤ c (deepest c (L - 1))) (hcL : 1 ≤ c L) :
    cum (repairStep L c) (L - 1) + 1 =
      cum c (L - 1) + (if deepest c (L - 1) + 1 ≤ L - 1 then 2 else 0) := by
  have h := repairStep_cum c L hL hcb hcL (L - 1) (by omega)
  rw [ite_eq_left (deepest_le c (L - 1))] at h
  exact h

/-- The charge of one step is the weight at position `T - 1`, `T = #{len ≤ L - 1}`. -/
theorem repairCharge_eq_walk (w : Nat → Nat) (L : Nat) :
    ∀ M c, repairCharge w L (M + 1) c =
      w (cum c (L - 1) - 1) + repairCharge w L M (repairStep L c)
  | _, c => by simp only [repairCharge, cum_deepest]

/-- With nonincreasing weights, every charge is at most the weight at `T_min - 1`, so `M` steps
whose `T` never drops below `T0` cost at most `M * w (T0 - 1)`. -/
theorem repairCharge_le_of_top (w : Nat → Nat) (L T0 : Nat)
    (hw : ∀ i j, i ≤ j → w j ≤ w i) :
    ∀ M c, (∀ k ≤ M, T0 ≤ cum (repairIter L k c) (L - 1)) →
      repairCharge w L M c ≤ M * w (T0 - 1)
  | 0, _, _ => by simp [repairCharge]
  | M + 1, c, hT => by
    rw [repairCharge_eq_walk]
    have h0 := hT 0 (Nat.zero_le _)
    simp only [repairIter] at h0
    have ih := repairCharge_le_of_top w L T0 hw M (repairStep L c)
      (fun k hk => by have := hT (k + 1) (by omega); simpa [repairIter] using this)
    have := hw (T0 - 1) (cum c (L - 1) - 1) (by omega)
    rw [Nat.succ_mul]; omega

/-! ## 8. Transfer to the `DynTreeNearOpt` conjunct shape -/

/-- If, on the used symbols `ι 0, …, ι (m-1)`, the emitted lengths `len` cost at most `g` more
than some Huffman depths `hd`, then `len` is within `g` of every Kraft-valid code on the whole
`N`-symbol alphabet: exactly a `DynTreeNearOpt` conjunct with gap `g` (`L = 16`). -/
theorem nearOpt_of_limited {L m N g : Nat} {ι f len hd : Nat → Nat}
    (hι : ∀ j < m, ι j < N) (hinj : ∀ i j, i < m → j < m → ι i = ι j → i = j)
    (hcov : ∀ v < N, f v ≠ 0 → ∃ j < m, ι j = v)
    (hH : HuffLen m (fun j => f (ι j)) hd)
    (hz : cost (fun j => f (ι j)) (fun j => len (ι j)) m ≤ cost (fun j => f (ι j)) hd m + g)
    (alt : Nat → Nat) (haltL : ∀ i < N, alt i ≤ L)
    (hk : rs (fun i => 2 ^ (L - alt i)) N ≤ 2 ^ L) :
    rs (fun i => f i * len i) N ≤ rs (fun i => f i * alt i) N + g := by
  have hv : Valid L (fun j => alt (ι j)) m :=
    ⟨fun j hj => haltL _ (hι j hj), Nat.le_trans (rs_comp_le (G := fun i => 2 ^ (L - alt i)) hι hinj) hk⟩
  have hopt := huffLen_opt hH hv
  unfold cost at hopt hz
  rw [rs_comp_eq hι hinj hcov] at hopt hz
  omega

end Zlib.Proof.Math.RepairCost
