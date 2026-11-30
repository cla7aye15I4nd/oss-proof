import Zlib.Proof.Math.RepairCost

/-!
# Charge bound for `gen_bitlen`'s length limit (`Zlib.Proof.Math.RepairCost2`)

Level-potential analysis of the overflow repair loop (`repairIter`).
`P c L β = Σ_{β ≤ x < L} c x * (2 ^ (L - x) - 1)` drops by exactly one per repair step at a level
`≥ β`; so if the Kraft excess `M` is at most `P c L β`, the loop never touches levels `< β`, and
after a step at level `β` the levels above `β` hold potential `< 2 ^ (L - β) - 1`.
-/

namespace Zlib.Proof.Math.RepairCost

open Zlib.Proof.Math.Trees
open Zlib.Proof.Math.HuffmanOpt

/-- `2 ^ (L - d) - 1`: Kraft units a code of length `d` can give up before reaching length `L`. -/
def uu (L d : Nat) : Nat := 2 ^ (L - d) - 1

/-- Level potential of the levels `β ≤ x < L`. -/
def P (c : Nat → Nat) (L β : Nat) : Nat := rs (fun x => if β ≤ x then c x * uu L x else 0) L

theorem uu_succ {L b : Nat} (hb : b < L) : uu L b = 2 * uu L (b + 1) + 1 := by
  unfold uu
  have h1 : 2 ^ (L - b) = 2 * 2 ^ (L - (b + 1)) := by
    rw [show L - b = (L - (b + 1)) + 1 by omega, Nat.pow_succ]; omega
  have h2 : 1 ≤ 2 ^ (L - (b + 1)) := Nat.one_le_two_pow
  omega

theorem uu_pos {L b : Nat} (hb : b < L) : 1 ≤ uu L b := by
  have := uu_succ hb; omega

theorem rs_ind_mul (k L : Nat) (g : Nat → Nat) :
    rs (fun x => ind (x = k) * g x) L = if k < L then g k else 0 := by
  rw [rs_congr (G := fun x => if x = k then g x else 0) (fun x _ => ind_mul _ _), rs_single]

/-- Effect of one repair step (level `b = deepest c (L - 1)`) on the potential above `β'`. -/
theorem repairStep_P (c : Nat → Nat) (L β' : Nat) (hL : 1 ≤ L)
    (hcb : 1 ≤ c (deepest c (L - 1))) (hcL : 1 ≤ c L) :
    P (repairStep L c) L β' + (if β' ≤ deepest c (L - 1) then uu L (deepest c (L - 1)) else 0) =
      P c L β' + (if β' ≤ deepest c (L - 1) + 1 ∧ deepest c (L - 1) + 1 < L
        then 2 * uu L (deepest c (L - 1) + 1) else 0) := by
  have hrel := repairStep_rel c L hL hcb hcL
  dsimp only at hrel
  have hbL : deepest c (L - 1) < L := by have := deepest_le c (L - 1); omega
  let g : Nat → Nat := fun x => if β' ≤ x then uu L x else 0
  have e := rs_congr (n := L)
    (F := fun x => repairStep L c x * g x + ind (x = deepest c (L - 1)) * g x + ind (x = L) * g x)
    (G := fun x => c x * g x + 2 * (ind (x = deepest c (L - 1) + 1) * g x))
    (fun x _ => by
      have := congrArg (· * g x) (hrel x)
      simp only [Nat.add_mul, Nat.mul_assoc] at this
      exact this)
  rw [rs_add, rs_add, rs_add, rs_mul, rs_ind_mul, rs_ind_mul, rs_ind_mul,
    ite_eq_right (Nat.lt_irrefl L), ite_eq_left hbL, Nat.add_zero] at e
  have hP : ∀ c', P c' L β' = rs (fun x => c' x * g x) L := fun c' =>
    rs_congr (fun x _ => by dsimp only [g]; split <;> simp)
  rw [hP, hP]
  dsimp only [g] at e
  by_cases h1 : β' ≤ deepest c (L - 1) <;> by_cases h2 : deepest c (L - 1) + 1 < L <;>
    by_cases h3 : β' ≤ deepest c (L - 1) + 1 <;>
    (try simp only [h1, h2, h3, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at e) <;>
    (try simp only [h1, h2, h3, ↓reduceIte, and_true, and_false, Nat.add_zero]) <;> omega

/-- If the potential at `β` is positive, the deepest level `< L` with a code is `≥ β`. -/
theorem deepest_ge_of_P {c : Nat → Nat} {L β : Nat} (h : 1 ≤ P c L β) : β ≤ deepest c (L - 1) := by
  apply Classical.byContradiction; intro hlt
  have : P c L β = 0 := rs_eq_zero (fun x hx => by
    by_cases hbx : β ≤ x
    · rw [ite_eq_left hbx, deepest_gap c (L - 1) x (by omega) (by omega), Nat.zero_mul]
    · rw [ite_eq_right hbx])
  omega

/-- If the deepest level is `b`, nothing above it holds potential. -/
theorem P_above_deepest (c : Nat → Nat) (L : Nat) : P c L (deepest c (L - 1) + 1) = 0 :=
  rs_eq_zero (fun x hx => by
    by_cases hbx : deepest c (L - 1) + 1 ≤ x
    · rw [ite_eq_left hbx, deepest_gap c (L - 1) x (by omega) (by omega), Nat.zero_mul]
    · rw [ite_eq_right hbx])

theorem repairStep_below (c : Nat → Nat) (L : Nat) (hL : 1 ≤ L)
    (hcb : 1 ≤ c (deepest c (L - 1))) (hcL : 1 ≤ c L) (x : Nat) (hx : x < deepest c (L - 1)) :
    repairStep L c x = c x := by
  have h := repairStep_rel c L hL hcb hcL x
  have hbL : deepest c (L - 1) < L := by have := deepest_le c (L - 1); omega
  simp only [ind, show x ≠ deepest c (L - 1) by omega, show x ≠ L by omega,
    show x ≠ deepest c (L - 1) + 1 by omega, ite_false] at h
  omega

theorem repairStep_at (c : Nat → Nat) (L : Nat) (hL : 1 ≤ L)
    (hcb : 1 ≤ c (deepest c (L - 1))) (hcL : 1 ≤ c L) :
    repairStep L c (deepest c (L - 1)) + 1 = c (deepest c (L - 1)) := by
  have h := repairStep_rel c L hL hcb hcL (deepest c (L - 1))
  have hbL : deepest c (L - 1) < L := by have := deepest_le c (L - 1); omega
  simp only [ind, show deepest c (L - 1) ≠ L by omega,
    show deepest c (L - 1) ≠ deepest c (L - 1) + 1 by omega, ite_false, ite_true] at h
  omega

/-- **Level-potential dynamics of the repair loop.** -/
theorem repairIter_levels {L : Nat} (hL : 1 ≤ L) {β : Nat} (hβ : β < L) :
    ∀ M c, kc c L = 2 ^ L + M → rs c (L + 1) ≤ 2 ^ L → c 0 = 0 → M + 1 ≤ c L → M ≤ P c L β →
      (∀ t < β, repairIter L M c t = c t) ∧
      P (repairIter L M c) L β + M = P c L β ∧
      repairIter L M c β ≤ c β ∧
      (P (repairIter L M c) L (β + 1) + 1 ≤ uu L β ∨
        (repairIter L M c β = c β ∧ P (repairIter L M c) L (β + 1) + M = P c L (β + 1)))
  | 0, c, _, _, _, _, _ => by
    exact ⟨fun _ _ => rfl, rfl, Nat.le_refl _, Or.inr ⟨rfl, rfl⟩⟩
  | M + 1, c, hk, htot, h0, hcL, hPM => by
    have hs := repairStep_spec hL (R := M + 1) (by omega) hk htot h0 hcL
    dsimp only at hs
    have hcb := hs.2.2.1
    have hb := deepest_ge_of_P (c := c) (L := L) (β := β) (by omega)
    have hPβ := repairStep_P c L β hL hcb (by omega)
    rw [ite_eq_left hb] at hPβ
    have hub := uu_succ (L := L) (b := deepest c (L - 1)) (by omega)
    have hPβ' : P (repairStep L c) L β + 1 = P c L β := by
      by_cases h2 : deepest c (L - 1) + 1 < L
      · rw [ite_eq_left ⟨by omega, h2⟩] at hPβ; omega
      · rw [ite_eq_right (fun h => h2 h.2)] at hPβ
        have : uu L (deepest c (L - 1) + 1) = 0 := by
          unfold uu; rw [show L - (deepest c (L - 1) + 1) = 0 by omega]
        omega
    have ih := repairIter_levels hL hβ M (repairStep L c) (by omega)
      (by rw [hs.2.2.2.2.1]; exact htot) hs.2.2.2.2.2.1 hs.2.2.2.2.2.2 (by omega)
    simp only [repairIter]
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hbelow := repairStep_below c L hL hcb (by omega)
    refine ⟨fun t ht => (i1 t ht).trans (hbelow t (by omega)), by omega, ?_, ?_⟩
    · by_cases hbe : deepest c (L - 1) = β
      · have := repairStep_at c L hL hcb (by omega); rw [hbe] at this; omega
      · have := hbelow β (by omega); omega
    · by_cases hbe : deepest c (L - 1) = β
      · left
        have h0P := P_above_deepest c L
        rw [hbe] at h0P
        have hP1 := repairStep_P c L (β + 1) hL hcb (by omega)
        rw [ite_eq_right (by omega), hbe, h0P, Nat.add_zero, Nat.zero_add] at hP1
        have hub' := uu_succ hβ
        have hle : P (repairStep L c) L (β + 1) + 1 ≤ uu L β := by
          by_cases h2 : β + 1 < L
          · rw [ite_eq_left ⟨Nat.le_refl _, h2⟩] at hP1; omega
          · rw [ite_eq_right (fun h => h2 h.2)] at hP1; omega
        rcases i4 with h | ⟨_, h⟩
        · omega
        · omega
      · rcases i4 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · right
          have hcβ := hbelow β (by omega)
          have hP1 := repairStep_P c L (β + 1) hL hcb (by omega)
          rw [ite_eq_left (show β + 1 ≤ deepest c (L - 1) by omega)] at hP1
          refine ⟨h1.trans hcβ, ?_⟩
          by_cases h3 : deepest c (L - 1) + 1 < L
          · rw [ite_eq_left ⟨by omega, h3⟩] at hP1; omega
          · rw [ite_eq_right (fun h => h3 h.2)] at hP1
            have : uu L (deepest c (L - 1) + 1) = 0 := by
              unfold uu; rw [show L - (deepest c (L - 1) + 1) = 0 by omega]
            omega

/-! ## Static facts about the clamped counts -/

theorem P_split (c : Nat → Nat) {L β : Nat} (hβ : β < L) :
    P c L β = c β * uu L β + P c L (β + 1) := by
  unfold P
  have e := rs_congr (n := L) (F := fun x => if β ≤ x then c x * uu L x else 0)
    (G := fun x => (if x = β then c x * uu L x else 0) + (if β + 1 ≤ x then c x * uu L x else 0))
    (fun x _ => by
      by_cases e1 : x = β
      · subst e1; rw [ite_eq_left (Nat.le_refl _), ite_eq_left rfl, ite_eq_right (by omega), Nat.add_zero]
      · by_cases e2 : β ≤ x
        · rw [ite_eq_left e2, ite_eq_right e1, ite_eq_left (by omega), Nat.zero_add]
        · rw [ite_eq_right e2, ite_eq_right e1, ite_eq_right (by omega)])
  rw [e, rs_add, rs_single, ite_eq_left hβ]

theorem P_top (c : Nat → Nat) (L : Nat) : P c L L = 0 :=
  rs_eq_zero (fun x hx => ite_eq_right (by omega))

theorem exists_level (f : Nat → Nat) (K : Nat) (h0 : K ≤ f 0) :
    ∀ L, f L < K → ∃ β < L, f (β + 1) < K ∧ K ≤ f β
  | 0, hL => by omega
  | L + 1, hL => by
    by_cases h : f L < K
    · obtain ⟨β, hβ, h1, h2⟩ := exists_level f K h0 L h
      exact ⟨β, by omega, h1, h2⟩
    · exact ⟨L, by omega, hL, by omega⟩

theorem uu_top (L : Nat) : uu L L = 0 := by unfold uu; rw [Nat.sub_self]

theorem pow_eq_uu (L x : Nat) : 2 ^ (L - x) = uu L x + 1 := by
  unfold uu; have : 1 ≤ 2 ^ (L - x) := Nat.one_le_two_pow; omega

theorem dvd_add_le {D a b : Nat} (ha : D ∣ a) (hb : D ∣ b) (hab : a < b) : a + D ≤ b := by
  obtain ⟨q, rfl⟩ := ha; obtain ⟨r, rfl⟩ := hb
  have hqr : q < r := by
    apply Classical.byContradiction; intro h
    have := Nat.mul_le_mul_left D (show r ≤ q by omega); omega
  have := Nat.mul_le_mul_left D (show q + 1 ≤ r by omega)
  rw [Nat.mul_add, Nat.mul_one] at this; exact this

/-- With Kraft excess `K` (`K + 1 ≤ c L`) and `P c L (β + 1) < K`, there are more than
`2 ^ (L - β)` codes: `2 ^ (L - β) + 1 ≤ rs c (L + 1)`. -/
theorem many_codes {c : Nat → Nat} {L K β : Nat} (hβ : β < L)
    (hk : kc c L = 2 ^ L + K) (hcL : K + 1 ≤ c L) (hP : P c L (β + 1) < K) :
    2 ^ (L - β) + 1 ≤ rs c (L + 1) := by
  let A := rs (fun x => if x ≤ β then c x * 2 ^ (L - x) else 0) (L + 1)
  let Q := rs (fun x => if β + 1 ≤ x then c x else 0) (L + 1)
  have hsum : kc c L = A + rs (fun x => if β + 1 ≤ x then c x * uu L x else 0) (L + 1) + Q := by
    unfold kc; rw [← rs_add, ← rs_add]; apply rs_congr; intro x _
    by_cases hx : x ≤ β
    · rw [ite_eq_left hx, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · rw [ite_eq_right hx, ite_eq_left (by omega), ite_eq_left (by omega), pow_eq_uu, Nat.mul_add,
        Nat.mul_one, Nat.zero_add]
  have hP' : rs (fun x => if β + 1 ≤ x then c x * uu L x else 0) (L + 1) = P c L (β + 1) := by
    rw [rs_succ, ite_eq_left (by omega), uu_top, Nat.mul_zero, Nat.add_zero]; rfl
  have hQ : c L ≤ Q := by
    have := le_rs (F := fun x => if β + 1 ≤ x then c x else 0) (n := L + 1) (i := L) (by omega)
    simp only [ite_eq_left (show β + 1 ≤ L by omega)] at this; exact this
  have hQm : Q ≤ rs c (L + 1) := rs_le (fun x _ => by split <;> omega)
  have hDA : 2 ^ (L - β) ∣ A := rs_dvd (L + 1) (fun x _ => by
    by_cases hx : x ≤ β
    · rw [ite_eq_left hx, show L - x = (L - β) + (β - x) by omega, Nat.pow_add]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
    · rw [ite_eq_right hx]; exact Nat.dvd_zero _)
  have hDL : 2 ^ (L - β) ∣ 2 ^ L := by
    rw [show L = (L - β) + β by omega, Nat.pow_add, show L - β + β - β = L - β by omega]
    exact Nat.dvd_mul_right _ _
  have hlt : A < 2 ^ L := by rw [hP'] at hsum; omega
  have := dvd_add_le hDA hDL hlt
  rw [hP'] at hsum
  omega

theorem cnt_total {c : Nat → Nat} {m L : Nat} (hc : ∀ i < m, c i ≤ L) :
    rs (fun x => cnt c m x) (L + 1) = m := by
  have := rs_image c (fun _ => 1) m (L + 1) (fun i hi => by have := hc i hi; omega)
  rw [rs_const, Nat.one_mul] at this
  exact (rs_congr (fun _ _ => (Nat.mul_one _).symm)).trans this.symm

/-! ## Monotone assignments: windows -/

theorem prefix_iff {d : Nat → Nat} {m t : Nat} (hmono : ∀ i j, i ≤ j → j < m → d i ≤ d j)
    {p : Nat} (hp : p < m) :
    d p ≤ t ↔ p < rs (fun i => if d i ≤ t then 1 else 0) m := by
  have h := prefix_sum (fun i => if i = p then 1 else 0) d t m hmono
  rw [rs_single] at h
  have e : rs (fun i => if d i ≤ t then (if i = p then 1 else 0) else 0) m =
      if d p ≤ t then 1 else 0 := by
    rw [rs_congr (G := fun i => if i = p then (if d p ≤ t then 1 else 0) else 0) (fun i _ => by
      by_cases e : i = p
      · subst e; simp
      · simp [e]), rs_single, ite_eq_left hp]
  rw [e] at h
  constructor
  · intro hd; rw [ite_eq_left hd] at h
    apply Classical.byContradiction; intro hc; rw [ite_eq_right hc] at h; exact absurd h (by decide)
  · intro hlt
    apply Classical.byContradiction; intro hd; rw [ite_eq_right hd, ite_eq_left hlt] at h
    exact absurd h (by decide)

theorem rs_cut (w : Nat → Nat) (N : Nat) :
    ∀ m, N ≤ m → rs (fun p => if p < N then w p else 0) m = rs w N
  | 0, h => by rw [show N = 0 by omega]; rfl
  | m + 1, h => by
    by_cases e : N = m + 1
    · subst e; exact rs_congr (fun p hp => ite_eq_left hp)
    · rw [rs_succ, rs_cut w N m (by omega), ite_eq_right (by omega), Nat.add_zero]

theorem count_le (d : Nat → Nat) (m t : Nat) : rs (fun i => if d i ≤ t then 1 else 0) m ≤ m := by
  have := rs_le (n := m) (F := fun i => if d i ≤ t then 1 else 0) (G := fun _ => 1)
    (fun i _ => by split <;> omega)
  rw [rs_const, Nat.one_mul] at this; exact this

theorem window_eq {c w : Nat → Nat} {m t G : Nat} (hmono : ∀ i j, i ≤ j → j < m → c i ≤ c j) :
    rs w (rs (fun i => if c i ≤ t then 1 else 0) m) -
        rs w (min (rs (fun i => if c i ≤ t then 1 else 0) m) G) =
      rs (fun p => if G ≤ p ∧ c p ≤ t then w p else 0) m := by
  have hN := count_le c m t
  rw [← rs_cut w _ m hN, ← rs_cut w _ m (Nat.le_trans (Nat.min_le_left _ _) hN)]
  have e := rs_congr (n := m)
    (F := fun p => if p < rs (fun i => if c i ≤ t then 1 else 0) m then w p else 0)
    (G := fun p => (if p < min (rs (fun i => if c i ≤ t then 1 else 0) m) G then w p else 0) +
      (if G ≤ p ∧ c p ≤ t then w p else 0))
    (fun p hp => by
      have hi := prefix_iff (t := t) hmono hp
      by_cases h1 : p < rs (fun i => if c i ≤ t then 1 else 0) m
      · have h2 := hi.mpr h1
        rw [ite_eq_left h1]
        by_cases h3 : p < G
        · rw [ite_eq_left (show p < min _ G from Nat.lt_min.mpr ⟨h1, h3⟩), ite_eq_right (by omega),
            Nat.add_zero]
        · rw [ite_eq_right (fun h => h3 (Nat.lt_min.mp h).2), ite_eq_left ⟨by omega, h2⟩]; omega
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (Nat.lt_min.mp h).1),
          ite_eq_right (fun h => h1 (hi.mp h.2))])
  rw [e, rs_add]; omega

theorem rs_ge_ind (a c L : Nat) (hc : c ≤ L) :
    rs (fun t => if c ≤ t then a else 0) L = a * (L - c) := by
  have h1 := rs_lt_ind a c L hc
  have h2 : rs (fun t => if t < c then a else 0) L + rs (fun t => if c ≤ t then a else 0) L = a * L := by
    rw [← rs_add, rs_congr (G := fun _ => a) (fun t _ => by split <;> split <;> omega), rs_const,
      Nat.mul_comm]
  rw [Nat.mul_sub]; omega

theorem windows_sum {c w : Nat → Nat} {m L G : Nat} (hcL : ∀ p < m, c p ≤ L) :
    rs (fun t => rs (fun p => if G ≤ p ∧ c p ≤ t then w p else 0) m) L =
      rs (fun p => if G ≤ p then w p * (L - c p) else 0) m := by
  rw [rs_swap (fun t p => if G ≤ p ∧ c p ≤ t then w p else 0)]
  apply rs_congr; intro p hp
  by_cases hG : G ≤ p
  · rw [ite_eq_left hG, ← rs_ge_ind (w p) (c p) L (hcL p hp)]
    exact rs_congr (fun t _ => by
      by_cases h : c p ≤ t
      · rw [ite_eq_left ⟨hG, h⟩, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h])
  · rw [ite_eq_right hG]; exact rs_eq_zero (fun t _ => ite_eq_right (fun h => hG h.1))

theorem scost_le_window {w Z C : Nat → Nat} {m L G : Nat}
    (hZm : ∀ t < L, cum Z t ≤ m) (hCm : ∀ t < L, cum C t ≤ m)
    (hlow : ∀ t < L, min (cum C t) G ≤ cum Z t) :
    scost w m Z L ≤ scost w m C L + rs (fun t => rs w (cum C t) - rs w (min (cum C t) G)) L := by
  unfold scost; rw [← rs_add]; apply rs_le; intro t ht
  rw [Nat.min_eq_left (hZm t ht), Nat.min_eq_left (hCm t ht)]
  have h1 := rs_mono_n w (hlow t ht)
  have h2 := rs_mono_n w (Nat.min_le_left (cum C t) G)
  have h3 := rs_mono_n w (hCm t ht)
  omega

/-! ## Weight bound per position and the tail count -/

theorem fib_uu_540 : ∀ d, d < 15 → 540 * (15 - d) ≤ uu 15 d * fib (d + 1) := by decide

theorem pos_bound {m : Nat} {w h : Nat → Nat} (hH : HuffLen m w h) {p : Nat} (hp : p < m) :
    540 * (w p * (15 - min (h p) 15)) ≤ rs w m * uu 15 (min (h p) 15) := by
  by_cases hh : 15 ≤ h p
  · rw [Nat.min_eq_right hh]; simp
  · rw [Nat.min_eq_left (by omega)]
    have hf := huffLen_fib hH 0 (fun _ _ => Nat.zero_le _) p hp
    rw [Nat.zero_mul, Nat.add_zero] at hf
    have hd := fib_uu_540 (h p) (by omega)
    calc 540 * (w p * (15 - h p)) = w p * (540 * (15 - h p)) := by rw [Nat.mul_left_comm]
      _ ≤ w p * (uu 15 (h p) * fib (h p + 1)) := Nat.mul_le_mul_left _ hd
      _ = uu 15 (h p) * (w p * fib (h p + 1)) := by rw [Nat.mul_left_comm]
      _ ≤ uu 15 (h p) * rs w m := Nat.mul_le_mul_left _ hf
      _ = rs w m * uu 15 (h p) := Nat.mul_comm _ _

theorem count_split (c : Nat → Nat) (m β : Nat) (hβ : 1 ≤ β) :
    rs (fun i => if c i ≤ β then 1 else 0) m =
      rs (fun i => if c i ≤ β - 1 then 1 else 0) m + cnt c m β := by
  unfold cnt; rw [← rs_add]; apply rs_congr; intro i _
  by_cases h1 : c i ≤ β - 1
  · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega)]
  · by_cases h2 : c i = β
    · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]

theorem tail_uu {c : Nat → Nat} {m β a : Nat} (hmono : ∀ i j, i ≤ j → j < m → c i ≤ c j)
    (hc15 : ∀ p < m, c p ≤ 15) (ha : a ≤ cnt c m β) :
    rs (fun p => if rs (fun i => if c i ≤ β then 1 else 0) m - a ≤ p then uu 15 (c p) else 0) m ≤
      a * uu 15 β + P (fun x => cnt c m x) 15 (β + 1) := by
  have hN := count_le c m β
  have haN : a ≤ rs (fun i => if c i ≤ β then 1 else 0) m := by
    by_cases hβ : 1 ≤ β
    · rw [count_split c m β hβ]; omega
    · have : rs (fun i => if c i ≤ β then 1 else 0) m = cnt c m β := by
        unfold cnt; exact rs_congr (fun i _ => by
          by_cases e : c i = β
          · rw [ite_eq_left (by omega), ite_eq_left e]
          · rw [ite_eq_right (by omega), ite_eq_right e])
      omega
  have hterm := rs_le (n := m)
    (F := fun p => if rs (fun i => if c i ≤ β then 1 else 0) m - a ≤ p then uu 15 (c p) else 0)
    (G := fun p => (if rs (fun i => if c i ≤ β then 1 else 0) m - a ≤ p ∧
        p < rs (fun i => if c i ≤ β then 1 else 0) m then uu 15 β else 0) +
      (if β + 1 ≤ c p then uu 15 (c p) else 0))
    (fun p hp => by
      have hi := prefix_iff (t := β) hmono hp
      by_cases h1 : p < rs (fun i => if c i ≤ β then 1 else 0) m
      · have hcp := hi.mpr h1
        rw [ite_eq_right (show ¬ β + 1 ≤ c p by omega), Nat.add_zero]
        by_cases hG : rs (fun i => if c i ≤ β then 1 else 0) m - a ≤ p
        · rw [ite_eq_left hG, ite_eq_left ⟨hG, h1⟩]
          have hge : β ≤ c p := by
            by_cases hβ : 1 ≤ β
            · have hs := count_split c m β hβ
              have hi' := prefix_iff (t := β - 1) hmono hp
              apply Classical.byContradiction; intro hlt
              have := hi'.mp (by omega); omega
            · omega
          rw [show c p = β by omega]; exact Nat.le_refl _
        · rw [ite_eq_right hG]; exact Nat.zero_le _
      · have hcp : β + 1 ≤ c p := by
          apply Classical.byContradiction; intro hlt; exact h1 (hi.mp (by omega))
        rw [ite_eq_left hcp]
        split <;> split <;> omega)
  rw [rs_add] at hterm
  have hwin : rs (fun p => if rs (fun i => if c i ≤ β then 1 else 0) m - a ≤ p ∧
      p < rs (fun i => if c i ≤ β then 1 else 0) m then uu 15 β else 0) m = a * uu 15 β := by
    have e := rs_congr (n := m)
      (F := fun p => if p < rs (fun i => if c i ≤ β then 1 else 0) m then uu 15 β else 0)
      (G := fun p => (if p < rs (fun i => if c i ≤ β then 1 else 0) m - a then uu 15 β else 0) +
        (if rs (fun i => if c i ≤ β then 1 else 0) m - a ≤ p ∧
          p < rs (fun i => if c i ≤ β then 1 else 0) m then uu 15 β else 0))
      (fun p _ => by
        by_cases h1 : p < rs (fun i => if c i ≤ β then 1 else 0) m - a
        · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega), Nat.add_zero]
        · rw [ite_eq_right h1, Nat.zero_add]
          by_cases h2 : p < rs (fun i => if c i ≤ β then 1 else 0) m
          · rw [ite_eq_left h2, ite_eq_left ⟨by omega, h2⟩]
          · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)])
    rw [rs_add, rs_cut (fun _ => uu 15 β) _ m hN, rs_cut (fun _ => uu 15 β) _ m (by omega),
      rs_const, rs_const] at e
    have : uu 15 β * rs (fun i => if c i ≤ β then 1 else 0) m =
        uu 15 β * (rs (fun i => if c i ≤ β then 1 else 0) m - a) + uu 15 β * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel haN]
    rw [Nat.mul_comm a]; omega
  have himg := rs_image c (fun v => if β + 1 ≤ v then uu 15 v else 0) m 16
    (fun i hi => by have := hc15 i hi; omega)
  have hP : rs (fun v => cnt c m v * (if β + 1 ≤ v then uu 15 v else 0)) 16 =
      P (fun x => cnt c m x) 15 (β + 1) := by
    rw [rs_succ]
    have : cnt c m 15 * (if β + 1 ≤ 15 then uu 15 15 else 0) = 0 := by
      rw [uu_top]; split <;> simp
    rw [this, Nat.add_zero]
    exact rs_congr (fun v _ => by split <;> simp)
  rw [hwin] at hterm
  have : rs (fun p => if β + 1 ≤ c p then uu 15 (c p) else 0) m = P (fun x => cnt c m x) 15 (β + 1) :=
    himg.trans hP
  omega

/-! ## Main bound -/

/-- **Repair cost bound.** For Huffman depths `h` (monotone in the symbol order) of weights `w`
on `m` symbols, clamped to `15` with Kraft excess `K`, the frequency-ordered cost of the repaired
counts exceeds that of the clamped counts by at most `2 * m * Σ w / 540`. -/
theorem repair_scost_bound {m K : Nat} {w h : Nat → Nat} (hH : HuffLen m w h)
    (hmh : ∀ i j, i ≤ j → j < m → h i ≤ h j)
    (hk : kc (fun x => cnt (fun i => min (h i) 15) m x) 15 = 2 ^ 15 + K)
    (htot : rs (fun x => cnt (fun i => min (h i) 15) m x) (15 + 1) ≤ 2 ^ 15)
    (h0 : cnt (fun i => min (h i) 15) m 0 = 0)
    (hcL : 0 < K → K + 1 ≤ cnt (fun i => min (h i) 15) m 15) :
    540 * scost w m (repairIter 15 K (fun x => cnt (fun i => min (h i) 15) m x)) 15 ≤
      540 * scost w m (fun x => cnt (fun i => min (h i) 15) m x) 15 + 2 * m * rs w m := by
  generalize hc : (fun i => min (h i) 15) = c at hk htot h0 hcL ⊢
  generalize hC : (fun x => cnt c m x) = C at hk htot ⊢
  have h0' : C 0 = 0 := by rw [← hC]; exact h0
  have hcL' : 0 < K → K + 1 ≤ C 15 := by rw [← hC]; exact hcL
  clear h0 hcL
  have hcm : ∀ i j, i ≤ j → j < m → c i ≤ c j := fun i j hij hj => by
    subst hc; have := hmh i j hij hj; dsimp only; omega
  have hc15 : ∀ i < m, c i ≤ 15 := fun i _ => by subst hc; exact Nat.min_le_right _ _
  have hm : rs C (15 + 1) = m := by subst hC; exact cnt_total hc15
  by_cases hK0 : K = 0
  · subst hK0; simp only [repairIter]; omega
  replace hcL' := hcL' (Nat.pos_of_ne_zero hK0)
  -- choose the level `β`
  have hkc1 : kc C 15 = rs (fun x => C x * uu 15 x) (15 + 1) + rs C (15 + 1) := by
    unfold kc; rw [← rs_add]; exact rs_congr (fun x _ => by rw [pow_eq_uu, Nat.mul_add, Nat.mul_one])
  have hkc2 : rs (fun x => C x * uu 15 x) (15 + 1) = P C 15 0 := by
    rw [rs_succ, uu_top, Nat.mul_zero, Nat.add_zero]; unfold P
    exact rs_congr (fun x _ => (ite_eq_left (Nat.zero_le x)).symm)
  have hkc : kc C 15 = P C 15 0 + rs C (15 + 1) := by rw [hkc1, hkc2]
  obtain ⟨β, hβ, hP1, hPβ⟩ := exists_level (P C 15) K (by omega) 15 (by rw [P_top]; omega)
  obtain ⟨i1, i2, i3, i4⟩ := repairIter_levels (L := 15) (by decide) hβ K C hk htot h0'
    (by omega) hPβ
  generalize hZ : repairIter 15 K C = Z at i1 i2 i3 i4 ⊢
  have hZ4 : P Z 15 (β + 1) + 1 ≤ uu 15 β := by
    rcases i4 with h | ⟨_, h⟩
    · exact h
    · omega
  have hsZ := P_split Z hβ
  have hsC := P_split C hβ
  have hmul : C β * uu 15 β = (C β - Z β) * uu 15 β + Z β * uu 15 β := by
    rw [← Nat.add_mul, Nat.sub_add_cancel i3]
  have hkey : (C β - Z β) * uu 15 β + P C 15 (β + 1) = K + P Z 15 (β + 1) := by omega
  have hmany := many_codes hβ hk (by omega) hP1
  rw [hm] at hmany
  have huu : uu 15 β + 2 ≤ m := by unfold uu at *; omega
  have hKm : K + 1 ≤ m := by
    have := le_rs (F := C) (n := 15 + 1) (i := 15) (by omega); omega
  -- totals of `Z`
  have hspec := repairIter_spec (L := 15) (by decide) K C hk htot h0' (by omega)
  rw [hZ] at hspec
  have hZm : ∀ t < 15, cum Z t ≤ m := fun t ht => by
    have := rs_mono_n Z (show t + 1 ≤ 15 + 1 by omega); unfold cum; omega
  have hCm : ∀ t < 15, cum C t ≤ m := fun t ht => by
    have := rs_mono_n C (show t + 1 ≤ 15 + 1 by omega); unfold cum; omega
  have hlow : ∀ t < 15, min (cum C t) (cum Z β) ≤ cum Z t := fun t _ => by
    by_cases htb : t < β
    · have : cum Z t = cum C t := rs_congr (fun x hx => i1 x (by omega))
      omega
    · have := rs_mono_n Z (show β + 1 ≤ t + 1 by omega); unfold cum at *; omega
  have hwin := scost_le_window (w := w) hZm hCm hlow
  have hcum : ∀ t, cum C t = rs (fun i => if c i ≤ t then 1 else 0) m := fun t => by
    subst hC; exact cum_cnt c m t
  have hG : cum Z β = rs (fun i => if c i ≤ β then 1 else 0) m - (C β - Z β) := by
    have e1 : cum Z β = rs C β + Z β := by
      unfold cum; rw [rs_succ, rs_congr (fun x hx => i1 x hx)]
    have e2 := hcum β
    unfold cum at e2; rw [rs_succ] at e2
    omega
  have hsum : rs (fun t => rs w (cum C t) - rs w (min (cum C t) (cum Z β))) 15 =
      rs (fun p => if cum Z β ≤ p then w p * (15 - c p) else 0) m := by
    rw [← windows_sum (L := 15) hc15]
    exact rs_congr (fun t _ => by rw [hcum t]; exact window_eq hcm)
  rw [hsum] at hwin
  have hpos : 540 * rs (fun p => if cum Z β ≤ p then w p * (15 - c p) else 0) m ≤
      rs w m * rs (fun p => if cum Z β ≤ p then uu 15 (c p) else 0) m := by
    rw [← rs_mul, ← rs_mul]; apply rs_le; intro p hp
    by_cases hg : cum Z β ≤ p
    · rw [ite_eq_left hg, ite_eq_left hg]; subst hc; exact pos_bound hH hp
    · rw [ite_eq_right hg, ite_eq_right hg]; omega
  have htail := tail_uu (a := C β - Z β) hcm hc15 (by rw [← hC]; exact Nat.sub_le _ _)
  rw [← hG] at htail
  subst hC
  have hfin : rs (fun p => if cum Z β ≤ p then uu 15 (c p) else 0) m ≤ 2 * m := by omega
  have := Nat.mul_le_mul_left (rs w m) hfin
  have e : rs w m * (2 * m) = 2 * m * rs w m := Nat.mul_comm _ _
  omega

/-- **Length-limited cost.** With final lengths `z` (monotone, `≤ 15`, length counts produced
by `repairIter` from the clamped Huffman counts), `540 * cost z ≤ 540 * cost h + 2 * m * Σ w`;
in particular `cost z ≤ cost h + 2 * Σ w` whenever `m ≤ 540`. -/
theorem limited_cost_le_two_weight {m K : Nat} {w h z : Nat → Nat} (hH : HuffLen m w h)
    (hmh : ∀ i j, i ≤ j → j < m → h i ≤ h j)
    (hmz : ∀ i j, i ≤ j → j < m → z i ≤ z j) (hzL : ∀ i < m, z i ≤ 15)
    (hZ : ∀ x, cnt z m x = repairIter 15 K (fun x => cnt (fun i => min (h i) 15) m x) x)
    (hk : kc (fun x => cnt (fun i => min (h i) 15) m x) 15 = 2 ^ 15 + K)
    (htot : rs (fun x => cnt (fun i => min (h i) 15) m x) (15 + 1) ≤ 2 ^ 15)
    (h0 : cnt (fun i => min (h i) 15) m 0 = 0)
    (hcL : 0 < K → K + 1 ≤ cnt (fun i => min (h i) 15) m 15) (hm : m ≤ 540) :
    cost w z m ≤ cost w h m + 2 * rs w m := by
  have e1 := cost_eq_scost (w := w) hmz hzL
  have e2 := cost_eq_scost (w := w) (d := fun i => min (h i) 15) (m := m) (L := 15)
    (fun i j hij hj => by have := hmh i j hij hj; omega) (fun i _ => Nat.min_le_right _ _)
  have hc := cost_clamp_le w h 15 m
  rw [scost_congr w m 15 hZ] at e1
  have hb := repair_scost_bound (w := w) hH hmh hk htot h0 hcL
  have h2 : 2 * m * rs w m ≤ 1080 * rs w m := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **`DynTreeNearOpt` conjunct with gap `2 * Σ f`.** The used symbols `ι 0, …, ι (m - 1)`
(`m ≤ 540`) carry Huffman depths `hd` and emitted lengths `len`, both monotone in `j`, where the
length counts of `len` are those of `gen_bitlen` (clamp to 15, `K` repair steps, `K` = Kraft
excess). Then `len` is within `2 * Σ f` of every Kraft-valid code with lengths `≤ 16`. -/
theorem nearOpt_two_weight {m N K : Nat} {ι f len hd : Nat → Nat}
    (hι : ∀ j < m, ι j < N) (hinj : ∀ i j, i < m → j < m → ι i = ι j → i = j)
    (hcov : ∀ v < N, f v ≠ 0 → ∃ j < m, ι j = v)
    (hH : HuffLen m (fun j => f (ι j)) hd)
    (hmh : ∀ i j, i ≤ j → j < m → hd i ≤ hd j)
    (hmz : ∀ i j, i ≤ j → j < m → len (ι i) ≤ len (ι j)) (hzL : ∀ j < m, len (ι j) ≤ 15)
    (hZ : ∀ x, cnt (fun j => len (ι j)) m x =
      repairIter 15 K (fun x => cnt (fun i => min (hd i) 15) m x) x)
    (hk : kc (fun x => cnt (fun i => min (hd i) 15) m x) 15 = 2 ^ 15 + K)
    (htot : rs (fun x => cnt (fun i => min (hd i) 15) m x) (15 + 1) ≤ 2 ^ 15)
    (h0 : cnt (fun i => min (hd i) 15) m 0 = 0)
    (hcL : 0 < K → K + 1 ≤ cnt (fun i => min (hd i) 15) m 15) (hm : m ≤ 540)
    (alt : Nat → Nat) (haltL : ∀ i < N, alt i ≤ 16)
    (hkr : rs (fun i => 2 ^ (16 - alt i)) N ≤ 2 ^ 16) :
    rs (fun i => f i * len i) N ≤ rs (fun i => f i * alt i) N + 2 * rs f N := by
  have hz := limited_cost_le_two_weight (z := fun j => len (ι j)) hH hmh hmz hzL hZ hk htot h0 hcL hm
  have hF : rs (fun j => f (ι j)) m ≤ rs f N := rs_comp_le (G := f) hι hinj
  have := nearOpt_of_limited (L := 16) hι hinj hcov hH hz alt haltL hkr
  omega

end Zlib.Proof.Math.RepairCost
