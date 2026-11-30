import Zlib.Proof.Math.RepairCost

/-!
# Toward `BlTreeNearOpt 1 2`: exact cost of one overflow-repair step (`Zlib.Proof.Math.BlNearOpt`)

`RepairCost.repairStep_scost` bounds one `gen_bitlen` repair step by one weight. For the
bit-length tree (`max_length = 7`, ≤ 19 symbols) that route is too coarse (script: its bound
reaches `0.59 · W`, above the `0.53 · W` the certificates tolerate). The exact change credits the
leaf that moves up from level `L` to level `b + 1`:

`repairStep_scost_exact`: with `b = deepest c (L - 1)` and `T = #{len ≤ L - 1}` (`T < m`),
`scost (repairStep c) + (L - 1 - b) · w T = scost c + w (T - 1)`.

With this credit and the clamp savings the bound is `≤ 0.42 · W` on script-searched inputs.
(The aggregate bound is proved differently, by a checked enumeration: `Math.BlNearOpt2-4`.)
-/

namespace Zlib.Proof.Math.BlNearOpt

open Zlib.Proof.Math.Trees Zlib.Proof.Math.HuffmanOpt Zlib.Proof.Math.RepairCost

theorem cum_const_above (c : Nat → Nat) (L : Nat) :
    ∀ t, deepest c (L - 1) ≤ t → t ≤ L - 1 → cum c t = cum c (L - 1) := by
  intro t h1 h2
  unfold cum
  have e := rs_split c (t + 1) (L - 1 - t)
  have z : rs (fun i => c (t + 1 + i)) (L - 1 - t) = 0 :=
    rs_eq_zero (fun i hi => deepest_gap c (L - 1) (t + 1 + i) (by omega) (by omega))
  rw [show t + 1 + (L - 1 - t) = L - 1 + 1 by omega, z, Nat.add_zero] at e
  exact e.symm

/-- **Exact cost of one repair step** (no capping: `#{len ≤ L - 1} < m`). -/
theorem repairStep_scost_exact (w : Nat → Nat) (m : Nat) (c : Nat → Nat) (L : Nat) (hL : 1 ≤ L)
    (hcb : 1 ≤ c (deepest c (L - 1))) (hcL : 1 ≤ c L) (hTm : cum c (L - 1) < m) :
    scost w m (repairStep L c) L + (L - 1 - deepest c (L - 1)) * w (cum c (L - 1)) =
      scost w m c L + w (cum c (L - 1) - 1) := by
  have hbL : deepest c (L - 1) < L := by have := deepest_le c (L - 1); omega
  have hb1 := deepest_le c (L - 1)
  have hcum1 : 1 ≤ cum c (deepest c (L - 1)) := by
    have := le_rs (F := c) (n := deepest c (L - 1) + 1) (i := deepest c (L - 1)) (by omega)
    unfold cum; omega
  have hT : cum c (deepest c (L - 1)) = cum c (L - 1) := cum_deepest c (L - 1)
  have hle : ∀ t < L, cum c t ≤ cum c (L - 1) := fun t ht =>
    rs_mono_n c (show t + 1 ≤ L - 1 + 1 by omega)
  unfold scost
  have key : ∀ t < L, (rs w m - rs w (min (cum (repairStep L c) t) m)) +
      (if deepest c (L - 1) + 1 ≤ t then w (cum c (L - 1)) else 0) =
      (rs w m - rs w (min (cum c t) m)) +
        (if t = deepest c (L - 1) then w (cum c (L - 1) - 1) else 0) := by
    intro t ht
    have hr := repairStep_cum c L hL hcb hcL t ht
    have hct := hle t ht
    by_cases h1 : deepest c (L - 1) ≤ t
    · have hcc := cum_const_above c L t h1 (by omega)
      by_cases h2 : deepest c (L - 1) + 1 ≤ t
      · rw [ite_eq_left h1, ite_eq_left h2] at hr
        rw [ite_eq_left h2, ite_eq_right (show ¬ t = deepest c (L - 1) by omega), Nat.add_zero]
        rw [hcc] at hr ⊢
        have e1 : cum (repairStep L c) t = cum c (L - 1) + 1 := by omega
        rw [e1, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), rs_succ]
        have := rs_mono_n w (show cum c (L - 1) + 1 ≤ m by omega)
        rw [rs_succ] at this
        omega
      · rw [ite_eq_left h1, ite_eq_right h2] at hr
        have ht' : t = deepest c (L - 1) := by omega
        rw [ite_eq_right h2, ite_eq_left ht', Nat.add_zero]
        rw [hcc] at hr ⊢
        have e1 : cum (repairStep L c) t + 1 = cum c (L - 1) := by omega
        rw [Nat.min_eq_left (show cum (repairStep L c) t ≤ m by omega), Nat.min_eq_left (by omega)]
        have hs := rs_succ w (cum (repairStep L c) t)
        rw [e1] at hs
        rw [show cum c (L - 1) - 1 = cum (repairStep L c) t by omega]
        have := rs_mono_n w (show cum c (L - 1) ≤ m by omega)
        omega
    · rw [ite_eq_right h1, ite_eq_right (show ¬ deepest c (L - 1) + 1 ≤ t by omega)] at hr
      rw [ite_eq_right (show ¬ deepest c (L - 1) + 1 ≤ t by omega),
        ite_eq_right (show ¬ t = deepest c (L - 1) by omega)]
      have e : cum (repairStep L c) t = cum c t := by omega
      rw [e]
  have h := rs_congr key
  rw [rs_add, rs_add, rs_single, ite_eq_left hbL] at h
  have hcount : rs (fun t => if deepest c (L - 1) + 1 ≤ t then w (cum c (L - 1)) else 0) L =
      (L - 1 - deepest c (L - 1)) * w (cum c (L - 1)) := by
    have e := rs_split (fun t => if deepest c (L - 1) + 1 ≤ t then w (cum c (L - 1)) else 0)
      (deepest c (L - 1) + 1) (L - 1 - deepest c (L - 1))
    rw [show deepest c (L - 1) + 1 + (L - 1 - deepest c (L - 1)) = L by omega] at e
    rw [e, rs_eq_zero (fun t ht => ite_eq_right (by omega)), Nat.zero_add,
      rs_congr (G := fun _ => w (cum c (L - 1))) (fun t _ => ite_eq_left (by omega)), rs_const,
      Nat.mul_comm]
  rw [hcount] at h
  exact h

theorem fib_10 : fib 10 = 55 := by decide

/-- **No overflow below weight 55**: Huffman depths of positive weights with total `< 55` are
`≤ 7` (`huffLen_fib`, `fib 10 = 55`), so `gen_bitlen` with `max_length = 7` keeps them and the
bit-length tree is then exactly optimal (gap `0`). -/
theorem huffLen_depth_le_7 {m : Nat} {w d : Nat → Nat} (h : HuffLen m w d)
    (hpos : ∀ i < m, 1 ≤ w i) (hW : rs w m < 55) : ∀ i < m, d i ≤ 7 := by
  intro i hi
  have h1 := huffLen_fib h 1 hpos i hi
  have h2 : fib (d i + 1) ≤ w i * fib (d i + 1) := Nat.le_mul_of_pos_left _ (hpos i hi)
  have h3 : fib (d i + 2) = fib (d i) + fib (d i + 1) := fib_add_two _
  apply Classical.byContradiction; intro hgt
  have := fib_mono (show 10 ≤ d i + 2 by omega)
  rw [fib_10] at this
  omega

end Zlib.Proof.Math.BlNearOpt
