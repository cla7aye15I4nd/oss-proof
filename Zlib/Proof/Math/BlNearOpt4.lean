import Zlib.Proof.Math.BlNearOpt3
import Zlib.Proof.Math.HuffmanOpt3

/-!
# `BlTreeNearOpt` for the modelled bit-length tree (`Zlib.Proof.Math.BlNearOpt4`)

`bl_nearOpt`: the `DynTreeNearOpt`-shaped statement for `build_tree` with `max_length = 7`
(Huffman depths `hd` of the `m` used symbols `ι`, `gen_bitlen` clamp + `K` repair steps), for
total weight `Σ f ≤ 316`:

* `bl_nearOpt_half` (`m ≤ 15` used symbols): `2 Σ f · len ≤ 2 Σ f · alt + Σ f`;
* `bl_nearOpt_one` (`m ≤ 16` used symbols): `Σ f · len ≤ Σ f · alt + Σ f`;

against every comparison code `alt` with lengths `≤ 16` and Kraft sum `≤ 2 ^ 16` on the whole
`N`-symbol alphabet. Same interface as `RepairCost.nearOpt_two_weight` (the 15-bit trees).
-/

namespace Zlib.Proof.Math.BlNearOpt

open Zlib.Proof.Math.Trees Zlib.Proof.Math.HuffmanOpt Zlib.Proof.Math.RepairCost Zlib.Proof.Math.HuffmanOpt3

theorem fib_14' : fib 14 = 377 := by decide

theorem bl_nearOpt {k M m N K : Nat} {ι f len hd : Nat → Nat}
    (hexp : explore k M [] 1 2048 = true) (hmM : m ≤ M) (hm2 : 2 ≤ m)
    (hι : ∀ j < m, ι j < N) (hinj : ∀ i j, i < m → j < m → ι i = ι j → i = j)
    (hcov : ∀ v < N, f v ≠ 0 → ∃ j < m, ι j = v)
    (hH : HuffLen m (fun j => f (ι j)) hd) (hpos : ∀ j < m, 1 ≤ f (ι j))
    (hW : rs f N ≤ 316)
    (hmh : ∀ i j, i ≤ j → j < m → hd i ≤ hd j)
    (hmz : ∀ i j, i ≤ j → j < m → len (ι i) ≤ len (ι j)) (hzL : ∀ j < m, len (ι j) ≤ 7)
    (hZ : ∀ x, cnt (fun j => len (ι j)) m x =
      repairIter 7 K (fun x => cnt (fun i => min (hd i) 7) m x) x)
    (hk : kc (fun x => cnt (fun i => min (hd i) 7) m x) 7 = 2 ^ 7 + K)
    (alt : Nat → Nat) (haltL : ∀ i < N, alt i ≤ 16)
    (hkr : rs (fun i => 2 ^ (16 - alt i)) N ≤ 2 ^ 16) :
    k * rs (fun i => f i * len i) N ≤ k * rs (fun i => f i * alt i) N + rs f N := by
  have hW' : rs (fun j => f (ι j)) m ≤ rs f N := rs_comp_le (G := f) hι hinj
  have hfibL := huffLen_fib hH 1 (fun j hj => hpos j hj)
  have hd11 : ∀ i < m, hd i ≤ 11 := fun i hi => by
    have h1 := hfibL i hi
    have h2 : fib (hd i + 1) ≤ f (ι i) * fib (hd i + 1) := Nat.le_mul_of_pos_left _ (hpos i hi)
    have h3 : fib (hd i + 2) = fib (hd i) + fib (hd i + 1) := fib_add_two _
    apply Classical.byContradiction; intro hgt
    have := fib_mono (show 14 ≤ hd i + 2 by omega)
    rw [fib_14'] at this
    omega
  have hkr11 := huffLen_kraft hH 11 hd11 (by omega)
  have hd1 : ∀ i < m, 1 ≤ hd i := fun i hi => by
    apply Classical.byContradiction; intro h0
    have h0' : hd i = 0 := by omega
    obtain ⟨j, hj, hji⟩ : ∃ j < m, j ≠ i := ⟨if i = 0 then 1 else 0, by split <;> omega, by split <;> omega⟩
    have := rs_two_point (F := fun x => 2 ^ (11 - hd x)) (G := fun x => 2 ^ (11 - hd x)) m hi hj
      (Ne.symm hji) (fun _ _ _ _ => rfl)
    have hl := le_rs (F := fun x => 2 ^ (11 - hd x)) hi
    unfold kraft at hkr11
    have hsplit : rs (fun x => 2 ^ (11 - hd x)) m ≥ 2 ^ (11 - hd i) + 2 ^ (11 - hd j) := by
      have hle := rs_le (n := m) (F := fun x => (if x = i then 2 ^ (11 - hd i) else 0) +
        (if x = j then 2 ^ (11 - hd j) else 0)) (G := fun x => 2 ^ (11 - hd x)) (fun x _ => by
          by_cases e1 : x = i
          · subst e1; simp [hji.symm]
          · by_cases e2 : x = j
            · subst e2; simp [e1]
            · simp [e1, e2])
      rw [rs_add, rs_single, rs_single, ite_eq_left hi, ite_eq_left hj] at hle
      omega
    rw [h0'] at hsplit
    have : 1 ≤ 2 ^ (11 - hd j) := Nat.one_le_two_pow
    omega
  have hgap := repair_gap_of_explore (w := fun j => f (ι j)) (d := hd) (z := fun j => len (ι j))
    (W := rs (fun j => f (ι j)) m) hexp hmM hd1 hd11 hmh hkr11
    (fun i hi => by have := hfibL i hi; omega) hmz hzL hZ hk
  -- transfer to the whole alphabet
  have hv : Valid 16 (fun j => alt (ι j)) m :=
    ⟨fun j hj => haltL _ (hι j hj), Nat.le_trans (rs_comp_le (G := fun i => 2 ^ (16 - alt i)) hι hinj) hkr⟩
  have hopt := huffLen_opt hH hv
  unfold cost at hopt hgap
  rw [rs_comp_eq hι hinj hcov] at hopt hgap
  have := Nat.mul_le_mul_left k hopt
  omega

/-- `BlTreeNearOpt 1 2` shape (`≤ 15` used symbols). -/
theorem bl_nearOpt_half {m N K : Nat} {ι f len hd : Nat → Nat} (hm : m ≤ 15) (hm2 : 2 ≤ m)
    (hι : ∀ j < m, ι j < N) (hinj : ∀ i j, i < m → j < m → ι i = ι j → i = j)
    (hcov : ∀ v < N, f v ≠ 0 → ∃ j < m, ι j = v)
    (hH : HuffLen m (fun j => f (ι j)) hd) (hpos : ∀ j < m, 1 ≤ f (ι j)) (hW : rs f N ≤ 316)
    (hmh : ∀ i j, i ≤ j → j < m → hd i ≤ hd j)
    (hmz : ∀ i j, i ≤ j → j < m → len (ι i) ≤ len (ι j)) (hzL : ∀ j < m, len (ι j) ≤ 7)
    (hZ : ∀ x, cnt (fun j => len (ι j)) m x =
      repairIter 7 K (fun x => cnt (fun i => min (hd i) 7) m x) x)
    (hk : kc (fun x => cnt (fun i => min (hd i) 7) m x) 7 = 2 ^ 7 + K)
    (alt : Nat → Nat) (haltL : ∀ i < N, alt i ≤ 16)
    (hkr : rs (fun i => 2 ^ (16 - alt i)) N ≤ 2 ^ 16) :
    2 * rs (fun i => f i * len i) N ≤ 2 * rs (fun i => f i * alt i) N + rs f N :=
  bl_nearOpt explore_ok hm hm2 hι hinj hcov hH hpos hW hmh hmz hzL hZ hk alt haltL hkr

/-- `BlTreeNearOpt 1 1` shape (`≤ 16` used symbols). -/
theorem bl_nearOpt_one {m N K : Nat} {ι f len hd : Nat → Nat} (hm : m ≤ 16) (hm2 : 2 ≤ m)
    (hι : ∀ j < m, ι j < N) (hinj : ∀ i j, i < m → j < m → ι i = ι j → i = j)
    (hcov : ∀ v < N, f v ≠ 0 → ∃ j < m, ι j = v)
    (hH : HuffLen m (fun j => f (ι j)) hd) (hpos : ∀ j < m, 1 ≤ f (ι j)) (hW : rs f N ≤ 316)
    (hmh : ∀ i j, i ≤ j → j < m → hd i ≤ hd j)
    (hmz : ∀ i j, i ≤ j → j < m → len (ι i) ≤ len (ι j)) (hzL : ∀ j < m, len (ι j) ≤ 7)
    (hZ : ∀ x, cnt (fun j => len (ι j)) m x =
      repairIter 7 K (fun x => cnt (fun i => min (hd i) 7) m x) x)
    (hk : kc (fun x => cnt (fun i => min (hd i) 7) m x) 7 = 2 ^ 7 + K)
    (alt : Nat → Nat) (haltL : ∀ i < N, alt i ≤ 16)
    (hkr : rs (fun i => 2 ^ (16 - alt i)) N ≤ 2 ^ 16) :
    1 * rs (fun i => f i * len i) N ≤ 1 * rs (fun i => f i * alt i) N + rs f N :=
  bl_nearOpt explore_ok1 hm hm2 hι hinj hcov hH hpos hW hmh hmz hzL hZ hk alt haltL hkr

end Zlib.Proof.Math.BlNearOpt
