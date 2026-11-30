import Zlib.Proof.Math.BlNearOpt2
import Zlib.Proof.Math.RepairCost2

/-!
# The bit-length tree gap `≤ W / 2` (`Zlib.Proof.Math.BlNearOpt3`)

`repair_gap_of_explore`: for `m ≤ M` symbols (`M = 15`, factor `k = 2`; `M = 16`, `k = 1`) with depths `d` (monotone in the symbol order,
in `[1, 11]`, Kraft-complete at scale `2 ^ 11`) and weights `w` with
`w i · fib (d i + 1) ≤ W` (`huffLen_fib`), the lengths `z` produced by `gen_bitlen`'s clamp to 7
and `K` overflow-repair steps (monotone, `≤ 7`, counts `repairIter 7 K (clamped counts)`, `K` the
Kraft excess) cost at most `W / k` more: `k · cost w z ≤ k · cost w d + W`.
Proof: `z ≤ lvlAt` position by position, the positive excess is bounded with the Fibonacci caps,
and the resulting finite inequality over depth profiles is `explore_ok` (kernel evaluation).
-/

namespace Zlib.Proof.Math.BlNearOpt

open Zlib.Proof.Math.Trees Zlib.Proof.Math.HuffmanOpt Zlib.Proof.Math.RepairCost


theorem rs_eq_sum_range (F : Nat → Nat) : ∀ m, rs F m = ((List.range m).map F).sum
  | 0 => rfl
  | m + 1 => by
    rw [rs_succ, List.range_succ, List.map_append, List.sum_append, rs_eq_sum_range F m]; simp

/-- One term of `excessSum`. -/
def exT (c : Nat → Nat) (p x : Nat) : Nat := if x < lvlAt c p then (lvlAt c p - x) * kq x else 0

theorem excessSum_range (c d : Nat → Nat) : ∀ k p,
    excessSum c p ((List.range' p k).map d) = rs (fun i => exT c (p + i) (d (p + i))) k
  | 0, p => by simp [excessSum]
  | k + 1, p => by
    rw [List.range'_succ, List.map_cons, excessSum, excessSum_range c d k (p + 1), rs_shift]
    simp only [exT, Nat.add_zero]
    congr 1
    exact rs_congr (fun i _ => by rw [show p + 1 + i = p + (i + 1) by omega])

theorem pairwise_map_range' {d : Nat → Nat} {m : Nat} (hmono : ∀ i j, i ≤ j → j < m → d i ≤ d j) :
    ∀ k p, p + k ≤ m → ((List.range' p k).map d).Pairwise (· ≤ ·)
  | 0, _, _ => by simp
  | k + 1, p, h => by
    rw [List.range'_succ, List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, pairwise_map_range' hmono k (p + 1) (by omega)⟩
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.mem_range'_1] at hj
    exact hmono p j (by omega) (by omega)

theorem clampCnt_range (d : Nat → Nat) (b : Nat) :
    ∀ m, clampCnt ((List.range m).map d) b = cnt (fun i => min (d i) 7) m b
  | 0 => by simp [clampCnt, cnt]
  | m + 1 => by
    rw [List.range_succ, List.map_append]
    unfold clampCnt at *
    rw [List.filter_append, List.length_append]
    have ih := clampCnt_range d b m
    unfold clampCnt at ih
    rw [ih]
    unfold cnt; rw [rs_succ]
    by_cases h : min (d m) 7 = b <;> simp [h]

theorem kq_mul_fib_aux : ∀ x, x < 12 → 1 ≤ x → kq x * fib (x + 1) = PP := by decide

theorem kq_mul_fib (x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ 11) : kq x * fib (x + 1) = PP :=
  kq_mul_fib_aux x (by omega) h1

/-- **The bit-length repair gap, from a checked enumeration** `explore k M` (`m ≤ M`):
`k · cost w z ≤ k · cost w d + W`. -/
theorem repair_gap_of_explore {k M m K W : Nat} {w d z : Nat → Nat}
    (hexp : explore k M [] 1 2048 = true) (hm : m ≤ M)
    (hd1 : ∀ i < m, 1 ≤ d i) (hd11 : ∀ i < m, d i ≤ 11)
    (hdmono : ∀ i j, i ≤ j → j < m → d i ≤ d j)
    (hkr : kraft 11 d m = 2 ^ 11)
    (hfib : ∀ i < m, w i * fib (d i + 1) ≤ W)
    (hzmono : ∀ i j, i ≤ j → j < m → z i ≤ z j) (hz7 : ∀ i < m, z i ≤ 7)
    (hZ : ∀ x, cnt z m x = repairIter 7 K (fun x => cnt (fun i => min (d i) 7) m x) x)
    (hk : kc (fun x => cnt (fun i => min (d i) 7) m x) 7 = 2 ^ 7 + K) :
    k * cost w z m ≤ k * cost w d m + W := by
  let ds := (List.range m).map d
  -- the finite check applies to `ds`
  have hsorted : ds.Pairwise (· ≤ ·) := by
    have := pairwise_map_range' hdmono m 0 (by omega)
    rwa [← List.range_eq_range'] at this
  have hrng : ∀ e ∈ ds, 1 ≤ e ∧ e ≤ 11 := fun e he => by
    rw [List.mem_map] at he
    obtain ⟨j, hj, rfl⟩ := he
    rw [List.mem_range] at hj
    exact ⟨hd1 j hj, hd11 j hj⟩
  have hks : kraftSum ds = 2048 := by
    have e : kraftSum ds = rs (fun i => 2 ^ (11 - d i)) m := by
      unfold kraftSum; rw [rs_eq_sum_range, List.map_map]; rfl
    rw [e]; unfold kraft at hkr; rw [hkr]
  have hchk : checkList k ds = true := by
    have := explore_sound k ds M [] 1 2048 hexp hsorted hrng hks (by simp [ds]; omega)
    simpa using this
  unfold checkList at hchk
  -- the counts of `ds` are the clamped counts; the excess is `K`
  have hcl : clampCnt ds = fun x => cnt (fun i => min (d i) 7) m x :=
    funext (fun b => clampCnt_range d b m)
  have hc0 : cnt (fun i => min (d i) 7) m 0 = 0 :=
    cnt_zero (fun i hi => by have := hd1 i hi; omega)
  have hex : excessL ds = K := by
    unfold excessL; rw [hcl]
    dsimp only
    simp only [kc, rs_succ, rs_zero, hc0] at hk
    simp only [Nat.reducePow, Nat.reduceSub] at hk
    omega
  have hfin : finalCnt ds = repairIter 7 K (fun x => cnt (fun i => min (d i) 7) m x) := by
    unfold finalCnt; rw [hex, hcl]
  generalize hc : finalCnt ds = c at hchk hfin
  -- z is bounded by the level of its position
  have hzc : ∀ i < m, ∀ t, i < cum c t → z i ≤ t := fun i hi t ht => by
    have hp := (prefix_iff hzmono hi (t := t)).2
    apply hp
    have e := cum_cnt z m t
    have e2 : (fun x => cnt z m x) = c := by funext x; rw [hZ x, hfin]
    rw [e2] at e; rw [← e]; exact ht
  have hzl : ∀ i < m, z i ≤ lvlAt c i := fun i hi => by
    unfold lvlAt
    split
    · exact hzc i hi 1 (by assumption)
    split
    · exact hzc i hi 2 (by assumption)
    split
    · exact hzc i hi 3 (by assumption)
    split
    · exact hzc i hi 4 (by assumption)
    split
    · exact hzc i hi 5 (by assumption)
    split
    · exact hzc i hi 6 (by assumption)
    · exact hz7 i hi
  -- pointwise bounds
  let δ : Nat → Nat := fun i => if d i < lvlAt c i then lvlAt c i - d i else 0
  have hpt1 : ∀ i < m, w i * z i ≤ w i * d i + w i * δ i := fun i hi => by
    rw [← Nat.mul_add]; apply Nat.mul_le_mul_left
    have := hzl i hi
    show z i ≤ d i + (if d i < lvlAt c i then lvlAt c i - d i else 0)
    split <;> omega
  have hpt2 : ∀ i < m, PP * (w i * δ i) ≤ W * exT c i (d i) := fun i hi => by
    have hkq := kq_mul_fib (d i) (hd1 i hi) (hd11 i hi)
    show PP * (w i * (if d i < lvlAt c i then lvlAt c i - d i else 0)) ≤
      W * (if d i < lvlAt c i then (lvlAt c i - d i) * kq (d i) else 0)
    split
    · rw [← hkq]
      have h1 := Nat.mul_le_mul_right ((lvlAt c i - d i) * kq (d i)) (hfib i hi)
      have e1 : kq (d i) * fib (d i + 1) * (w i * (lvlAt c i - d i)) =
          w i * fib (d i + 1) * ((lvlAt c i - d i) * kq (d i)) := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      rw [e1]; exact h1
    · simp
  -- sums
  have hs1 : cost w z m ≤ cost w d m + rs (fun i => w i * δ i) m := by
    unfold cost; rw [← rs_add]; exact rs_le hpt1
  have hs2 : PP * rs (fun i => w i * δ i) m ≤ W * rs (fun i => exT c i (d i)) m := by
    rw [← rs_mul, ← rs_mul]; exact rs_le hpt2
  have hes : excessSum c 0 ds = rs (fun i => exT c i (d i)) m := by
    have := excessSum_range c d m 0
    simp only [Nat.zero_add] at this
    rw [← List.range_eq_range'] at this
    exact this
  have hchk' : k * excessSum c 0 ds ≤ PP := by
    exact Nat.le_of_ble_eq_true hchk
  rw [hes] at hchk'
  have h3 : PP * (k * rs (fun i => w i * δ i) m) ≤ PP * W :=
    calc PP * (k * rs (fun i => w i * δ i) m) = k * (PP * rs (fun i => w i * δ i) m) := by
          rw [Nat.mul_left_comm]
      _ ≤ k * (W * rs (fun i => exT c i (d i)) m) := Nat.mul_le_mul_left k hs2
      _ = W * (k * rs (fun i => exT c i (d i)) m) := by rw [Nat.mul_left_comm]
      _ ≤ W * PP := Nat.mul_le_mul_left W hchk'
      _ = PP * W := Nat.mul_comm _ _
  have h5 := Nat.le_of_mul_le_mul_left h3 (by decide : 0 < PP)
  have h6 := Nat.mul_le_mul_left k hs1
  rw [Nat.mul_add] at h6
  omega

end Zlib.Proof.Math.BlNearOpt
