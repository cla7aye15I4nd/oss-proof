import Zlib.Proof.Math.HuffmanOpt3
import Zlib.Proof.Math.HuffFib

/-!
# A pure model of `build_tree` + `gen_bitlen` for any `max_length` (`Zlib.Proof.Math.HuffFib2`)

For the bit-length tree (`max_length = 7`, overflow repair possible) `BlTreeNearOpt` cannot come
from the gap-`0` conjunct of `BuildTreePost`. This file exports, for every `max_length = L`, the
pure facts of the final lengths that `HuffmanOpt3.nearOpt_two_of_mergeHist` derives internally for
`L = 15`, as the predicate `HfLimModel L N f len`:

* either fewer than two used symbols (`build_tree`'s dummy case): every used length is `≤ 1`;
* or the used symbols `ι 0, …, ι (m - 1)` (in heap-slot order, weights nonincreasing, lengths in
  `1 … L`) carry Huffman depths, and
  - no overflow: the lengths are at most some Huffman depths `hd` (`HuffLen`), or
  - overflow (`R ≥ 1` repair steps): `hd` monotone, lengths monotone, the length counts are
    `repairIter L R` of the clamped depth counts, Kraft excess `R` and `R + 1 ≤ #(clamped at L)`
    (the hypotheses of `RepairCost.nearOpt_two_weight` with `15` replaced by `L`).

`hf_limModelCore_of_mergeHist` is `nearOpt_two_of_mergeHist`'s proof for a general `L`.
-/

namespace Zlib.Proof.Math.HuffFib

open Zlib.Proof.Math.Trees Zlib.Proof.Math.HuffmanOpt Zlib.Proof.Math.HuffmanOpt2
  Zlib.Proof.Math.HuffmanOpt3

/-- The pure facts of the final `build_tree` lengths when at least two symbols are used. -/
def HfLimModelCore (L N : Nat) (f len : Nat → Nat) : Prop :=
  ∃ (m : Nat) (ι : Nat → Nat), 2 ≤ m ∧ m ≤ N ∧ (∀ j < m, ι j < N) ∧
    (∀ i j, i < m → j < m → ι i = ι j → i = j) ∧
    (∀ v < N, f v ≠ 0 → ∃ j < m, ι j = v) ∧ (∀ j < m, 1 ≤ f (ι j)) ∧
    (∀ j < m, 1 ≤ len (ι j) ∧ len (ι j) ≤ L) ∧
    (∀ j, j + 1 < m → f (ι (j + 1)) ≤ f (ι j)) ∧
    ((∃ hd : Nat → Nat, HuffLen m (fun j => f (ι j)) hd ∧ ∀ j < m, len (ι j) ≤ hd j) ∨
     (∃ (R : Nat) (hd : Nat → Nat), 0 < R ∧ HuffLen m (fun j => f (ι j)) hd ∧
       (∀ i j, i ≤ j → j < m → hd i ≤ hd j) ∧
       (∀ i j, i ≤ j → j < m → len (ι i) ≤ len (ι j)) ∧
       (∀ x, cnt (fun j => len (ι j)) m x =
         repairIter L R (fun x => cnt (fun i => min (hd i) L) m x) x) ∧
       kc (fun x => cnt (fun i => min (hd i) L) m x) L = 2 ^ L + R ∧
       cnt (fun i => min (hd i) L) m 0 = 0 ∧
       R + 1 ≤ cnt (fun i => min (hd i) L) m L))

/-- The facts of the final `build_tree` lengths for `max_length = L` (see the module doc). -/
def HfLimModel (L N : Nat) (f len : Nat → Nat) : Prop :=
  (∀ i < N, f i ≠ 0 → len i ≤ 1) ∨ HfLimModelCore L N f len

/-- `HuffmanOpt3.slot_depth` for any clamp `L`. -/
theorem hf_slot_depth {H : Nat → Nat} {hm J elems maxc L : Nat} (S : PShape H hm J elems maxc)
    {d cl : Nat → Nat} (Cd : Clamped H hm J elems 1000 d) (Cc : Clamped H hm J elems L cl) :
    ∀ i < 2 * J, d (H (hm + 1 + i)) ≤ i + 1 ∧ d (H (hm + 1 + i)) = d (dadP elems (hm + 1 + i)) + 1 ∧
      cl (H (hm + 1 + i)) = min (d (H (hm + 1 + i))) L := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have hm_eq := S.hm_eq; have hH : HEAP_SIZE = 573 := rfl
    obtain ⟨q, hq1, hq2, hqe⟩ := dad_slot S i hi
    have hsd := Cd.step i hi; have hsc := Cc.step i hi
    have hdad : d (dadP elems (hm + 1 + i)) ≤ i ∧
        cl (dadP elems (hm + 1 + i)) = min (d (dadP elems (hm + 1 + i))) L := by
      rw [← hqe]
      by_cases e : q = hm
      · subst e; rw [Cd.root, Cc.root]; omega
      · obtain ⟨h1, _, h3⟩ := ih (q - hm - 1) (by omega) (by omega)
        rw [show hm + 1 + (q - hm - 1) = q by omega] at h1 h3
        exact ⟨by omega, h3⟩
    rw [hsd, hsc]; omega

/-- **The pure model of `build_tree` + `gen_bitlen` (at least two used symbols, any `L ≥ 1`).**
Hypotheses as in `nearOpt_two_of_mergeHist`, with `15` replaced by `L`. -/
theorem hf_limModelCore_of_mergeHist {elems maxCode K hm L : Nat}
    {fw Hcur Hhi H' cl d f len blFinal : Nat → Nat} (hL1 : 1 ≤ L)
    (hh : MergeHist elems maxCode K (K - 1) fw Hcur Hhi) (hK2 : 2 ≤ K)
    (hmc : maxCode < elems) (hhm : hm = 573 - 2 * (K - 1) - 1)
    (hS : PShape H' hm (K - 1) elems maxCode) (hC : Clamped H' hm (K - 1) elems L cl)
    (hCd : Clamped H' hm (K - 1) elems 1000 d)
    (hH : ∀ q, hm < q → q < 573 → H' q = Hhi q) (hroot : H' hm = Hcur 1)
    (hleaf : ∀ u ≤ maxCode, fw u ≠ 0 → ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = u)
    (hleaf2 : ∀ q, hm < q → q < HEAP_SIZE → H' q ≤ maxCode → fw (H' q) ≠ 0)
    (hbl : blFinal = repairIter L (ovfC H' hm (K - 1) elems L cl / 2) (blC H' hm (K - 1) maxCode cl))
    (hbl0 : blFinal 0 = 0)
    (hcnt : ∀ b, 1 ≤ b → b ≤ L → rs (fun i => if len i = b then 1 else 0) (maxCode + 1) = blFinal b)
    (hlenL : ∀ i ≤ maxCode, len i ≤ L)
    (hlen_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = i) ↔ 1 ≤ len i)
    (hov0 : ovfC H' hm (K - 1) elems L cl = 0 →
      ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = i) → len i = cl i)
    (hmono : 0 < ovfC H' hm (K - 1) elems L cl →
      ∀ q1 q2, hm < q1 → q1 < q2 → q2 < HEAP_SIZE → H' q1 ≤ maxCode → H' q2 ≤ maxCode →
        len (H' q1) ≤ len (H' q2))
    (hf : ∀ u ≤ maxCode, f u = fw u) (hfz : ∀ u, maxCode < u → u < elems → f u = 0)
    (hW : rs f elems < 65536) :
    HfLimModelCore L elems f len := by
  obtain ⟨Hc, Hm, hca, hl1, hl2, hl3, hst⟩ := hh
  have hHS : HEAP_SIZE = 573 := rfl
  have hm_eq := hS.hm_eq
  let P : Nat → Nat := fun i => Hc 0 (i + 1)
  have hP : ∀ i < K, P i < elems := fun i hi => by
    have := (hl1 (i + 1) (by omega) (by omega)).1; show Hc 0 (i + 1) < elems; omega
  have hPinj : ∀ i j, i < K → j < K → P i = P j → i = j := fun i j hi hj e => by
    have := hl2 (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) e; omega
  have hcovP : ∀ v < elems, f v ≠ 0 → ∃ j < K, P j = v := by
    intro v hv hfv
    have hvm : v ≤ maxCode := by
      apply Classical.byContradiction; intro h; exact hfv (hfz v (by omega) hv)
    obtain ⟨i, h1, h2, e⟩ := hl3 v hvm (by rw [← hf v hvm]; exact hfv)
    exact ⟨i - 1, by omega, by show Hc 0 (i - 1 + 1) = v; rw [Nat.sub_add_cancel h1]; exact e⟩
  have hWeq : rs (fun i => fw (Hc 0 (i + 1))) K = rs f elems := by
    have := rs_comp_eq (G := fun _ => 1) hP hPinj hcovP
    rw [rs_congr (G := f) (fun v _ => Nat.mul_one _)] at this
    rw [← this]; apply rs_congr; intro i hi
    show fw (Hc 0 (i + 1)) = f (Hc 0 (i + 1)) * 1
    rw [Nat.mul_one, hf _ (hl1 (i + 1) (by omega) (by omega)).1]
  have hpos : ∀ i, 1 ≤ i → i ≤ K → 1 ≤ fw (Hc 0 i) := fun i h1 h2 => by
    have := (hl1 i h1 h2).2; omega
  have hfwd := fwd_weight (z := fun b => elems + b) Hc Hm
    (fun a ha => ⟨(hst a (by omega)).1.1, (hst a (by omega)).1.2.1, (hst a (by omega)).1.2.2.2.2.2⟩)
    hpos rfl (by rw [hWeq]; exact hW)
  have hnm : ∀ b, b + 1 < K → fw (elems + b) = fw (Hc b 1) + fw (Hm b 1) :=
    fun b hb => ((hfwd b (by omega)).2 hb).1
  have hsd := hf_slot_depth hS hCd hC
  have hdep1 : ∀ b, b + 1 < K → d (Hc b 1) = d (elems + b) + 1 := by
    intro b hb
    have h := (hsd (2 * (K - 1) - 1 - 2 * b) (by omega)).2.1
    rw [show hm + 1 + (2 * (K - 1) - 1 - 2 * b) = 572 - 2 * b by omega,
      hH _ (by omega) (by omega), (hst b (by omega)).2.1,
      show dadP elems (572 - 2 * b) = elems + b by unfold dadP; omega] at h
    exact h
  have hdep2 : ∀ b, b + 1 < K → d (Hm b 1) = d (elems + b) + 1 := by
    intro b hb
    have h := (hsd (2 * (K - 1) - 2 - 2 * b) (by omega)).2.1
    rw [show hm + 1 + (2 * (K - 1) - 2 - 2 * b) = 571 - 2 * b by omega,
      hH _ (by omega) (by omega), (hst b (by omega)).2.2,
      show dadP elems (571 - 2 * b) = elems + b by unfold dadP; omega] at h
    exact h
  have hroot' : d (Hc (K - 1) 1) = 0 := by rw [hca, ← hroot]; exact hCd.root
  have hHL : HuffLen K (fun i => fw (Hc 0 (i + 1))) (fun i => d (Hc 0 (i + 1))) :=
    huffLen_loop (z := fun b => elems + b) Hc Hm (by omega) (fun a ha => by
      obtain ⟨⟨p1, p2, _, m1, m2, _⟩, _, _⟩ := hst a (by omega)
      exact ⟨p1, p2, m1, m2, hnm a ha, hdep1 a ha, hdep2 a ha⟩) hroot'
  obtain ⟨sl, hsl1, hsl2, hsl3⟩ := leaf_enum (H := H') (maxc := maxCode) (show hm < 573 by omega)
  let m := rk H' hm maxCode 573
  have hsl1' : ∀ j < m, hm < sl j ∧ sl j < 573 ∧ H' (sl j) ≤ maxCode :=
    fun j hj => ⟨(hsl1 j hj).1, (hsl1 j hj).2.1, (hsl1 j hj).2.2.1⟩
  have hsl3' : ∀ q, hm < q → q < 573 → H' q ≤ maxCode → ∃ j < m, sl j = q :=
    fun q h1 h2 h3 => ⟨_, (hsl3 q h1 h2 h3).1, (hsl3 q h1 h2 h3).2⟩
  let ι : Nat → Nat := fun j => H' (sl j)
  have hι : ∀ j < m, ι j < elems := fun j hj => by have := (hsl1' j hj).2.2; show H' (sl j) < elems; omega
  have hιinj : ∀ i j, i < m → j < m → ι i = ι j → i = j := by
    intro i j hi hj e
    have a1 := hsl1' i hi; have a2 := hsl1' j hj
    have := hS.inj (sl i) (sl j) (by omega) (by omega) (by omega) (by omega) e
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hsl2 i j h hj; omega
    · have := hsl2 j i h hi; omega
  have hιleaf : ∀ u ≤ maxCode, fw u ≠ 0 → ∃ j < m, ι j = u := by
    intro u hu hnz
    obtain ⟨q, h1, h2, e⟩ := hleaf u hu hnz
    obtain ⟨j, hj, ej⟩ := hsl3' q h1 h2 (by rw [e]; exact hu)
    exact ⟨j, hj, by show H' (sl j) = u; rw [ej, e]⟩
  have hιcov : ∀ v < elems, f v ≠ 0 → ∃ j < m, ι j = v := by
    intro v hv hfv
    have hvm : v ≤ maxCode := by
      apply Classical.byContradiction; intro h; exact hfv (hfz v (by omega) hv)
    exact hιleaf v hvm (by rw [← hf v hvm]; exact hfv)
  have hτex : ∀ i, ∃ j, i < K → j < m ∧ ι j = P i := by
    intro i
    by_cases hi : i < K
    · have hl := hl1 (i + 1) (by omega) (by omega)
      obtain ⟨j, hj, e⟩ := hιleaf _ hl.1 hl.2
      exact ⟨j, fun _ => ⟨hj, e⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice hτex
  have hτinj : ∀ i j, i < K → j < K → τ i = τ j → i = j := fun i j hi hj e => by
    apply hPinj i j hi hj; rw [← (hτ i hi).2, ← (hτ j hj).2, e]
  have hKm : K ≤ m := inj_le (fun i hi => (hτ i hi).1) hτinj
  have hσex : ∀ j, ∃ i, j < m → i < K ∧ P i = ι j := by
    intro j
    by_cases hj : j < m
    · have a := hsl1' j hj
      obtain ⟨i, h1, h2, e⟩ := hl3 (ι j) a.2.2 (hleaf2 _ a.1 (by omega) a.2.2)
      exact ⟨i - 1, fun _ => ⟨by omega, by show Hc 0 (i - 1 + 1) = ι j; rw [Nat.sub_add_cancel h1]; exact e⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  obtain ⟨σ, hσ⟩ := Classical.axiomOfChoice hσex
  have hmK : m ≤ K := inj_le (fun j hj => (hσ j hj).1) (fun i j hi hj e => by
    apply hιinj i j hi hj; rw [← (hσ i hi).2, ← (hσ j hj).2, e])
  have hmeq : m = K := by omega
  have hHι : HuffLen m (fun j => f (ι j)) (fun j => d (ι j)) := by
    rw [hmeq]
    refine HuffLen.perm τ (fun i hi => by have := (hτ i hi).1; omega) hτinj
      (hHL.congr _ _ (fun i hi => ?_) (fun i hi => ?_))
    · show fw (P i) = f (ι (τ i)); rw [(hτ i hi).2, hf _ (hl1 (i + 1) (by omega) (by omega)).1]
    · show d (P i) = d (ι (τ i)); rw [(hτ i hi).2]
  have hstepw := slot_weight_step (H := H') Hc Hm (fun b hb => hst b hb) hnm (by omega) (by omega) hH
  have hw : ∀ j, j + 1 < m → f (ι (j + 1)) ≤ f (ι j) := by
    intro j hj
    have a1 := hsl1' j (by omega); have a2 := hsl1' (j + 1) hj
    have hlt := hsl2 j (j + 1) (by omega) hj
    have := slot_weight_mono hstepw (sl (j + 1) - sl j) (sl j) a1.1 (by omega)
    rw [show sl j + (sl (j + 1) - sl j) = sl (j + 1) by omega] at this
    show f (H' (sl (j + 1))) ≤ f (H' (sl j))
    rw [hf _ a2.2.2, hf _ a1.2.2]; exact this
  have hdι : ∀ j < m, 1 ≤ d (ι j) ∧ d (ι j) ≤ 1000 ∧ cl (ι j) = min (d (ι j)) L := by
    intro j hj
    have a := hsl1' j hj
    have h := hsd (sl j - hm - 1) (by omega)
    rw [show hm + 1 + (sl j - hm - 1) = sl j by omega] at h
    show 1 ≤ d (H' (sl j)) ∧ d (H' (sl j)) ≤ 1000 ∧ cl (H' (sl j)) = min (d (H' (sl j))) L
    exact ⟨by omega, by omega, h.2.2⟩
  have hlenι : ∀ j < m, 1 ≤ len (ι j) ∧ len (ι j) ≤ L := fun j hj => by
    have a := hsl1' j hj
    exact ⟨(hlen_iff _ a.2.2).mp ⟨sl j, a.1, by omega, rfl⟩, hlenL _ a.2.2⟩
  have hfpos : ∀ j < m, 1 ≤ f (ι j) := fun j hj => by
    have a := hsl1' j hj
    have := hleaf2 _ a.1 (by omega) a.2.2
    show 1 ≤ f (H' (sl j)); rw [hf _ a.2.2]; omega
  have hmN : m ≤ elems := inj_le hι hιinj
  refine ⟨m, ι, by omega, hmN, hι, hιinj, hιcov, hfpos, hlenι, hw, ?_⟩
  have hm1 : 1 ≤ m := by omega
  by_cases hov : ovfC H' hm (K - 1) elems L cl = 0
  · refine Or.inl ⟨fun j => d (ι j), hHι, fun j hj => ?_⟩
    have a := hsl1' j hj
    show len (H' (sl j)) ≤ d (H' (sl j))
    rw [hov0 hov _ a.2.2 ⟨sl j, a.1, by omega, rfl⟩, (hdι j hj).2.2]; exact Nat.min_le_left _ _
  · refine Or.inr ?_
    obtain ⟨hd', hHd', hd'L, hd'mono, hd'cnt⟩ := huffLen_sort (Lb := 1000) hw hm1 _ (fun j => d (ι j)) rfl hHι
      (fun j hj => (hdι j hj).2.1)
    have hleafcnt := leaf_cnt (m := m) hS hsl1' hsl2 hsl3'
    have hCNT : ∀ x, cnt (fun i => min (hd' i) L) m x = blC H' hm (K - 1) maxCode cl x := by
      intro x
      rw [hd'cnt (fun y => min y L) x]
      rw [show cnt (fun i => min (d (ι i)) L) m x = cnt (fun i => cl (H' (sl i))) m x from by
        unfold cnt; exact rs_congr (fun i hi => by
          show (if min (d (H' (sl i))) L = x then 1 else 0) = (if cl (H' (sl i)) = x then 1 else 0)
          simp only [show cl (H' (sl i)) = min (d (H' (sl i))) L from (hdι i hi).2.2])]
      rw [hleafcnt cl x]; rfl
    have hovp : 0 < ovfC H' hm (K - 1) elems L cl := by omega
    obtain ⟨hev, hbtop⟩ := blC_top hS hC hL1
    have hex := Zlib.Proof.Math.Trees.exactC_pos hS hC hL1 hovp
    have hkr := kraft_clamped hS hC hL1
    rw [kraftC_eq hS hC] at hkr
    have hfun : (fun x => cnt (fun i => min (hd' i) L) m x) = blC H' hm (K - 1) maxCode cl := funext hCNT
    have hT : ∀ v ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = v) ↔
        ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = v := fun _ _ => Iff.rfl
    have hZ : ∀ x, cnt (fun j => len (ι j)) m x =
        repairIter L (ovfC H' hm (K - 1) elems L cl / 2) (fun x => cnt (fun i => min (hd' i) L) m x) x := by
      intro x
      rw [hfun, ← hbl]
      by_cases hx0 : x = 0
      · subst hx0; rw [hbl0]; unfold cnt
        exact rs_eq_zero (fun j hj => by
          have : 1 ≤ len (H' (sl j)) ∧ len (H' (sl j)) ≤ L := hlenι j hj; show (if len (H' (sl j)) = 0 then (1 : Nat) else 0) = 0
          rw [ite_eq_right (by omega)])
      · by_cases hxL : x ≤ L
        · rw [← hcnt x (by omega) hxL, hleafcnt len x]
          classical
          have h1 := hS.leaf_sum (fun v => ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = v) hT
            (fun v => if len v = x then 1 else 0)
          rw [rs_congr (G := fun i => if H' (hm + 1 + i) ≤ maxCode then
              (fun v => if len v = x then 1 else 0) (H' (hm + 1 + i)) else 0) (fun i _ => by
            by_cases a : H' (hm + 1 + i) ≤ maxCode
            · by_cases b : len (H' (hm + 1 + i)) = x
              · simp [a, b]
              · simp [a, b]
            · simp [a]), h1]
          apply rs_congr; intro v hv
          by_cases hex : ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = v
          · rw [ite_eq_left hex]
          · rw [ite_eq_right hex]
            have : len v = 0 := by
              exact Nat.eq_zero_of_not_pos (fun h => hex ((hlen_iff v (by omega)).mpr h))
            rw [ite_eq_right (by omega)]
        · rw [hbl, repairIter_high' hL1 (by omega)]
          unfold cnt blC
          rw [rs_eq_zero (fun j hj => by
              have : 1 ≤ len (H' (sl j)) ∧ len (H' (sl j)) ≤ L := hlenι j hj; show (if len (H' (sl j)) = x then (1 : Nat) else 0) = 0
              rw [ite_eq_right (by omega)]),
            rs_eq_zero (fun i hi => by
              have := hC.le_all hS (hm + 1 + i) (by omega) (by omega)
              rw [ite_eq_right (by omega)])]
    have hblC0 : blC H' hm (K - 1) maxCode cl 0 = 0 := by
      unfold blC
      exact rs_eq_zero (fun i hi => by
        have h := hsd i hi
        rw [ite_eq_right (by omega)])
    have hp2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
    refine ⟨ovfC H' hm (K - 1) elems L cl / 2, hd', by omega, hHd', mono_of_adj hd'mono,
      fun i j hij hj => ?_, hZ, by rw [hfun]; omega, by rw [hCNT]; exact hblC0,
      by rw [hCNT]; omega⟩
    by_cases e : i = j
    · subst e; exact Nat.le_refl _
    · have a1 := hsl1' i (by omega); have a2 := hsl1' j hj
      exact hmono hovp _ _ a1.1 (hsl2 i j (by omega) hj) (by omega) a1.2.2 a2.2.2

end Zlib.Proof.Math.HuffFib
