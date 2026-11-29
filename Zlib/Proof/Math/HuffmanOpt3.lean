import Zlib.Proof.Math.HuffmanOpt2
import Zlib.Proof.Math.RepairCost2

/-!
# Length-limited near-optimality of `build_tree` + `gen_bitlen` (`Zlib.Proof.Math.HuffmanOpt3`)

Pure glue for the general (overflow-possible) case of `DynTreeNearOpt`:

1. `huffLen_kraft`, `huffLen_swap`, `huffLen_sort`: Huffman depths on weights that are
   nonincreasing in the symbol order can be rearranged (swapping only equal weights) into a
   nondecreasing Huffman depth assignment with the same length counts.
-/

namespace Zlib.Proof.Math.HuffmanOpt3

open Zlib.Proof.Math.Trees Zlib.Proof.Math.HuffmanOpt Zlib.Proof.Math.HuffmanOpt2

/-! ## 1. Sorting Huffman depths along nonincreasing weights -/

theorem huffLen_kraft {m : Nat} {w d : Nat → Nat} (h : HuffLen m w d) :
    ∀ L, (∀ i < m, d i ≤ L) → 1 ≤ m → kraft L d m = 2 ^ L := by
  induction h with
  | base0 => intro _ _ h; omega
  | @base1 w d hd => intro L _ _; simp [kraft, rs_succ, hd]
  | @merge m w d d' h01 hmin hd0 hd1 hds _ ih =>
    intro L hL _
    have h0 := hL 0 (by omega)
    have ih' := ih L (fun i hi => by
      by_cases e : i = 0
      · subst e; omega
      · have := hds (i - 1) (by omega); rw [show i - 1 + 1 = i by omega] at this
        have := hL (i - 1 + 2) (by omega); omega) (by omega)
    unfold kraft at ih' ⊢
    rw [rs_shift2, rs_shift] at *
    have e : rs (fun i => 2 ^ (L - d (i + 2))) m = rs (fun i => 2 ^ (L - d' (i + 1))) m :=
      rs_congr (fun i hi => by rw [hds i hi])
    have hp : 2 ^ (L - d 0) + 2 ^ (L - d 1) = 2 ^ (L - d' 0) := by
      rw [hd0, hd1, show L - d' 0 = (L - (d' 0 + 1)) + 1 by omega, Nat.pow_succ]; omega
    omega
  | @perm m w d σ hσ hinj _ ih =>
    intro L hL hm
    have := ih L (fun i hi => hL _ (hσ i hi)) hm
    unfold kraft at this ⊢
    rw [← rs_perm σ (fun i => 2 ^ (L - d i)) m hσ hinj]; exact this

def swapIdx (a b : Nat) : Nat → Nat := fun i => if i = a then b else if i = b then a else i

theorem swapIdx_range {a b m : Nat} (ha : a < m) (hb : b < m) : ∀ i < m, swapIdx a b i < m := by
  intro i hi; unfold swapIdx; split; omega; split <;> omega

theorem swapIdx_invol (a b i : Nat) : swapIdx a b (swapIdx a b i) = i := by
  unfold swapIdx
  repeat' split
  all_goals omega

theorem swapIdx_inj (a b m : Nat) : ∀ i j, i < m → j < m → swapIdx a b i = swapIdx a b j → i = j := by
  intro i j _ _ e
  rw [← swapIdx_invol a b i, e, swapIdx_invol]

theorem swapAt_eq (d : Nat → Nat) (a b : Nat) : ∀ i, swapAt d a b i = d (swapIdx a b i) := by
  intro i; unfold swapAt swapIdx; split; rfl; split <;> rfl

theorem huffLen_swap {m : Nat} {w d : Nat → Nat} (h : HuffLen m w d) {a b : Nat} (ha : a < m) (hb : b < m)
    (hw : w a = w b) : HuffLen m w (swapAt d a b) := by
  refine HuffLen.perm (swapIdx a b) (swapIdx_range ha hb) (swapIdx_inj a b m) (h.congr _ _ (fun i hi => ?_) (fun i hi => ?_))
  · show w i = w (swapIdx a b i); unfold swapIdx; split
    · subst i; exact hw
    · split
      · subst i; exact hw.symm
      · rfl
  · show d i = swapAt d a b (swapIdx a b i); unfold swapAt swapIdx
    by_cases h1 : i = a
    · subst h1; by_cases h2 : b = i <;> simp [h2]
    · by_cases h2 : i = b
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem cnt_swap {m : Nat} {d : Nat → Nat} (g : Nat → Nat) {a b : Nat} (ha : a < m) (hb : b < m) (x : Nat) :
    cnt (fun i => g (swapAt d a b i)) m x = cnt (fun i => g (d i)) m x := by
  unfold cnt
  have := rs_perm (swapIdx a b) (fun i => if g (d i) = x then 1 else 0) m (swapIdx_range ha hb) (swapIdx_inj a b m)
  refine Eq.trans ?_ this; apply rs_congr; intro i _
  show (if g (swapAt d a b i) = x then 1 else 0) = (if g (d (swapIdx a b i)) = x then 1 else 0)
  rw [swapAt_eq]

theorem rearr2_lt {a b c d : Nat} (hab : a < b) (hcd : c < d) : a * d + b * c < a * c + b * d := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hcd)
  have := Nat.mul_pos (show 0 < x by omega) (show 0 < y by omega)
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

theorem swapAt_fst (d : Nat → Nat) (a b : Nat) : swapAt d a b a = d b := by simp [swapAt]
theorem swapAt_snd (d : Nat → Nat) {a b : Nat} (h : a ≠ b) : swapAt d a b b = d a := by
  simp [swapAt, Ne.symm h]
theorem swapAt_oth (d : Nat → Nat) {a b j : Nat} (h1 : j ≠ a) (h2 : j ≠ b) : swapAt d a b j = d j := by
  simp [swapAt, h1, h2]

theorem swap_cost_lt {m i : Nat} {w d : Nat → Nat} (hi : i + 1 < m) (hw : w (i + 1) < w i)
    (hd : d (i + 1) < d i) : cost w (swapAt d (i + 1) i) m < cost w d m := by
  have e := rs_two_point (F := fun j => w j * swapAt d (i + 1) i j) (G := fun j => w j * d j)
    m (by omega : i + 1 < m) (by omega : i < m) (by omega)
    (fun j _ h1 h2 => by show w j * swapAt d (i + 1) i j = w j * d j; rw [swapAt_oth d h1 h2])
  have h1 : w (i + 1) * swapAt d (i + 1) i (i + 1) = w (i + 1) * d i := by rw [swapAt_fst]
  have h2 : w i * swapAt d (i + 1) i i = w i * d (i + 1) := by rw [swapAt_snd d (by omega)]
  rw [h1, h2] at e
  have := rearr2_lt hw hd
  unfold cost; omega

theorem rs_wd_bound {m Lb : Nat} {d : Nat → Nat} (hL : ∀ i < m, d i ≤ Lb) :
    rs (fun j => j * d j) m ≤ m * m * Lb :=
  calc rs (fun j => j * d j) m ≤ rs (fun _ => m * Lb) m :=
        rs_le (fun j hj => Nat.mul_le_mul (Nat.le_of_lt hj) (hL j hj))
    _ = m * m * Lb := by rw [rs_const, Nat.mul_right_comm]

theorem swap_wd {m i : Nat} {d : Nat → Nat} (hi : i + 1 < m) :
    rs (fun j => j * swapAt d i (i + 1) j) m + d (i + 1) = rs (fun j => j * d j) m + d i := by
  have e := rs_two_point (F := fun j => j * swapAt d i (i + 1) j) (G := fun j => j * d j)
    m (by omega : i < m) hi (by omega)
    (fun j _ h1 h2 => by show j * swapAt d i (i + 1) j = j * d j; rw [swapAt_oth d h1 h2])
  have h1 : i * swapAt d i (i + 1) i = i * d (i + 1) := by rw [swapAt_fst]
  have h2 : (i + 1) * swapAt d i (i + 1) (i + 1) = (i + 1) * d i := by rw [swapAt_snd d (by omega)]
  rw [h1, h2] at e
  have hs1 : (i + 1) * d i = i * d i + d i := Nat.succ_mul i (d i)
  have hs2 : (i + 1) * d (i + 1) = i * d (i + 1) + d (i + 1) := Nat.succ_mul i (d (i + 1))
  omega

theorem huffLen_sort {m Lb : Nat} {w : Nat → Nat} (hw : ∀ i, i + 1 < m → w (i + 1) ≤ w i) (hm : 1 ≤ m) :
    ∀ n d, m * m * Lb - rs (fun i => i * d i) m = n → HuffLen m w d → (∀ i < m, d i ≤ Lb) →
      ∃ d', HuffLen m w d' ∧ (∀ i < m, d' i ≤ Lb) ∧ (∀ i, i + 1 < m → d' i ≤ d' (i + 1)) ∧
        ∀ g : Nat → Nat, ∀ x, cnt (fun i => g (d' i)) m x = cnt (fun i => g (d i)) m x := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro d hn hH hL
    by_cases hmono : ∀ i, i + 1 < m → d i ≤ d (i + 1)
    · exact ⟨d, hH, hL, hmono, fun _ _ => rfl⟩
    · obtain ⟨i, hi, hgt⟩ : ∃ i, i + 1 < m ∧ d (i + 1) < d i := by
        apply Classical.byContradiction; intro hc
        exact hmono (fun i hi => by apply Classical.byContradiction; intro h2; exact hc ⟨i, hi, by omega⟩)
      have hweq : w i = w (i + 1) := by
        apply Classical.byContradiction; intro hne
        have hlt : w (i + 1) < w i := by have := hw i hi; omega
        have hv : Valid Lb d m := ⟨hL, Nat.le_of_eq (huffLen_kraft hH Lb hL hm)⟩
        obtain ⟨hv2, _⟩ := swap_step (w := w) (L := Lb) (by omega : i + 1 < m) (by omega : i < m)
          (Nat.le_of_lt hlt) (Nat.le_of_lt hgt) hv
        have hopt := huffLen_opt hH hv2
        have := swap_cost_lt hi hlt hgt
        omega
      have hH2 : HuffLen m w (swapAt d i (i + 1)) := huffLen_swap hH (by omega) hi hweq
      have hL2 : ∀ j < m, swapAt d i (i + 1) j ≤ Lb := fun j hj => by
        rw [swapAt_eq]; exact hL _ (swapIdx_range (by omega) hi j hj)
      have e := swap_wd (d := d) hi
      have hb := rs_wd_bound hL2
      obtain ⟨d', h1, h2, h3, h4⟩ := ih (m * m * Lb - rs (fun j => j * swapAt d i (i + 1) j) m)
        (by omega) _ rfl hH2 hL2
      exact ⟨d', h1, h2, h3, fun g x => (h4 g x).trans (cnt_swap g (by omega) hi x)⟩

/-! ## 2. Unclamped tree depths -/

theorem dad_slot {H : Nat → Nat} {hm J elems maxc : Nat} (S : PShape H hm J elems maxc) (i : Nat)
    (hi : i < 2 * J) : ∃ q, hm ≤ q ∧ q < hm + 1 + i ∧ H q = dadP elems (hm + 1 + i) := by
  obtain ⟨q, h1, h2, e⟩ := S.appears ((2 * J - 1 - i) / 2) (by omega)
  have := S.hm_eq; have hH : HEAP_SIZE = 573 := rfl
  exact ⟨q, h1, by omega, by rw [S.dadP_eq i hi, e]⟩

/-- Depths clamped at `1000` are exact (`d child = d dad + 1`), and `gen_bitlen`'s depths clamped
at `15` are `min d 15`. -/
theorem slot_depth {H : Nat → Nat} {hm J elems maxc : Nat} (S : PShape H hm J elems maxc)
    {d cl : Nat → Nat} (Cd : Clamped H hm J elems 1000 d) (Cc : Clamped H hm J elems 15 cl) :
    ∀ i < 2 * J, d (H (hm + 1 + i)) ≤ i + 1 ∧ d (H (hm + 1 + i)) = d (dadP elems (hm + 1 + i)) + 1 ∧
      cl (H (hm + 1 + i)) = min (d (H (hm + 1 + i))) 15 := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have hm_eq := S.hm_eq; have hH : HEAP_SIZE = 573 := rfl
    obtain ⟨q, hq1, hq2, hqe⟩ := dad_slot S i hi
    have hsd := Cd.step i hi; have hsc := Cc.step i hi
    have hdad : d (dadP elems (hm + 1 + i)) ≤ i ∧
        cl (dadP elems (hm + 1 + i)) = min (d (dadP elems (hm + 1 + i))) 15 := by
      rw [← hqe]
      by_cases e : q = hm
      · subst e; rw [Cd.root, Cc.root]; omega
      · obtain ⟨h1, _, h3⟩ := ih (q - hm - 1) (by omega) (by omega)
        rw [show hm + 1 + (q - hm - 1) = q by omega] at h1 h3
        exact ⟨by omega, h3⟩
    rw [hsd, hsc]; omega

/-! ## 3. Weights along the heap slots -/

theorem mergeStep_mono {elems K b : Nat} {fw Hcur Hmid Hnext : Nat → Nat}
    (h : MergeStep elems K b fw Hcur Hmid Hnext) (hb : b + 2 ≤ K)
    (hnm : fw (elems + b) = fw (Hcur 1) + fw (Hmid 1)) :
    fw (Hcur 1) ≤ fw (Hmid 1) ∧ fw (Hmid 1) ≤ fw (Hnext 1) := by
  obtain ⟨hp1, hp2, _, hm1, hm2, _⟩ := h
  refine ⟨permOn_pos (P := fun u => fw (Hcur 1) ≤ fw u) hp1 (fun i h1 h2 => ?_) 1 (Nat.le_refl _) (by omega),
    permOn_pos (P := fun u => fw (Hmid 1) ≤ fw u) hp2 (fun i h1 h2 => ?_) 1 (Nat.le_refl _) (by omega)⟩
  · split
    · exact hm1 _ (by omega) (Nat.le_refl _)
    · exact hm1 i h1 (by omega)
  · split
    · show fw (Hmid 1) ≤ fw (elems + b); rw [hnm]; omega
    · exact hm2 i h1 h2

theorem slot_weight_step {elems K hm : Nat} {fw Hhi H : Nat → Nat} (Hc Hm : Nat → Nat → Nat)
    (hst : ∀ b < K - 1, MergeStep elems K b fw (Hc b) (Hm b) (Hc (b + 1)) ∧
      Hhi (572 - 2 * b) = Hc b 1 ∧ Hhi (571 - 2 * b) = Hm b 1)
    (hnm : ∀ b, b + 1 < K → fw (elems + b) = fw (Hc b 1) + fw (Hm b 1))
    (hhm : hm = 572 - 2 * (K - 1)) (hK : K ≤ 287) (hH : ∀ q, hm < q → q < 573 → H q = Hhi q) :
    ∀ q, hm < q → q + 1 < 573 → fw (H (q + 1)) ≤ fw (H q) := by
  intro q h1 h2
  rw [hH q h1 (by omega), hH (q + 1) (by omega) h2]
  by_cases hpar : q % 2 = 1
  · obtain ⟨b, rfl, hb⟩ : ∃ b, q = 571 - 2 * b ∧ b + 2 ≤ K := ⟨(571 - q) / 2, by omega, by omega⟩
    rw [show 571 - 2 * b + 1 = 572 - 2 * b by omega]
    obtain ⟨hms, e1, e2⟩ := hst b (by omega)
    rw [e1, e2]; exact (mergeStep_mono hms hb (hnm b (by omega))).1
  · obtain ⟨b, rfl, hb⟩ : ∃ b, q = 572 - 2 * (b + 1) ∧ b + 3 ≤ K := ⟨(570 - q) / 2, by omega, by omega⟩
    rw [show 572 - 2 * (b + 1) + 1 = 571 - 2 * b by omega]
    obtain ⟨hms, _, e2⟩ := hst b (by omega)
    obtain ⟨_, e3, _⟩ := hst (b + 1) (by omega)
    rw [e2, e3]; exact (mergeStep_mono hms (by omega) (hnm b (by omega))).2

theorem slot_weight_mono {fw H : Nat → Nat} {hm : Nat}
    (hstep : ∀ q, hm < q → q + 1 < 573 → fw (H (q + 1)) ≤ fw (H q)) :
    ∀ k q, hm < q → q + k < 573 → fw (H (q + k)) ≤ fw (H q)
  | 0, q, _, _ => Nat.le_refl _
  | k + 1, q, h1, h2 => by
    have := slot_weight_mono hstep k q h1 (by omega)
    have := hstep (q + k) (by omega) (by omega)
    rw [show q + (k + 1) = q + k + 1 by omega]; omega

/-! ## 4. Enumerating the leaves in heap-slot order -/

def rk (H : Nat → Nat) (hm maxc q : Nat) : Nat :=
  rs (fun i => if H (hm + 1 + i) ≤ maxc then 1 else 0) (q - (hm + 1))

theorem rk_succ {H : Nat → Nat} {hm maxc q : Nat} (hq : hm + 1 ≤ q) :
    rk H hm maxc (q + 1) = rk H hm maxc q + (if H q ≤ maxc then 1 else 0) := by
  unfold rk; rw [show q + 1 - (hm + 1) = (q - (hm + 1)) + 1 by omega, rs_succ,
    show hm + 1 + (q - (hm + 1)) = q by omega]

theorem rk_mono {H : Nat → Nat} {hm maxc : Nat} : ∀ k q, rk H hm maxc q ≤ rk H hm maxc (q + k)
  | 0, _ => Nat.le_refl _
  | k + 1, q => by
    have := rk_mono (H := H) (hm := hm) (maxc := maxc) k q
    unfold rk at *
    rw [show q + (k + 1) - (hm + 1) = (q + k - (hm + 1)) + (if hm + 1 ≤ q + k then 1 else 0) by split <;> omega]
    split
    · rw [rs_succ]; omega
    · rw [Nat.add_zero]; exact this

theorem rk_le {H : Nat → Nat} {hm maxc q q' : Nat} (h : q ≤ q') : rk H hm maxc q ≤ rk H hm maxc q' := by
  have := rk_mono (H := H) (hm := hm) (maxc := maxc) (q' - q) q
  rwa [show q + (q' - q) = q' by omega] at this

theorem rk_exists {H : Nat → Nat} {hm maxc : Nat} :
    ∀ t j, j < rk H hm maxc (hm + 1 + t) → ∃ q, hm < q ∧ q < hm + 1 + t ∧ H q ≤ maxc ∧ rk H hm maxc q = j
  | 0, j, h => by unfold rk at h; simp at h
  | t + 1, j, h => by
    rw [show hm + 1 + (t + 1) = hm + 1 + t + 1 by omega, rk_succ (by omega)] at h
    by_cases hj : j < rk H hm maxc (hm + 1 + t)
    · obtain ⟨q, h1, h2, h3, h4⟩ := rk_exists t j hj
      exact ⟨q, h1, by omega, h3, h4⟩
    · have hl : H (hm + 1 + t) ≤ maxc := by
        apply Classical.byContradiction; intro hc; rw [ite_eq_right hc] at h; omega
      rw [ite_eq_left hl] at h
      exact ⟨hm + 1 + t, by omega, by omega, hl, by omega⟩

theorem leaf_enum {H : Nat → Nat} {hm maxc : Nat} (hhm : hm < 573) :
    ∃ sl : Nat → Nat,
      (∀ j < rk H hm maxc 573, hm < sl j ∧ sl j < 573 ∧ H (sl j) ≤ maxc ∧ rk H hm maxc (sl j) = j) ∧
      (∀ j j', j < j' → j' < rk H hm maxc 573 → sl j < sl j') ∧
      (∀ q, hm < q → q < 573 → H q ≤ maxc → rk H hm maxc q < rk H hm maxc 573 ∧ sl (rk H hm maxc q) = q) := by
  have hex : ∀ j, ∃ q, j < rk H hm maxc 573 → hm < q ∧ q < 573 ∧ H q ≤ maxc ∧ rk H hm maxc q = j := by
    intro j
    by_cases hj : j < rk H hm maxc 573
    · have hj' : j < rk H hm maxc (hm + 1 + (572 - hm)) := by rwa [show hm + 1 + (572 - hm) = 573 by omega]
      obtain ⟨q, h1, h2, h3, h4⟩ := rk_exists (572 - hm) j hj'
      exact ⟨q, fun _ => ⟨h1, by omega, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  obtain ⟨sl, hsl⟩ := Classical.axiomOfChoice hex
  have hstrict : ∀ j j', j < j' → j' < rk H hm maxc 573 → sl j < sl j' := by
    intro j j' hjj hj'
    obtain ⟨_, _, _, e1⟩ := hsl j (by omega)
    obtain ⟨_, _, _, e2⟩ := hsl j' hj'
    apply Classical.byContradiction; intro hc
    have := rk_le (H := H) (hm := hm) (maxc := maxc) (show sl j' ≤ sl j by omega)
    omega
  refine ⟨sl, fun j hj => hsl j hj, hstrict, fun q h1 h2 h3 => ?_⟩
  have hs := rk_succ (H := H) (maxc := maxc) (show hm + 1 ≤ q by omega)
  rw [ite_eq_left h3] at hs
  have hlt : rk H hm maxc q < rk H hm maxc 573 := by
    have := rk_le (H := H) (hm := hm) (maxc := maxc) (show q + 1 ≤ 573 by omega); omega
  refine ⟨hlt, ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hsl _ hlt
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have hs2 := rk_succ (H := H) (maxc := maxc) (show hm + 1 ≤ sl (rk H hm maxc q) by omega)
    rw [ite_eq_left a3] at hs2
    have := rk_le (H := H) (hm := hm) (maxc := maxc) (show sl (rk H hm maxc q) + 1 ≤ q by omega)
    omega
  · have := rk_le (H := H) (hm := hm) (maxc := maxc) (show q + 1 ≤ sl (rk H hm maxc q) by omega)
    omega

theorem inj_le {f : Nat → Nat} {a b : Nat} (hf : ∀ i < a, f i < b)
    (hinj : ∀ i j, i < a → j < a → f i = f j → i = j) : a ≤ b := by
  have := rs_image f (fun _ => 1) a b hf
  rw [rs_const, Nat.one_mul] at this
  have h2 : rs (fun v => cnt f a v * 1) b ≤ rs (fun _ => 1) b :=
    rs_le (fun v _ => by rw [Nat.mul_one]; exact cnt_le_one f a v hinj)
  rw [rs_const, Nat.one_mul] at h2; omega

/-! ## 5. Overflow facts and counts -/

theorem rs_pos_exists {F : Nat → Nat} : ∀ {n}, 0 < rs F n → ∃ i < n, F i ≠ 0
  | 0, h => by simp at h
  | n + 1, h => by
    rw [rs_succ] at h
    by_cases hF : F n = 0
    · obtain ⟨i, hi, e⟩ := rs_pos_exists (n := n) (by rw [hF, Nat.add_zero] at h; exact h)
      exact ⟨i, by omega, e⟩
    · exact ⟨n, by omega, hF⟩

theorem exactC_pos {H : Nat → Nat} {hm J elems maxc : Nat} {cl : Nat → Nat}
    (S : PShape H hm J elems maxc) (C : Clamped H hm J elems 15 cl)
    (hov : 0 < ovfC H hm J elems 15 cl) : 1 ≤ exactC H hm J elems 15 cl := by
  have hm_eq := S.hm_eq; have hH : HEAP_SIZE = 573 := rfl
  obtain ⟨i0, hi0, e0⟩ := rs_pos_exists hov
  have h15 : cl (dadP elems (hm + 1 + i0)) = 15 := by
    apply Classical.byContradiction; intro h; exact e0 (ite_eq_right h)
  have key : ∀ i, i < 2 * J → cl (dadP elems (hm + 1 + i)) = 15 →
      ∃ i' < 2 * J, cl (dadP elems (hm + 1 + i')) + 1 = 15 := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi hc
      obtain ⟨q, hq1, hq2, hqe⟩ := dad_slot S i hi
      have hne : q ≠ hm := by intro e; subst e; rw [← hqe, C.root] at hc; omega
      have hs := C.step (q - hm - 1) (by omega)
      rw [show hm + 1 + (q - hm - 1) = q by omega, hqe, hc] at hs
      have hdl := C.dad_le S (q - hm - 1) (by omega)
      rw [show hm + 1 + (q - hm - 1) = q by omega] at hdl
      by_cases e14 : cl (dadP elems q) = 14
      · exact ⟨q - hm - 1, by omega, by rw [show hm + 1 + (q - hm - 1) = q by omega, e14]⟩
      · exact ih (q - hm - 1) (by omega) (by omega) (by rw [show hm + 1 + (q - hm - 1) = q by omega]; omega)
  obtain ⟨i', hi', e'⟩ := key i0 hi0 h15
  unfold exactC
  have := le_rs (F := fun i => if cl (dadP elems (hm + 1 + i)) + 1 = 15 then 1 else 0) hi'
  simp only [ite_eq_left e'] at this; exact this

theorem repairStep_high' {c : Nat → Nat} {L b : Nat} (hL : 1 ≤ L) (hb : L < b) :
    repairStep L c b = c b := by
  unfold repairStep updC
  have hle : deepest c (L - 1) ≤ L - 1 := deepest_le c (L - 1)
  simp only [show b ≠ L by omega, show b ≠ deepest c (L - 1) + 1 by omega,
    show b ≠ deepest c (L - 1) by omega, ↓reduceIte]

theorem repairIter_high' {L b : Nat} (hL : 1 ≤ L) (hb : L < b) :
    ∀ M c, repairIter L M c b = c b
  | 0, _ => rfl
  | M + 1, c => (repairIter_high' hL hb M (repairStep L c)).trans (repairStep_high' hL hb)

theorem mono_of_adj {m : Nat} {d : Nat → Nat} (h : ∀ i, i + 1 < m → d i ≤ d (i + 1)) :
    ∀ i j, i ≤ j → j < m → d i ≤ d j := by
  intro i j hij hj
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (h j hj)

/-- Counting leaves through a slot-order enumeration `sl`. -/
theorem leaf_cnt {H : Nat → Nat} {hm J elems maxc m : Nat} {sl : Nat → Nat} (S : PShape H hm J elems maxc)
    (hsl1 : ∀ j < m, hm < sl j ∧ sl j < 573 ∧ H (sl j) ≤ maxc)
    (hsl2 : ∀ j j', j < j' → j' < m → sl j < sl j')
    (hsl3 : ∀ q, hm < q → q < 573 → H q ≤ maxc → ∃ j < m, sl j = q) (G : Nat → Nat) (x : Nat) :
    cnt (fun j => G (H (sl j))) m x =
      rs (fun i => if H (hm + 1 + i) ≤ maxc ∧ G (H (hm + 1 + i)) = x then 1 else 0) (2 * J) := by
  have hm_eq := S.hm_eq; have hH : HEAP_SIZE = 573 := rfl
  let Q : Nat → Nat := fun j => sl j - (hm + 1)
  have hQ : ∀ j < m, Q j < 2 * J := fun j hj => by have := hsl1 j hj; dsimp only [Q]; omega
  have hQi : ∀ i j, i < m → j < m → Q i = Q j → i = j := by
    intro i j hi hj e
    have := hsl1 i hi; have := hsl1 j hj
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hsl2 i j h hj; dsimp only [Q] at e; omega
    · have := hsl2 j i h hi; dsimp only [Q] at e; omega
  have := rs_image Q (fun v => if G (H (hm + 1 + v)) = x then 1 else 0) m (2 * J) hQ
  unfold cnt
  rw [rs_congr (G := fun j => (fun v => if G (H (hm + 1 + v)) = x then 1 else 0) (Q j)) (fun j hj => by
    have := hsl1 j hj; show _ = (if G (H (hm + 1 + (sl j - (hm + 1)))) = x then 1 else 0)
    rw [show hm + 1 + (sl j - (hm + 1)) = sl j by omega]), this]
  apply rs_congr; intro v hv
  by_cases hl : H (hm + 1 + v) ≤ maxc
  · obtain ⟨j, hj, e⟩ := hsl3 (hm + 1 + v) (by omega) (by omega) hl
    have c1 := cnt_pos (P := Q) hj (show Q j = v by dsimp only [Q]; omega)
    have c2 := cnt_le_one Q m v hQi
    rw [show cnt Q m v = 1 by omega, Nat.one_mul]
    by_cases hg : G (H (hm + 1 + v)) = x
    · rw [ite_eq_left hg, ite_eq_left ⟨hl, hg⟩]
    · rw [ite_eq_right hg, ite_eq_right (fun h => hg h.2)]
  · rw [cnt_zero (fun j hj => by
      intro e; have := hsl1 j hj; dsimp only [Q] at e
      rw [show hm + 1 + v = sl j by omega] at hl; exact hl this.2.2), Nat.zero_mul,
      ite_eq_right (fun h => hl h.1)]

/-! ## 6. Gap-`2 Σ f` near-optimality of the final `build_tree` + `gen_bitlen` lengths -/

/-- **Length-limited near-optimality of `build_tree`.** For the full merge history, the final tree
`H'`, `gen_bitlen`'s clamped depths `cl`, the unclamped depths `d`, the repaired length counts
`blFinal`, and the final lengths `len` (assigned in heap-slot order when overflow occurs), `len`
is within `2 * Σ f` of every Kraft-valid code with lengths `1..16`. -/
theorem nearOpt_two_of_mergeHist {elems maxCode K hm : Nat}
    {fw Hcur Hhi H' cl d f len blFinal : Nat → Nat}
    (hh : MergeHist elems maxCode K (K - 1) fw Hcur Hhi) (hK2 : 2 ≤ K)
    (hmc : maxCode < elems) (hhm : hm = 573 - 2 * (K - 1) - 1)
    (hS : PShape H' hm (K - 1) elems maxCode) (hC : Clamped H' hm (K - 1) elems 15 cl)
    (hCd : Clamped H' hm (K - 1) elems 1000 d)
    (hH : ∀ q, hm < q → q < 573 → H' q = Hhi q) (hroot : H' hm = Hcur 1)
    (hleaf : ∀ u ≤ maxCode, fw u ≠ 0 → ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = u)
    (hleaf2 : ∀ q, hm < q → q < HEAP_SIZE → H' q ≤ maxCode → fw (H' q) ≠ 0)
    (hbl : blFinal = repairIter 15 (ovfC H' hm (K - 1) elems 15 cl / 2) (blC H' hm (K - 1) maxCode cl))
    (hbl0 : blFinal 0 = 0)
    (hcnt : ∀ b, 1 ≤ b → b ≤ 15 → rs (fun i => if len i = b then 1 else 0) (maxCode + 1) = blFinal b)
    (hlen15 : ∀ i ≤ maxCode, len i ≤ 15)
    (hlen_iff : ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = i) ↔ 1 ≤ len i)
    (hov0 : ovfC H' hm (K - 1) elems 15 cl = 0 →
      ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = i) → len i = cl i)
    (hmono : 0 < ovfC H' hm (K - 1) elems 15 cl →
      ∀ q1 q2, hm < q1 → q1 < q2 → q2 < HEAP_SIZE → H' q1 ≤ maxCode → H' q2 ≤ maxCode →
        len (H' q1) ≤ len (H' q2))
    (hf : ∀ u ≤ maxCode, f u = fw u) (hfz : ∀ u, maxCode < u → u < elems → f u = 0)
    (hW : rs f elems < 65536) :
    ∀ alt : Nat → Nat, (∀ i < elems, 1 ≤ alt i ∧ alt i ≤ 16) →
      rs (fun i => 2 ^ (16 - alt i)) elems ≤ 2 ^ 16 →
      rs (fun i => f i * len i) elems ≤ rs (fun i => f i * alt i) elems + 2 * rs f elems := by
  intro alt halt hk
  obtain ⟨Hc, Hm, hca, hl1, hl2, hl3, hst⟩ := hh
  have hHS : HEAP_SIZE = 573 := rfl
  have hm_eq := hS.hm_eq
  -- leaves in heap order `Hc 0`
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
  -- unclamped depths
  have hsd := slot_depth hS hCd hC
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
  -- slot-order enumeration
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
  -- `m = K` and transport of the Huffman depths to slot order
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
  -- weights nonincreasing along the slot order
  have hstepw := slot_weight_step (H := H') Hc Hm (fun b hb => hst b hb) hnm (by omega) (by omega) hH
  have hw : ∀ j, j + 1 < m → f (ι (j + 1)) ≤ f (ι j) := by
    intro j hj
    have a1 := hsl1' j (by omega); have a2 := hsl1' (j + 1) hj
    have hlt := hsl2 j (j + 1) (by omega) hj
    have := slot_weight_mono hstepw (sl (j + 1) - sl j) (sl j) a1.1 (by omega)
    rw [show sl j + (sl (j + 1) - sl j) = sl (j + 1) by omega] at this
    show f (H' (sl (j + 1))) ≤ f (H' (sl j))
    rw [hf _ a2.2.2, hf _ a1.2.2]; exact this
  -- per-leaf depth facts
  have hdι : ∀ j < m, 1 ≤ d (ι j) ∧ d (ι j) ≤ 1000 ∧ cl (ι j) = min (d (ι j)) 15 := by
    intro j hj
    have a := hsl1' j hj
    have h := hsd (sl j - hm - 1) (by omega)
    rw [show hm + 1 + (sl j - hm - 1) = sl j by omega] at h
    show 1 ≤ d (H' (sl j)) ∧ d (H' (sl j)) ≤ 1000 ∧ cl (H' (sl j)) = min (d (H' (sl j))) 15
    exact ⟨by omega, by omega, h.2.2⟩
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hd', hHd', hd'L, hd'mono, hd'cnt⟩ := huffLen_sort (Lb := 1000) hw hm1 _ (fun j => d (ι j)) rfl hHι
    (fun j hj => (hdι j hj).2.1)
  -- length counts
  have hleafcnt := leaf_cnt (m := m) hS hsl1' hsl2 hsl3'
  have hCNT : ∀ x, cnt (fun i => min (hd' i) 15) m x = blC H' hm (K - 1) maxCode cl x := by
    intro x
    rw [hd'cnt (fun y => min y 15) x]
    rw [show cnt (fun i => min (d (ι i)) 15) m x = cnt (fun i => cl (H' (sl i))) m x from by
      unfold cnt; exact rs_congr (fun i hi => by
        show (if min (d (H' (sl i))) 15 = x then 1 else 0) = (if cl (H' (sl i)) = x then 1 else 0)
        simp only [show cl (H' (sl i)) = min (d (H' (sl i))) 15 from (hdι i hi).2.2])]
    rw [hleafcnt cl x]; rfl
  by_cases hov : ovfC H' hm (K - 1) elems 15 cl = 0
  · -- no overflow: lengths are clamped depths, at most the Huffman depths
    have hz : cost (fun j => f (ι j)) (fun j => len (ι j)) m ≤ cost (fun j => f (ι j)) (fun j => d (ι j)) m + 0 := by
      rw [Nat.add_zero]; unfold cost
      refine rs_le (fun j hj => Nat.mul_le_mul_left _ ?_)
      have a := hsl1' j hj
      show len (H' (sl j)) ≤ d (H' (sl j))
      rw [hov0 hov _ a.2.2 ⟨sl j, a.1, by omega, rfl⟩, (hdι j hj).2.2]; exact Nat.min_le_left _ _
    have := Zlib.Proof.Math.RepairCost.nearOpt_of_limited (L := 16) hι hιinj hιcov hHι hz alt
      (fun i hi => (halt i hi).2) hk
    omega
  · have hovp : 0 < ovfC H' hm (K - 1) elems 15 cl := by omega
    obtain ⟨hev, hbtop⟩ := blC_top hS hC (by omega)
    have hex := exactC_pos hS hC hovp
    have hkr := kraft_clamped hS hC (by omega)
    rw [kraftC_eq hS hC] at hkr
    have hfun : (fun x => cnt (fun i => min (hd' i) 15) m x) = blC H' hm (K - 1) maxCode cl := funext hCNT
    have hlenι : ∀ j < m, 1 ≤ len (H' (sl j)) ∧ len (H' (sl j)) ≤ 15 := fun j hj => by
      have a := hsl1' j hj
      exact ⟨(hlen_iff _ a.2.2).mp ⟨sl j, a.1, by omega, rfl⟩, hlen15 _ a.2.2⟩
    have hT : ∀ v ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = v) ↔
        ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = v := fun _ _ => Iff.rfl
    have hZ : ∀ x, cnt (fun j => len (ι j)) m x =
        repairIter 15 (ovfC H' hm (K - 1) elems 15 cl / 2) (fun x => cnt (fun i => min (hd' i) 15) m x) x := by
      intro x
      rw [hfun, ← hbl]
      by_cases hx0 : x = 0
      · subst hx0; rw [hbl0]; unfold cnt
        exact rs_eq_zero (fun j hj => by
          have := hlenι j hj; show (if len (H' (sl j)) = 0 then (1 : Nat) else 0) = 0
          rw [ite_eq_right (by omega)])
      · by_cases hx15 : x ≤ 15
        · rw [← hcnt x (by omega) hx15, hleafcnt len x]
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
        · rw [hbl, repairIter_high' (by omega) (by omega)]
          unfold cnt blC
          rw [rs_eq_zero (fun j hj => by
              have := hlenι j hj; show (if len (H' (sl j)) = x then (1 : Nat) else 0) = 0
              rw [ite_eq_right (by omega)]),
            rs_eq_zero (fun i hi => by
              have := hC.le_all hS (hm + 1 + i) (by omega) (by omega)
              rw [ite_eq_right (by omega)])]
    have h2p : (2 : Nat) ^ (15 + 1) = 65536 := by decide
    have h15p : (2 : Nat) ^ 15 = 32768 := by decide
    have hblC0 : blC H' hm (K - 1) maxCode cl 0 = 0 := by
      unfold blC
      exact rs_eq_zero (fun i hi => by
        have h := hsd i hi
        rw [ite_eq_right (by omega)])
    have := Zlib.Proof.Math.RepairCost.nearOpt_two_weight (K := ovfC H' hm (K - 1) elems 15 cl / 2)
      hι hιinj hιcov hHd' (mono_of_adj hd'mono)
      (fun i j hij hj => by
        by_cases e : i = j
        · subst e; exact Nat.le_refl _
        · have a1 := hsl1' i (by omega); have a2 := hsl1' j hj
          exact hmono hovp _ _ a1.1 (hsl2 i j (by omega) hj) (by omega) a1.2.2 a2.2.2)
      (fun j hj => (hlenι j hj).2) hZ
      (by rw [hfun]; omega)
      (by rw [Zlib.Proof.Math.RepairCost.cnt_total (c := fun i => min (hd' i) 15) (L := 15) (fun i _ => Nat.min_le_right _ _)]; omega)
      (by rw [hCNT]; exact hblC0)
      (fun _ => by rw [hCNT]; omega) (by omega) alt (fun i hi => (halt i hi).2) hk
    exact this

/-! ## 7. Kraft sum of the final lengths from `bl_count` -/

theorem rs_update_add' {F G : Nat → Nat} {N k d : Nat} (hk : k < N)
    (h : ∀ b < N, G b = F b + if b = k then d else 0) : rs G N = rs F N + d := by
  rw [rs_congr h, rs_add, rs_single, ite_eq_left hk]

/-- Kraft sum over the nonzero lengths, regrouped by length. -/
theorem kraft_regroup {lenFn : Nat → Nat} {elems : Nat} (hlen : ∀ i < elems, lenFn i ≤ 15) :
    ∀ m ≤ elems, rs (fun i => if lenFn i = 0 then 0 else 2 ^ (15 - lenFn i)) m =
      rs (fun b => if b = 0 then 0 else countBefore lenFn b m * 2 ^ (15 - b)) 16 := by
  intro m hm; induction m with
  | zero => rw [rs_zero, rs_eq_zero (fun b _ => by split <;> simp [countBefore])]
  | succ m ihm =>
    rw [rs_succ, ihm (by omega)]
    by_cases hz : lenFn m = 0
    · rw [ite_eq_left hz, Nat.add_zero]
      exact rs_congr (fun b _ => by
        by_cases hb0 : b = 0
        · simp [hb0]
        · simp [hb0, countBefore_succ, show ¬ lenFn m = b by omega])
    · rw [ite_eq_right hz]; have hm15 := hlen m (by omega); symm
      refine rs_update_add' (k := lenFn m) (d := 2 ^ (15 - lenFn m)) (by omega) (fun b _ => ?_)
      by_cases hb0 : b = 0
      · subst hb0; simp [Ne.symm hz]
      · rw [ite_eq_right hb0, ite_eq_right hb0, countBefore_succ]
        by_cases hbe : b = lenFn m
        · subst hbe; simp [Nat.add_mul]
        · rw [ite_eq_right (fun h : lenFn m = b => hbe h.symm), Nat.add_zero, ite_eq_right hbe, Nat.add_zero]

/-- If the length counts of `len` on `[0, N)` are `c` (levels `1..15`) with `kc c 15 = 2 ^ 15`,
the nonzero lengths satisfy Kraft with equality at scale `2 ^ 15`. -/
theorem kraft_of_counts {len c : Nat → Nat} {N : Nat} (hlen : ∀ i < N, len i ≤ 15)
    (hc : ∀ b, 1 ≤ b → b ≤ 15 → countBefore len b N = c b) (hk : kc c 15 = 2 ^ 15) :
    rs (fun i => if len i = 0 then 0 else 2 ^ (15 - len i)) N ≤ 2 ^ 15 := by
  rw [kraft_regroup hlen N (Nat.le_refl _)]
  unfold kc at hk
  rw [← hk]
  refine rs_le (fun b hb => ?_)
  by_cases hb0 : b = 0
  · rw [ite_eq_left hb0]; exact Nat.zero_le _
  · rw [ite_eq_right hb0, hc b (by omega) (by omega)]; exact Nat.le_refl _

end Zlib.Proof.Math.HuffmanOpt3
