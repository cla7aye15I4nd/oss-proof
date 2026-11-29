import Zlib.Proof.Math.Trees

/-!
# Huffman Optimality (`Zlib.Proof.Math.HuffmanOpt`)

Pure, heap-free optimality facts for Huffman merge sequences, intended to discharge
`DynTreeNearOpt` (`Zlib/Proof/TreesSend.lean`) with gap `0` for trees of weight `< fib 18 = 2584`.

- `HuffCost m w c` / `HuffLen m w d`: merge cost / leaf depths of some Huffman merge sequence on
  `w 0, …, w (m - 1)` (each step merges two least weights, up to reindexing).
- `huffCost_le`, `huffLen_opt`: Huffman optimality against every length assignment with
  `ℓ i ≤ L` and `Σ 2 ^ (L - ℓ i) ≤ 2 ^ L` (exchange argument); `huff_full_opt`,
  `nearOpt_of_huffLen`, `nearOpt_of_len_le_one`: the `DynTreeNearOpt` conjunct shape on a full
  alphabet with unused symbols, and the forced-dummy (`< 2` used symbols) case.
- `huffLen_fib`, `huffLen_depth_le_15`: `w i * fib (d i + 1) + μ * fib (d i) ≤ Σ w`, so depths
  are `≤ 15` (no `gen_bitlen` clamping) when the total weight is `< 2584`.
- `huffLen_heap_step`, `huffLen_loop`: one / all `build_tree` Loop-3 merges in the
  heap-array/`PermOn` form used by `MergeState`.
- `kraft_count_le`: at most `2 ^ t` codewords of length `≤ t`.
-/

namespace Zlib.Proof.Math.HuffmanOpt

open Zlib.Proof.Math.Trees

/-! ## 1. Finite-sum helpers -/

theorem rs_shift (F : Nat → Nat) : ∀ n, rs F (n + 1) = F 0 + rs (fun i => F (i + 1)) n
  | 0 => by simp [rs_succ]
  | n + 1 => by rw [rs_succ, rs_shift F n, rs_succ]; omega

theorem rs_shift2 (F : Nat → Nat) (n : Nat) :
    rs F (n + 2) = F 0 + F 1 + rs (fun i => F (i + 2)) n := by
  rw [rs_shift F (n + 1), rs_shift (fun i => F (i + 1)) n, Nat.add_assoc]

/-- Two functions that agree except at `a ≠ b` have sums related by the two differing points. -/
theorem rs_two_point {F G : Nat → Nat} {a b : Nat} :
    ∀ n, a < n → b < n → a ≠ b → (∀ i < n, i ≠ a → i ≠ b → F i = G i) →
      rs F n + G a + G b = rs G n + F a + F b
  | 0, ha, _, _, _ => by omega
  | n + 1, ha, hb, hab, h => by
    rw [rs_succ, rs_succ]
    by_cases ea : n = a
    · subst ea
      have hb' : b < n := by omega
      -- below `n` only `b` differs
      have key : ∀ N, b < N → N ≤ n → rs F N + G b = rs G N + F b := by
        intro N hN hNn
        induction N with
        | zero => omega
        | succ N ih =>
          rw [rs_succ, rs_succ]
          by_cases eb : N = b
          · subst eb
            have : rs F N = rs G N := rs_congr (fun i hi => h i (by omega) (by omega) (by omega))
            omega
          · have := ih (by omega) (by omega); have := h N (by omega) (by omega) eb; omega
      have := key n hb' (Nat.le_refl _); omega
    · by_cases eb : n = b
      · subst eb
        have key : ∀ N, a < N → N ≤ n → rs F N + G a = rs G N + F a := by
          intro N hN hNn
          induction N with
          | zero => omega
          | succ N ih =>
            rw [rs_succ, rs_succ]
            by_cases e : N = a
            · subst e
              have : rs F N = rs G N := rs_congr (fun i hi => h i (by omega) (by omega) (by omega))
              omega
            · have := ih (by omega) (by omega); have := h N (by omega) e (by omega); omega
        have := key n (by omega) (Nat.le_refl _); omega
      · have ih := rs_two_point n (by omega) (by omega) hab (fun i hi => h i (by omega))
        have := h n (by omega) ea eb; omega

theorem rs_dvd {D : Nat} {F : Nat → Nat} : ∀ n, (∀ i < n, D ∣ F i) → D ∣ rs F n
  | 0, _ => Nat.dvd_zero D
  | n + 1, h => by
    rw [rs_succ]; exact Nat.dvd_add (rs_dvd n (fun i hi => h i (by omega))) (h n (by omega))

theorem exists_argmax (ℓ : Nat → Nat) : ∀ n, 0 < n → ∃ p < n, ∀ i < n, ℓ i ≤ ℓ p
  | 0, h => by omega
  | n + 1, _ => by
    by_cases hn : n = 0
    · subst hn; exact ⟨0, by omega, fun i hi => by rw [show i = 0 by omega]; exact Nat.le_refl _⟩
    · obtain ⟨p, hp, hmax⟩ := exists_argmax ℓ n (by omega)
      by_cases hle : ℓ n ≤ ℓ p
      · exact ⟨p, by omega, fun i hi => by
          by_cases e : i = n; (subst e; exact hle); exact hmax i (by omega)⟩
      · exact ⟨n, by omega, fun i hi => by
          by_cases e : i = n; (subst e; exact Nat.le_refl _); have := hmax i (by omega); omega⟩

/-- Rearrangement inequality for two points. -/
theorem rearr2 {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hcd
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/-! ## 2. Codes, Kraft sums, and the swap step -/

/-- Weighted code length `Σ_{i<m} w i * ℓ i`. -/
def cost (w ℓ : Nat → Nat) (m : Nat) : Nat := rs (fun i => w i * ℓ i) m

/-- Kraft sum at scale `2 ^ L`. -/
def kraft (L : Nat) (ℓ : Nat → Nat) (m : Nat) : Nat := rs (fun i => 2 ^ (L - ℓ i)) m

/-- `ℓ` is a prefix-code length assignment of maximum length `L` on `m` symbols. -/
def Valid (L : Nat) (ℓ : Nat → Nat) (m : Nat) : Prop := (∀ i < m, ℓ i ≤ L) ∧ kraft L ℓ m ≤ 2 ^ L

theorem swapAt_self (A : Nat → Nat) (a : Nat) : swapAt A a a = A := by
  funext i; unfold swapAt; by_cases e : i = a; (subst e; simp); simp [e]

/-- Swapping the lengths of `a` and `b` (`w a ≤ w b`, `ℓ a ≤ ℓ b`) keeps validity and does not
increase the cost. -/
theorem swap_step {L m : Nat} {w ℓ : Nat → Nat} {a b : Nat} (ha : a < m) (hb : b < m)
    (hw : w a ≤ w b) (hl : ℓ a ≤ ℓ b) (hv : Valid L ℓ m) :
    Valid L (swapAt ℓ a b) m ∧ cost w (swapAt ℓ a b) m ≤ cost w ℓ m := by
  by_cases hab : a = b
  · subst hab; rw [swapAt_self]; exact ⟨hv, Nat.le_refl _⟩
  have hsa : swapAt ℓ a b a = ℓ b := by simp [swapAt]
  have hsb : swapAt ℓ a b b = ℓ a := by simp [swapAt, Ne.symm hab]
  have hso : ∀ i, i ≠ a → i ≠ b → swapAt ℓ a b i = ℓ i := fun i h1 h2 => by simp [swapAt, h1, h2]
  refine ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
  · by_cases e1 : i = a
    · subst e1; rw [hsa]; exact hv.1 b hb
    · by_cases e2 : i = b
      · subst e2; rw [hsb]; exact hv.1 a ha
      · rw [hso i e1 e2]; exact hv.1 i hi
  · have := rs_two_point (F := fun i => 2 ^ (L - swapAt ℓ a b i)) (G := fun i => 2 ^ (L - ℓ i))
      m ha hb hab (fun i _ h1 h2 => by simp only [hso i h1 h2])
    simp only [hsa, hsb] at this
    have := hv.2; unfold kraft at *; omega
  · have := rs_two_point (F := fun i => w i * swapAt ℓ a b i) (G := fun i => w i * ℓ i)
      m ha hb hab (fun i _ h1 h2 => by simp only [hso i h1 h2])
    simp only [hsa, hsb] at this
    have := rearr2 hw hl
    unfold cost; omega

/-! ## 3. The merge step -/

/-- Weights after merging symbols `0` and `1` into a new symbol `0`; symbol `i + 2` becomes `i + 1`. -/
def mergeW (w : Nat → Nat) : Nat → Nat := fun i => if i = 0 then w 0 + w 1 else w (i + 1)

/-- Exchange step: if `w 0 ≤ w 1 ≤ w i` (`2 ≤ i`), every valid code on `m + 2` symbols costs at
least `w 0 + w 1` plus the cost of some valid code on the merged `m + 1` symbols. -/
theorem merge_step {L m : Nat} {w ℓ : Nat → Nat} (h01 : w 0 ≤ w 1)
    (hmin : ∀ i, 2 ≤ i → i < m + 2 → w 1 ≤ w i) (hv : Valid L ℓ (m + 2)) :
    ∃ ℓ', Valid L ℓ' (m + 1) ∧ w 0 + w 1 + cost (mergeW w) ℓ' (m + 1) ≤ cost w ℓ (m + 2) := by
  -- move a longest length to position 0
  obtain ⟨p, hp, hpmax⟩ := exists_argmax ℓ (m + 2) (by omega)
  have hw0p : w 0 ≤ w p := by
    by_cases e0 : p = 0; (subst e0; exact Nat.le_refl _)
    by_cases e1 : p = 1; (subst e1; exact h01)
    exact Nat.le_trans h01 (hmin p (by omega) hp)
  obtain ⟨hv1, hc1⟩ := swap_step (w := w) (by omega : 0 < m + 2) hp hw0p (hpmax 0 (by omega)) hv
  let ℓ1 := swapAt ℓ 0 p
  have hl1max : ∀ i < m + 2, ℓ1 i ≤ ℓ1 0 := by
    intro i hi
    have h0 : ℓ1 0 = ℓ p := by simp [ℓ1, swapAt]
    rw [h0]; dsimp only [ℓ1, swapAt]
    split; exact hpmax p hp; split; exact hpmax 0 (by omega); exact hpmax i hi
  -- move a longest remaining length to position 1
  obtain ⟨q', hq', hqmax'⟩ := exists_argmax (fun i => ℓ1 (i + 1)) (m + 1) (by omega)
  have hw1q : w 1 ≤ w (q' + 1) := by
    by_cases e : q' = 0; (subst e; exact Nat.le_refl _)
    exact hmin (q' + 1) (by omega) (by omega)
  obtain ⟨hv2, hc2⟩ := swap_step (w := w) (by omega : 1 < m + 2) (by omega : q' + 1 < m + 2) hw1q
    (hqmax' 0 (by omega)) hv1
  let ℓ2 := swapAt ℓ1 1 (q' + 1)
  have e20 : ℓ2 0 = ℓ1 0 := by simp [ℓ2, swapAt]
  have e21 : ℓ2 1 = ℓ1 (q' + 1) := by simp [ℓ2, swapAt]
  have hA : ℓ2 1 ≤ ℓ2 0 := by rw [e20, e21]; exact hl1max _ (by omega)
  have hB : ∀ i, 2 ≤ i → i < m + 2 → ℓ2 i ≤ ℓ2 1 := by
    intro i hi1 hi2; rw [e21]
    dsimp only [ℓ2, swapAt]
    rw [ite_eq_right (show ¬ i = 1 by omega)]
    split
    · exact hqmax' 0 (by omega)
    · have := hqmax' (i - 1) (by omega); rw [show i - 1 + 1 = i by omega] at this; exact this
  -- the merged code
  let B := ℓ2 1
  let ℓ' : Nat → Nat := fun i => if i = 0 then B - 1 else ℓ2 (i + 1)
  have hBL : B ≤ L := hv2.1 1 (by omega)
  have hpos : 1 ≤ 2 ^ (L - ℓ2 0) := Nat.one_le_two_pow
  let D := 2 ^ (L - B)
  have hk2 : 2 ^ (L - ℓ2 0) + D + rs (fun i => 2 ^ (L - ℓ2 (i + 2))) m ≤ 2 ^ L := by
    have := hv2.2; unfold kraft at this; rw [rs_shift2] at this; exact this
  have hB1 : 1 ≤ B := by
    apply Classical.byContradiction; intro h
    have hD : D = 2 ^ L := by show 2 ^ (L - B) = 2 ^ L; rw [show B = 0 by omega, Nat.sub_zero]
    omega
  have hDdvdR : D ∣ rs (fun i => 2 ^ (L - ℓ2 (i + 2))) m := by
    apply rs_dvd; intro i hi
    have hle := hB (i + 2) (by omega) (by omega)
    refine ⟨2 ^ (B - ℓ2 (i + 2)), ?_⟩
    rw [← Nat.pow_add]; congr 1; dsimp only [B] at *; omega
  have hDdvdL : D ∣ 2 ^ L := Nat.pow_dvd_pow 2 (Nat.sub_le L B)
  have hD2 : 2 ^ (L - (B - 1)) = 2 * D := by
    rw [show L - (B - 1) = (L - B) + 1 by omega, Nat.pow_succ]; dsimp only [D]; omega
  refine ⟨ℓ', ⟨fun i hi => ?_, ?_⟩, ?_⟩
  · dsimp only [ℓ']; split; omega; exact hv2.1 (i + 1) (by omega)
  · unfold kraft; rw [rs_shift]
    have e1 : rs (fun i => 2 ^ (L - ℓ' (i + 1))) m = rs (fun i => 2 ^ (L - ℓ2 (i + 2))) m :=
      rs_congr (fun i _ => by simp [ℓ'])
    have e0 : 2 ^ (L - ℓ' 0) = 2 * D := by simp only [ℓ', ↓reduceIte]; exact hD2
    rw [e1, e0]
    obtain ⟨k, hk⟩ := hDdvdR
    obtain ⟨j, hj⟩ := hDdvdL
    have hk2' : D * k + D < D * j := by
      rw [hk, hj] at hk2; omega
    have hlt : k + 1 < j := by
      have : D * (k + 1) < D * j := by rw [Nat.mul_add, Nat.mul_one]; exact hk2'
      exact Nat.lt_of_mul_lt_mul_left this
    have : D * (k + 2) ≤ D * j := Nat.mul_le_mul_left D (by omega)
    rw [hk, hj]; rw [Nat.mul_add] at this; omega
  · have ec2 : cost w ℓ2 (m + 2) = w 0 * ℓ2 0 + w 1 * ℓ2 1 + rs (fun i => w (i + 2) * ℓ2 (i + 2)) m := by
      unfold cost; rw [rs_shift2]
    have ec' : cost (mergeW w) ℓ' (m + 1) = (w 0 + w 1) * (B - 1) + rs (fun i => w (i + 2) * ℓ2 (i + 2)) m := by
      unfold cost; rw [rs_shift]
      have : rs (fun i => mergeW w (i + 1) * ℓ' (i + 1)) m = rs (fun i => w (i + 2) * ℓ2 (i + 2)) m :=
        rs_congr (fun i _ => by simp [mergeW, ℓ'])
      rw [this]; simp [mergeW, ℓ']
    have hcl : cost w ℓ2 (m + 2) ≤ cost w ℓ (m + 2) := Nat.le_trans hc2 hc1
    have hm1 : w 0 * B ≤ w 0 * ℓ2 0 := Nat.mul_le_mul_left _ hA
    have hexp : (w 0 + w 1) * (B - 1) + (w 0 + w 1) = w 0 * B + w 1 * B := by
      rw [← Nat.add_mul]
      obtain ⟨b, hb⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
      rw [hb, Nat.add_sub_cancel, Nat.mul_succ]
    rw [ec']; dsimp only [B] at hexp hm1 ⊢; omega

/-! ## 4. Huffman merge sequences are optimal -/

/-- `HuffCost m w c`: some sequence of "merge the two least weights" steps on `w 0, …, w (m-1)`
has total merged weight `c` (the internal-node weight sum, i.e. `Σ w i * depth i`). -/
inductive HuffCost : Nat → (Nat → Nat) → Nat → Prop
  | base {m : Nat} {w : Nat → Nat} (hm : m ≤ 1) : HuffCost m w 0
  | merge {m : Nat} {w : Nat → Nat} {c : Nat} (h01 : w 0 ≤ w 1)
      (hmin : ∀ i, 2 ≤ i → i < m + 2 → w 1 ≤ w i) :
      HuffCost (m + 1) (mergeW w) c → HuffCost (m + 2) w (c + w 0 + w 1)
  | perm {m : Nat} {w : Nat → Nat} {c : Nat} (σ : Nat → Nat) (hσ : ∀ i < m, σ i < m)
      (hinj : ∀ i j, i < m → j < m → σ i = σ j → i = j) :
      HuffCost m (fun i => w (σ i)) c → HuffCost m w c

/-- **Huffman optimality.** A Huffman merge cost is at most the cost of every valid code. -/
theorem huffCost_le {L : Nat} {m : Nat} {w : Nat → Nat} {c : Nat} (h : HuffCost m w c) :
    ∀ ℓ, Valid L ℓ m → c ≤ cost w ℓ m := by
  induction h with
  | base _ => intro _ _; exact Nat.zero_le _
  | merge h01 hmin _ ih =>
    intro ℓ hv
    obtain ⟨ℓ', hv', hle⟩ := merge_step h01 hmin hv
    have := ih ℓ' hv'; omega
  | @perm m w c σ hσ hinj _ ih =>
    intro ℓ hv
    have hv' : Valid L (fun i => ℓ (σ i)) m := by
      refine ⟨fun i hi => hv.1 _ (hσ i hi), ?_⟩
      have := hv.2; unfold kraft at *
      rw [rs_perm σ (fun i => 2 ^ (L - ℓ i)) m hσ hinj]; exact this
    have := ih _ hv'
    unfold cost at *
    rw [rs_perm σ (fun i => w i * ℓ i) m hσ hinj] at this; exact this


/-! ## 5. Huffman depth assignments -/

/-- `HuffLen m w d`: `d` is the leaf-depth assignment of some Huffman merge tree on `w 0, …, w (m-1)`
(the two merged leaves sit one level below their merged node; a lone root has depth `0`). -/
inductive HuffLen : Nat → (Nat → Nat) → (Nat → Nat) → Prop
  | base0 {w d : Nat → Nat} : HuffLen 0 w d
  | base1 {w d : Nat → Nat} (hd : d 0 = 0) : HuffLen 1 w d
  | merge {m : Nat} {w d d' : Nat → Nat} (h01 : w 0 ≤ w 1)
      (hmin : ∀ i, 2 ≤ i → i < m + 2 → w 1 ≤ w i)
      (hd0 : d 0 = d' 0 + 1) (hd1 : d 1 = d' 0 + 1) (hds : ∀ i < m, d (i + 2) = d' (i + 1)) :
      HuffLen (m + 1) (mergeW w) d' → HuffLen (m + 2) w d
  | perm {m : Nat} {w d : Nat → Nat} (σ : Nat → Nat) (hσ : ∀ i < m, σ i < m)
      (hinj : ∀ i j, i < m → j < m → σ i = σ j → i = j) :
      HuffLen m (fun i => w (σ i)) (fun i => d (σ i)) → HuffLen m w d

/-- The depth cost of a Huffman tree is its merge cost. -/
theorem huffLen_cost {m : Nat} {w d : Nat → Nat} (h : HuffLen m w d) : HuffCost m w (cost w d m) := by
  induction h with
  | base0 => exact HuffCost.base (by omega)
  | @base1 w d hd =>
    have : cost w d 1 = 0 := by simp [cost, rs_succ, hd]
    rw [this]; exact HuffCost.base (by omega)
  | @merge m w d d' h01 hmin hd0 hd1 hds _ ih =>
    have e2 : cost w d (m + 2) = w 0 * d 0 + w 1 * d 1 + rs (fun i => w (i + 2) * d (i + 2)) m := by
      unfold cost; rw [rs_shift2]
    have e1 : cost (mergeW w) d' (m + 1) = (w 0 + w 1) * d' 0 + rs (fun i => w (i + 2) * d (i + 2)) m := by
      unfold cost; rw [rs_shift]
      have : rs (fun i => mergeW w (i + 1) * d' (i + 1)) m = rs (fun i => w (i + 2) * d (i + 2)) m :=
        rs_congr (fun i hi => by simp [mergeW, hds i hi])
      rw [this]; simp [mergeW]
    have : cost w d (m + 2) = cost (mergeW w) d' (m + 1) + w 0 + w 1 := by
      rw [e2, e1, hd0, hd1, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_one]; omega
    rw [this]; exact HuffCost.merge h01 hmin ih
  | @perm m w d σ hσ hinj _ ih =>
    have : cost (fun i => w (σ i)) (fun i => d (σ i)) m = cost w d m := by
      unfold cost; exact rs_perm σ (fun i => w i * d i) m hσ hinj
    rw [this] at ih; exact HuffCost.perm σ hσ hinj ih

/-- **Optimality of Huffman depths.** -/
theorem huffLen_opt {L m : Nat} {w d ℓ : Nat → Nat} (h : HuffLen m w d) (hv : Valid L ℓ m) :
    cost w d m ≤ cost w ℓ m :=
  huffCost_le (huffLen_cost h) ℓ hv

/-! ## 6. Transfer to a full alphabet with unused (zero-weight) symbols -/

theorem rs_comp_le {P G : Nat → Nat} {m N : Nat} (hP : ∀ i < m, P i < N)
    (hinj : ∀ i j, i < m → j < m → P i = P j → i = j) :
    rs (fun i => G (P i)) m ≤ rs G N := by
  rw [rs_image P G m N hP]
  refine rs_le (fun v _ => ?_)
  have h := Nat.mul_le_mul_right (G v) (cnt_le_one P m v hinj)
  rw [Nat.one_mul] at h; exact h

theorem rs_comp_eq {P f G : Nat → Nat} {m N : Nat} (hP : ∀ i < m, P i < N)
    (hinj : ∀ i j, i < m → j < m → P i = P j → i = j)
    (hcov : ∀ v < N, f v ≠ 0 → ∃ i < m, P i = v) :
    rs (fun i => f (P i) * G (P i)) m = rs (fun v => f v * G v) N := by
  rw [rs_image P (fun v => f v * G v) m N hP]
  apply rs_congr; intro v hv
  by_cases hf : f v = 0
  · simp [hf]
  · obtain ⟨i, hi, e⟩ := hcov v hv hf
    have h1 := cnt_pos (P := P) hi e
    have h2 := cnt_le_one P m v hinj
    rw [show cnt P m v = 1 by omega, Nat.one_mul]

/-- If the used symbols `ι 0, …, ι (m-1)` of an `N`-symbol alphabet carry Huffman depths `len`,
then `len` is at least as cheap as every Kraft-valid code on the whole alphabet. This is the
shape of each conjunct of `DynTreeNearOpt` with gap `0` (`L = 16`). -/
theorem huff_full_opt {L m N : Nat} {ι f len : Nat → Nat}
    (hι : ∀ j < m, ι j < N) (hinj : ∀ i j, i < m → j < m → ι i = ι j → i = j)
    (hcov : ∀ v < N, f v ≠ 0 → ∃ j < m, ι j = v)
    (hH : HuffLen m (fun j => f (ι j)) (fun j => len (ι j)))
    (alt : Nat → Nat) (haltL : ∀ i < N, alt i ≤ L)
    (hk : rs (fun i => 2 ^ (L - alt i)) N ≤ 2 ^ L) :
    rs (fun i => f i * len i) N ≤ rs (fun i => f i * alt i) N := by
  have hv : Valid L (fun j => alt (ι j)) m :=
    ⟨fun j hj => haltL _ (hι j hj), Nat.le_trans (rs_comp_le (G := fun i => 2 ^ (L - alt i)) hι hinj) hk⟩
  have := huffLen_opt hH hv
  unfold cost at this
  rw [rs_comp_eq hι hinj hcov, rs_comp_eq hι hinj hcov] at this
  exact this

/-! ## 7. No clamping below `fib 18` -/

theorem fib_18 : fib 18 = 2584 := by decide

/-- A leaf of weight `≥ 1` at depth `d` in a Huffman tree of root weight `W < 2584` has `d ≤ 15`
(with the ancestor chain of `fibChain_bound`); so `gen_bitlen` (`max_length = 15`) never clamps. -/
theorem depth_le_15_of_weight {d w W : Nat} (hw : 1 ≤ w) (hW : W < 2584)
    (hchain : w * fib (d + 1) + fib d ≤ W) : d ≤ 15 := by
  apply Classical.byContradiction; intro hd
  have h1 : fib (d + 2) ≤ w * fib (d + 1) + fib d := by
    rw [fib_add_two]; have := Nat.le_mul_of_pos_left (fib (d + 1)) hw; omega
  have := fib_mono (show 18 ≤ d + 2 by omega); rw [fib_18] at this; omega

/-- Same for the bit-length tree (`max_length = 7`): no clamping when the weight is `< fib 10 = 55`. -/
theorem depth_le_7_of_weight {d w W : Nat} (hw : 1 ≤ w) (hW : W < 55)
    (hchain : w * fib (d + 1) + fib d ≤ W) : d ≤ 7 := by
  apply Classical.byContradiction; intro hd
  have h1 : fib (d + 2) ≤ w * fib (d + 1) + fib d := by
    rw [fib_add_two]; have := Nat.le_mul_of_pos_left (fib (d + 1)) hw; omega
  have := fib_mono (show 10 ≤ d + 2 by omega); rw [show fib 10 = 55 by decide] at this; omega

/-- **Fibonacci depth bound for Huffman trees.** If every weight is at least `μ`, a leaf of weight
`w i` at depth `d i` satisfies `w i * fib (d i + 1) + μ * fib (d i) ≤ Σ w` (so with `μ = 1`,
depth `d` forces total weight `≥ fib (d + 2)`, and `d i ≲ log_φ (W / w i)`). -/
theorem huffLen_fib {m : Nat} {w d : Nat → Nat} (h : HuffLen m w d) :
    ∀ μ, (∀ i < m, μ ≤ w i) → ∀ i < m, w i * fib (d i + 1) + μ * fib (d i) ≤ rs w m := by
  induction h with
  | base0 => intro _ _ i hi; omega
  | @base1 w d hd =>
    intro μ _ i hi
    rw [show i = 0 by omega, hd]; simp [rs_succ, fib_one, fib_zero]
  | @merge m w d d' h01 hmin hd0 hd1 hds _ ih =>
    intro μ hμ i hi
    have hW : rs (mergeW w) (m + 1) = rs w (m + 2) := by
      rw [rs_shift, rs_shift2]
      have : rs (fun i => mergeW w (i + 1)) m = rs (fun i => w (i + 2)) m := rs_congr (fun i _ => by simp [mergeW])
      rw [this]; simp [mergeW]
    have ih' := ih (w 1) (fun j hj => by
      by_cases e : j = 0
      · subst e; simp [mergeW]
      · simp only [mergeW, e, ↓reduceIte]; exact hmin (j + 1) (by omega) (by omega))
    rw [hW] at ih'
    have hμ0 := hμ 0 (by omega)
    have hμ1 := hμ 1 (by omega)
    by_cases e0 : i = 0
    · subst e0
      have h0 := ih' 0 (by omega)
      simp only [mergeW, ↓reduceIte] at h0
      rw [hd0, show d' 0 + 1 + 1 = d' 0 + 2 by omega, fib_add_two, Nat.mul_add]
      rw [Nat.add_mul] at h0
      have := Nat.mul_le_mul_right (fib (d' 0)) h01
      have := Nat.mul_le_mul_right (fib (d' 0 + 1)) (Nat.le_trans hμ0 h01)
      omega
    · by_cases e1 : i = 1
      · subst e1
        have h0 := ih' 0 (by omega)
        simp only [mergeW, ↓reduceIte] at h0
        rw [hd1, show d' 0 + 1 + 1 = d' 0 + 2 by omega, fib_add_two, Nat.mul_add]
        rw [Nat.add_mul] at h0
        have := Nat.mul_le_mul_right (fib (d' 0 + 1)) hμ0
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        have h0 := ih' (j + 1) (by omega)
        simp only [mergeW, show j + 1 ≠ 0 by omega, ↓reduceIte] at h0
        rw [show j + 1 + 1 = j + 2 by omega] at h0
        rw [hds j (by omega)]
        have := Nat.mul_le_mul_right (fib (d' (j + 1))) (show μ ≤ w 1 from hμ1)
        omega
  | @perm m w d σ hσ hinj _ ih =>
    intro μ hμ i hi
    have ih' := ih μ (fun j hj => hμ (σ j) (hσ j hj))
    rw [rs_perm σ w m hσ hinj] at ih'
    obtain ⟨j, hj, e⟩ := inj_surj σ m hσ hinj i hi
    have := ih' j hj; dsimp only at this; rw [e] at this; exact this

/-- Leaves of weight `≥ 1` of a Huffman tree with total weight `< fib 18 = 2584` have depth `≤ 15`. -/
theorem huffLen_depth_le_15 {m : Nat} {w d : Nat → Nat} (h : HuffLen m w d)
    (hpos : ∀ i < m, 1 ≤ w i) (hW : rs w m < 2584) : ∀ i < m, d i ≤ 15 := by
  intro i hi
  have := huffLen_fib h 1 hpos i hi
  rw [Nat.one_mul] at this
  exact depth_le_15_of_weight (hpos i hi) hW this

/-! ## 8. `DynTreeNearOpt`-shaped conclusions (gap `0`) -/

/-- One conjunct of `DynTreeNearOpt` (with gap `0`) for a Huffman tree on the used symbols. -/
theorem nearOpt_of_huffLen {m N : Nat} {ι f len : Nat → Nat}
    (hι : ∀ j < m, ι j < N) (hinj : ∀ i j, i < m → j < m → ι i = ι j → i = j)
    (hcov : ∀ v < N, f v ≠ 0 → ∃ j < m, ι j = v)
    (hH : HuffLen m (fun j => f (ι j)) (fun j => len (ι j))) :
    ∀ alt : Nat → Nat, (∀ i < N, 1 ≤ alt i ∧ alt i ≤ 16) →
      rs (fun i => 2 ^ (16 - alt i)) N ≤ 2 ^ 16 →
      rs (fun i => f i * len i) N ≤ rs (fun i => f i * alt i) N + 0 :=
  fun alt halt hk => huff_full_opt hι hinj hcov hH alt (fun i hi => (halt i hi).2) hk

/-- The forced-dummy case of `build_tree` (fewer than two used symbols): every used symbol gets
length `≤ 1`, which no code with lengths `≥ 1` beats. -/
theorem nearOpt_of_len_le_one {N : Nat} {f len : Nat → Nat}
    (hlen : ∀ i < N, f i ≠ 0 → len i ≤ 1) :
    ∀ alt : Nat → Nat, (∀ i < N, 1 ≤ alt i ∧ alt i ≤ 16) →
      rs (fun i => 2 ^ (16 - alt i)) N ≤ 2 ^ 16 →
      rs (fun i => f i * len i) N ≤ rs (fun i => f i * alt i) N + 0 := by
  intro alt halt _
  rw [Nat.add_zero]
  refine rs_le (fun i hi => ?_)
  by_cases hf : f i = 0
  · simp [hf]
  · exact Nat.mul_le_mul_left _ (Nat.le_trans (hlen i hi hf) (halt i hi).1)

/-! ## 9. Heap-array form of one `build_tree` merge (for the Loop-3 invariant) -/

/-- `HuffLen` only depends on the weights and depths inside its range. -/
theorem HuffLen.congr {m : Nat} {w d : Nat → Nat} (h : HuffLen m w d) :
    ∀ w' d' : Nat → Nat, (∀ i < m, w i = w' i) → (∀ i < m, d i = d' i) → HuffLen m w' d' := by
  induction h with
  | base0 => intro _ _ _ _; exact HuffLen.base0
  | base1 hd => intro w' d' _ hdd; exact HuffLen.base1 (by rw [← hdd 0 (by omega)]; exact hd)
  | @merge m w d dm h01 hmin hd0 hd1 hds _ ih =>
    intro w' d' hww hdd
    have hw0 := hww 0 (by omega); have hw1 := hww 1 (by omega)
    refine HuffLen.merge (d' := dm) (by omega) (fun i hi1 hi2 => ?_) (by rw [← hdd 0 (by omega)]; exact hd0)
      (by rw [← hdd 1 (by omega)]; exact hd1) (fun i hi => by rw [← hdd (i + 2) (by omega)]; exact hds i hi)
      (ih _ dm (fun i hi => ?_) (fun _ _ => rfl))
    · rw [← hww i hi2, ← hw1]; exact hmin i hi1 hi2
    · by_cases e : i = 0
      · subst e; simp [mergeW, hw0, hw1]
      · simp only [mergeW, e, ↓reduceIte]; exact hww (i + 1) (by omega)
  | @perm m w d σ hσ hinj _ ih =>
    intro w' d' hww hdd
    exact HuffLen.perm σ hσ hinj (ih _ _ (fun i hi => hww _ (hσ i hi)) (fun i hi => hdd _ (hσ i hi)))

/-- Transport a Huffman depth assignment along a 1-indexed heap permutation (`PermOn`). -/
theorem huffLen_permOn {M : Nat} {A B fw d : Nat → Nat} (hp : PermOn A B M)
    (h : HuffLen M (fun i => fw (A (i + 1))) (fun i => d (A (i + 1)))) :
    HuffLen M (fun i => fw (B (i + 1))) (fun i => d (B (i + 1))) := by
  obtain ⟨σ, hr, hinj, he⟩ := hp
  let τ : Nat → Nat := fun i => σ (i + 1) - 1
  have hτ : ∀ i < M, τ i < M := fun i hi => by have := hr (i + 1) (by omega) (by omega); dsimp only [τ]; omega
  have hτi : ∀ i j, i < M → j < M → τ i = τ j → i = j := fun i j hi hj e => by
    have := hr (i + 1) (by omega) (by omega); have := hr (j + 1) (by omega) (by omega)
    have := hinj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by dsimp only [τ] at e; omega)
    omega
  have hA : ∀ i < M, A (i + 1) = B (τ i + 1) := fun i hi => by
    have := hr (i + 1) (by omega) (by omega)
    rw [he (i + 1) (by omega) (by omega)]; dsimp only [τ]; rw [Nat.sub_add_cancel this.1]
  refine HuffLen.perm τ hτ hτi (h.congr _ _ (fun i hi => ?_) (fun i hi => ?_))
  · show fw (A (i + 1)) = fw (B (τ i + 1)); rw [hA i hi]
  · show d (A (i + 1)) = d (B (τ i + 1)); rw [hA i hi]

/-- **One Loop-3 merge of `build_tree`, in heap-array form.** `Hcur[1 .. m+2]` is the heap before
`pqremove`; `Hmid` is the heap after it (a permutation of `Hcur` with the root replaced by the last
element); `Hnext` is the heap after inserting the new node `z` at the root. If the two popped nodes
`Hcur 1`, `Hmid 1` are heap minima, `z` carries their summed weight, and both sit one level below
`z`, then a Huffman depth assignment of the new heap yields one of the old heap. Chaining this
backwards over the merges (as a continuation invariant of Loop 3) gives `HuffLen` for the leaves. -/
theorem huffLen_heap_step {m z : Nat} {fw d Hcur Hmid Hnext : Nat → Nat}
    (hp1 : PermOn Hmid (fun i => if i = 1 then Hcur (m + 2) else Hcur i) (m + 1))
    (hp2 : PermOn Hnext (fun i => if i = 1 then z else Hmid i) (m + 1))
    (hmin1 : ∀ i, 1 ≤ i → i ≤ m + 2 → fw (Hcur 1) ≤ fw (Hcur i))
    (hmin2 : ∀ i, 1 ≤ i → i ≤ m + 1 → fw (Hmid 1) ≤ fw (Hmid i))
    (hz : fw z = fw (Hcur 1) + fw (Hmid 1))
    (hdn : d (Hcur 1) = d z + 1) (hdm : d (Hmid 1) = d z + 1)
    (hnext : HuffLen (m + 1) (fun i => fw (Hnext (i + 1))) (fun i => d (Hnext (i + 1)))) :
    HuffLen (m + 2) (fun i => fw (Hcur (i + 1))) (fun i => d (Hcur (i + 1))) := by
  let N1 : Nat → Nat := fun i => if i = 1 then z else Hmid i
  have h1 : HuffLen (m + 1) (fun i => fw (N1 (i + 1))) (fun i => d (N1 (i + 1))) := huffLen_permOn hp2 hnext
  let X : Nat → Nat := fun i => if i = 0 then Hcur 1 else Hmid i
  obtain ⟨σ, hr, hinj, he⟩ := hp1
  have h01 : fw (X 0) ≤ fw (X 1) := by
    show fw (Hcur 1) ≤ fw (Hmid 1)
    rw [he 1 (by omega) (by omega)]
    have := hr 1 (by omega) (by omega)
    dsimp only; split
    · exact hmin1 (m + 2) (by omega) (by omega)
    · exact hmin1 (σ 1) this.1 (by omega)
  have h2 : HuffLen (m + 2) (fun i => fw (X i)) (fun i => d (X i)) := by
    refine HuffLen.merge (d' := fun i => d (N1 (i + 1))) h01 (fun i hi1 hi2 => ?_) ?_ ?_ (fun i hi => ?_)
      (h1.congr _ _ (fun i hi => ?_) (fun _ _ => rfl))
    · show fw (Hmid 1) ≤ fw (X i); simp only [X, show i ≠ 0 by omega, ↓reduceIte]
      exact hmin2 i (by omega) (by omega)
    · show d (Hcur 1) = d (N1 1) + 1; simp only [N1, ↓reduceIte]; exact hdn
    · show d (Hmid 1) = d (N1 1) + 1; simp only [N1, ↓reduceIte]; exact hdm
    · show d (X (i + 2)) = d (N1 (i + 1 + 1)); simp [X, N1]
    · by_cases e : i = 0
      · subst e; show fw (N1 1) = fw (X 0) + fw (X 1); simp only [N1, X, ↓reduceIte]; exact hz
      · show fw (N1 (i + 1)) = mergeW (fun i => fw (X i)) i
        simp only [N1, X, mergeW, e, ↓reduceIte, show i + 1 ≠ 1 by omega, show i + 1 ≠ 0 by omega]
  -- `X` (0-indexed) is a permutation of `Hcur[1 .. m+2]`
  let σ' : Nat → Nat := fun i => if i = 1 then 1 else if σ (i - 1) = 1 then m + 2 else σ (i - 1)
  have hpX : PermOn (fun i => X (i - 1)) Hcur (m + 2) := by
    refine ⟨σ', fun i hi1 hi2 => ?_, fun i i' a b c e heq => ?_, fun i hi1 hi2 => ?_⟩
    · dsimp only [σ']; split; omega
      have := hr (i - 1) (by omega) (by omega); split <;> omega
    · dsimp only [σ'] at heq
      by_cases e1 : i = 1 <;> by_cases e2 : i' = 1
      · omega
      · rw [ite_eq_left e1, ite_eq_right e2] at heq
        have := hr (i' - 1) (by omega) (by omega); split at heq <;> omega
      · rw [ite_eq_right e1, ite_eq_left e2] at heq
        have := hr (i - 1) (by omega) (by omega); split at heq <;> omega
      · rw [ite_eq_right e1, ite_eq_right e2] at heq
        have h3 := hr (i - 1) (by omega) (by omega); have h4 := hr (i' - 1) (by omega) (by omega)
        have : σ (i - 1) = σ (i' - 1) := by split at heq <;> split at heq <;> omega
        have := hinj (i - 1) (i' - 1) (by omega) (by omega) (by omega) (by omega) this
        omega
    · dsimp only [σ', X]
      by_cases e1 : i = 1
      · subst e1; simp
      · rw [ite_eq_right (show ¬ i - 1 = 0 by omega), ite_eq_right e1, he (i - 1) (by omega) (by omega)]
        dsimp only; split <;> rfl
  have h3 : HuffLen (m + 2) (fun i => fw (X (i + 1 - 1))) (fun i => d (X (i + 1 - 1))) :=
    h2.congr _ _ (fun i _ => by rw [Nat.add_sub_cancel]) (fun i _ => by rw [Nat.add_sub_cancel])
  exact huffLen_permOn hpX h3

/-- **All of `build_tree` Loop 3.** Heaps `Hc a` (size `K - a`), post-`pqremove` heaps `Hm a`, and
new nodes `z a`, with the per-merge facts of `huffLen_heap_step`, and a depth function with the
root at depth `0`, give a Huffman depth assignment of the initial heap `Hc 0`. -/
theorem huffLen_loop {K : Nat} {fw d z : Nat → Nat} (Hc Hm : Nat → Nat → Nat) (hK : 1 ≤ K)
    (hstep : ∀ a, a + 1 < K →
      PermOn (Hm a) (fun i => if i = 1 then Hc a (K - a) else Hc a i) (K - a - 1) ∧
      PermOn (Hc (a + 1)) (fun i => if i = 1 then z a else Hm a i) (K - a - 1) ∧
      (∀ i, 1 ≤ i → i ≤ K - a → fw (Hc a 1) ≤ fw (Hc a i)) ∧
      (∀ i, 1 ≤ i → i ≤ K - a - 1 → fw (Hm a 1) ≤ fw (Hm a i)) ∧
      fw (z a) = fw (Hc a 1) + fw (Hm a 1) ∧
      d (Hc a 1) = d (z a) + 1 ∧ d (Hm a 1) = d (z a) + 1)
    (hroot : d (Hc (K - 1) 1) = 0) :
    HuffLen K (fun i => fw (Hc 0 (i + 1))) (fun i => d (Hc 0 (i + 1))) := by
  have key : ∀ j, j + 1 ≤ K →
      HuffLen (j + 1) (fun i => fw (Hc (K - 1 - j) (i + 1))) (fun i => d (Hc (K - 1 - j) (i + 1))) := by
    intro j
    induction j with
    | zero => intro _; exact HuffLen.base1 (by rw [Nat.sub_zero]; exact hroot)
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hstep (K - 1 - (j + 1)) (by omega)
      have e1 : K - (K - 1 - (j + 1)) = j + 2 := by omega
      have e2 : K - (K - 1 - (j + 1)) - 1 = j + 1 := by omega
      have e3 : K - 1 - (j + 1) + 1 = K - 1 - j := by omega
      rw [e2, e1] at h1; rw [e2, e3] at h2; rw [e1] at h3; rw [e2] at h4
      exact huffLen_heap_step (m := j) h1 h2 h3 h4 h5 h6 h7 ih'
  have := key (K - 1) (by omega)
  rw [show K - 1 + 1 = K by omega, show K - 1 - (K - 1) = 0 by omega] at this
  exact this

/-! ## 10. Kraft counting (entropy-free lower bounds on code cost) -/

/-- A code of maximum length `L` has at most `2 ^ t` codewords of length `≤ t`. -/
theorem kraft_count_le {L t m : Nat} {ℓ : Nat → Nat} (ht : t ≤ L) (hv : Valid L ℓ m) :
    rs (fun i => if ℓ i ≤ t then 1 else 0) m ≤ 2 ^ t := by
  have hle : rs (fun i => (if ℓ i ≤ t then 1 else 0) * 2 ^ (L - t)) m ≤ kraft L ℓ m :=
    rs_le (fun i _ => by
      split
      · rw [Nat.one_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      · rw [Nat.zero_mul]; exact Nat.zero_le _)
  have e : rs (fun i => (if ℓ i ≤ t then 1 else 0) * 2 ^ (L - t)) m =
      2 ^ (L - t) * rs (fun i => if ℓ i ≤ t then 1 else 0) m := by
    rw [← rs_mul]; exact rs_congr (fun i _ => Nat.mul_comm _ _)
  have h2 : 2 ^ (L - t) * rs (fun i => if ℓ i ≤ t then 1 else 0) m ≤ 2 ^ (L - t) * 2 ^ t := by
    rw [← Nat.pow_add, show L - t + t = L by omega, ← e]; exact Nat.le_trans hle hv.2
  exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos _)

end Zlib.Proof.Math.HuffmanOpt
