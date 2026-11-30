import Zlib.Proof.Math.HuffmanOpt

/-!
# Huffman Optimality of `build_tree` Merge Histories (`Zlib.Proof.Math.HuffmanOpt2`)

Pure glue between the `build_tree` Loop-3 merge history and `Zlib.Proof.Math.HuffmanOpt`:

- `MergeStep` / `MergeHist`: the per-merge "two least weights" facts recorded by Loop 3
  (`mergeHist_init`, `mergeHist_step`).
- `huff_noclamp`: below total weight `2584 = fib 18`, the `gen_bitlen` lengths clamped at `15` are
  the exact Huffman depths, and every internal node has depth `≤ 14` (so no overflow).
- `nearOpt_of_mergeHist`: the gap-`0` `DynTreeNearOpt` conjunct for the final tree.
-/

namespace Zlib.Proof.Math.HuffmanOpt2

open Zlib.Proof.Math.Trees Zlib.Proof.Math.HuffmanOpt

/-! ## 1. Sums over 1-indexed heap arrays -/

theorem rs_permOn {M : Nat} {A B F : Nat → Nat} (hp : PermOn A B M) :
    rs (fun i => F (A (i + 1))) M = rs (fun i => F (B (i + 1))) M := by
  obtain ⟨σ, hr, hinj, he⟩ := hp
  let τ : Nat → Nat := fun i => σ (i + 1) - 1
  have hτ : ∀ i < M, τ i < M := fun i hi => by
    have := hr (i + 1) (by omega) (by omega); dsimp only [τ]; omega
  have hτi : ∀ i j, i < M → j < M → τ i = τ j → i = j := fun i j hi hj e => by
    have := hr (i + 1) (by omega) (by omega); have := hr (j + 1) (by omega) (by omega)
    have := hinj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by dsimp only [τ] at e; omega)
    omega
  have hA : ∀ i < M, A (i + 1) = B (τ i + 1) := fun i hi => by
    have := hr (i + 1) (by omega) (by omega)
    rw [he (i + 1) (by omega) (by omega)]; dsimp only [τ]; rw [Nat.sub_add_cancel this.1]
  rw [rs_congr (G := fun i => (fun j => F (B (j + 1))) (τ i)) (fun i hi => by simp only; rw [hA i hi])]
  exact rs_perm τ (fun j => F (B (j + 1))) M hτ hτi

theorem rs_repl_root {F H B : Nat → Nat} {x M : Nat} (hB : ∀ i, B i = if i = 1 then x else H i) :
    rs (fun i => F (B (i + 1))) (M + 1) + F (H 1) = rs (fun i => F (H (i + 1))) (M + 1) + F x := by
  have h1 : rs (fun i => F (B (i + 1))) (M + 1) = F (B 1) + rs (fun i => F (B (i + 1 + 1))) M := rs_shift _ M
  have h2 : rs (fun i => F (H (i + 1))) (M + 1) = F (H 1) + rs (fun i => F (H (i + 1 + 1))) M := rs_shift _ M
  have e : rs (fun i => F (B (i + 1 + 1))) M = rs (fun i => F (H (i + 1 + 1))) M :=
    rs_congr (fun i _ => by rw [hB, ite_eq_right (by omega)])
  have e0 : B 1 = x := by rw [hB, ite_eq_left rfl]
  rw [h1, h2, e, e0]; omega

theorem permOn_pos {M : Nat} {A B : Nat → Nat} {P : Nat → Prop} (hp : PermOn A B M)
    (h : ∀ i, 1 ≤ i → i ≤ M → P (B i)) : ∀ i, 1 ≤ i → i ≤ M → P (A i) := by
  obtain ⟨σ, hr, _, he⟩ := hp
  intro i h1 h2; rw [he i h1 h2]; exact h _ (hr i h1 h2).1 (hr i h1 h2).2

/-! ## 2. Weight conservation along the merge loop -/

theorem fwd_weight {K W : Nat} {fw z : Nat → Nat} (Hc Hm : Nat → Nat → Nat)
    (hstep : ∀ a, a + 1 < K →
      PermOn (Hm a) (fun i => if i = 1 then Hc a (K - a) else Hc a i) (K - a - 1) ∧
      PermOn (Hc (a + 1)) (fun i => if i = 1 then z a else Hm a i) (K - a - 1) ∧
      fw (z a) = (fw (Hc a 1) + fw (Hm a 1)) % 65536)
    (hpos : ∀ i, 1 ≤ i → i ≤ K → 1 ≤ fw (Hc 0 i))
    (hW0 : rs (fun i => fw (Hc 0 (i + 1))) K = W) (hW : W < 65536) :
    ∀ a, a < K → (rs (fun i => fw (Hc a (i + 1))) (K - a) = W ∧
      (∀ i, 1 ≤ i → i ≤ K - a → 1 ≤ fw (Hc a i))) ∧
      (a + 1 < K → fw (z a) = fw (Hc a 1) + fw (Hm a 1) ∧
        ∀ i, 1 ≤ i → i ≤ K - a - 1 → 1 ≤ fw (Hm a i)) := by
  have key : ∀ a, a < K → rs (fun i => fw (Hc a (i + 1))) (K - a) = W ∧
      (∀ i, 1 ≤ i → i ≤ K - a → 1 ≤ fw (Hc a i)) := by
    intro a
    induction a with
    | zero => intro _; exact ⟨hW0, hpos⟩
    | succ a ih =>
      intro ha
      obtain ⟨hs, hp⟩ := ih (by omega)
      obtain ⟨hp1, hp2, hz⟩ := hstep a ha
      obtain ⟨M', hM'⟩ : ∃ M', K - a = M' + 2 := ⟨K - a - 2, by omega⟩
      rw [show K - a - 1 = M' + 1 by omega] at hp1 hp2
      have hmid := rs_permOn (F := fw) hp1
      have hr1 := rs_repl_root (F := fw) (H := Hc a) (x := Hc a (K - a)) (M := M')
        (B := fun i => if i = 1 then Hc a (K - a) else Hc a i) (fun _ => rfl)
      have hnext := rs_permOn (F := fw) hp2
      have hr2 := rs_repl_root (F := fw) (H := Hm a) (x := z a) (M := M')
        (B := fun i => if i = 1 then z a else Hm a i) (fun _ => rfl)
      have hlast : rs (fun i => fw (Hc a (i + 1))) (M' + 2) =
          rs (fun i => fw (Hc a (i + 1))) (M' + 1) + fw (Hc a (K - a)) := by
        rw [rs_succ]; rw [show M' + 1 + 1 = K - a by omega]
      rw [hM'] at hs
      have hm1 : fw (Hm a (0 + 1)) ≤ rs (fun i => fw (Hm a (i + 1))) (M' + 1) :=
        le_rs (F := fun i => fw (Hm a (i + 1))) (by omega)
      have hsum : fw (Hc a 1) + fw (Hm a 1) < 65536 := by simp only [Nat.zero_add] at hm1; omega
      rw [Nat.mod_eq_of_lt hsum] at hz
      have hposm : ∀ i, 1 ≤ i → i ≤ M' + 1 → 1 ≤ fw (Hm a i) :=
        permOn_pos (P := fun u => 1 ≤ fw u) hp1 (fun i h1 h2 => by
          split
          · exact hp (K - a) (by omega) (Nat.le_refl _)
          · exact hp i h1 (by omega))
      refine ⟨by rw [show K - (a + 1) = M' + 1 by omega]; omega, fun i h1 h2 => ?_⟩
      exact permOn_pos (P := fun u => 1 ≤ fw u) hp2 (fun i h1 h2 => by
          split
          · rw [hz]; have := hp 1 (Nat.le_refl _) (by omega); omega
          · exact hposm i h1 h2) i h1 (by omega)
  intro a ha
  refine ⟨key a ha, fun ha1 => ?_⟩
  obtain ⟨hs, hp⟩ := key a ha
  obtain ⟨hp1, _, hz⟩ := hstep a ha1
  obtain ⟨M', hM'⟩ : ∃ M', K - a = M' + 2 := ⟨K - a - 2, by omega⟩
  rw [show K - a - 1 = M' + 1 by omega] at hp1
  have hmid := rs_permOn (F := fw) hp1
  have hr1 := rs_repl_root (F := fw) (H := Hc a) (x := Hc a (K - a)) (M := M')
    (B := fun i => if i = 1 then Hc a (K - a) else Hc a i) (fun _ => rfl)
  have hlast : rs (fun i => fw (Hc a (i + 1))) (M' + 2) =
      rs (fun i => fw (Hc a (i + 1))) (M' + 1) + fw (Hc a (K - a)) := by
    rw [rs_succ]; rw [show M' + 1 + 1 = K - a by omega]
  rw [hM'] at hs
  have hm1 : fw (Hm a (0 + 1)) ≤ rs (fun i => fw (Hm a (i + 1))) (M' + 1) :=
    le_rs (F := fun i => fw (Hm a (i + 1))) (by omega)
  have hsum : fw (Hc a 1) + fw (Hm a 1) < 65536 := by simp only [Nat.zero_add] at hm1; omega
  refine ⟨by rw [hz, Nat.mod_eq_of_lt hsum], fun i h1 h2 => ?_⟩
  exact permOn_pos (P := fun u => 1 ≤ fw u) hp1 (fun i h1 h2 => by
    split
    · exact hp (K - a) (by omega) (Nat.le_refl _)
    · exact hp i h1 (by omega)) i h1 (by omega)

/-! ## 3. No clamping below weight `2584` -/

theorem depth_le_14_of_fib {c w W : Nat} (hw : 2 ≤ w) (hW : W < 2584)
    (h : w * fib (c + 1) + 1 * fib c ≤ W) : c ≤ 14 := by
  apply Classical.byContradiction; intro hc
  have h1 : fib 16 ≤ fib (c + 1) := fib_mono (by omega)
  have h2 : fib 15 ≤ fib c := fib_mono (by omega)
  have h16 : fib 16 = 987 := by decide
  have h15 : fib 15 = 610 := by decide
  have := Nat.mul_le_mul hw h1
  omega

/-- **No clamping.** Along a Huffman merge history whose leaves have total weight `< 2584`, depths
clamped at `15` (`cl child = min (cl dad + 1) 15`) are exact Huffman depths, and every merged node
has depth `≤ 14`. -/
theorem huff_noclamp {K : Nat} {fw cl z : Nat → Nat} (Hc Hm : Nat → Nat → Nat) (hK : 1 ≤ K)
    (hstep : ∀ a, a + 1 < K →
      PermOn (Hm a) (fun i => if i = 1 then Hc a (K - a) else Hc a i) (K - a - 1) ∧
      PermOn (Hc (a + 1)) (fun i => if i = 1 then z a else Hm a i) (K - a - 1) ∧
      (∀ i, 1 ≤ i → i ≤ K - a → fw (Hc a 1) ≤ fw (Hc a i)) ∧
      (∀ i, 1 ≤ i → i ≤ K - a - 1 → fw (Hm a 1) ≤ fw (Hm a i)) ∧
      fw (z a) = (fw (Hc a 1) + fw (Hm a 1)) % 65536 ∧
      cl (Hc a 1) = min (cl (z a) + 1) 15 ∧ cl (Hm a 1) = min (cl (z a) + 1) 15)
    (hroot : cl (Hc (K - 1) 1) = 0)
    (hpos : ∀ i, 1 ≤ i → i ≤ K → 1 ≤ fw (Hc 0 i))
    (hW : rs (fun i => fw (Hc 0 (i + 1))) K < 2584) :
    HuffLen K (fun i => fw (Hc 0 (i + 1))) (fun i => cl (Hc 0 (i + 1))) ∧
      ∀ a, a + 1 < K → cl (z a) ≤ 14 := by
  have hfwd := fwd_weight (z := z) Hc Hm
    (fun a ha => ⟨(hstep a ha).1, (hstep a ha).2.1, (hstep a ha).2.2.2.2.1⟩) hpos rfl (by omega)
  have hz : ∀ a, a + 1 < K →
      HuffLen (K - (a + 1)) (fun i => fw (Hc (a + 1) (i + 1))) (fun i => cl (Hc (a + 1) (i + 1))) →
      cl (z a) ≤ 14 := by
    intro a ha hH
    obtain ⟨p, hp1, hp2, hpe⟩ := PermOn.preimage (hstep a ha).2.1 1 (Nat.le_refl _) (by omega)
    have hpe' : Hc (a + 1) p = z a := by simpa using hpe
    obtain ⟨⟨hs, hpo⟩, _⟩ := hfwd (a + 1) ha
    obtain ⟨⟨_, hpo0⟩, hnm⟩ := hfwd a (by omega)
    obtain ⟨hzsum, hpm⟩ := hnm ha
    have hf := huffLen_fib hH 1 (fun i hi => hpo (i + 1) (by omega) (by omega)) (p - 1) (by omega)
    rw [show p - 1 + 1 = p by omega, hpe', hs] at hf
    have h2 : 2 ≤ fw (z a) := by
      rw [hzsum]; have := hpo0 1 (Nat.le_refl _) (by omega); have := hpm 1 (Nat.le_refl _) (by omega); omega
    exact depth_le_14_of_fib h2 hW hf
  have key : ∀ j, j + 1 ≤ K →
      HuffLen (j + 1) (fun i => fw (Hc (K - 1 - j) (i + 1))) (fun i => cl (Hc (K - 1 - j) (i + 1))) := by
    intro j
    induction j with
    | zero => intro _; exact HuffLen.base1 (by show cl (Hc (K - 1 - 0) (0 + 1)) = 0; rw [Nat.sub_zero]; exact hroot)
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      obtain ⟨h1, h2, h3, h4, _, h6, h7⟩ := hstep (K - 1 - (j + 1)) (by omega)
      have e1 : K - (K - 1 - (j + 1)) = j + 2 := by omega
      have e2 : K - (K - 1 - (j + 1)) - 1 = j + 1 := by omega
      have e3 : K - 1 - (j + 1) + 1 = K - 1 - j := by omega
      have hc := hz (K - 1 - (j + 1)) (by omega)
        (by rw [e3, show K - (K - 1 - j) = j + 1 by omega]; exact ih')
      have h5 := ((hfwd (K - 1 - (j + 1)) (by omega)).2 (by omega)).1
      have h6' : cl (Hc (K - 1 - (j + 1)) 1) = cl (z (K - 1 - (j + 1))) + 1 := by rw [h6]; omega
      have h7' : cl (Hm (K - 1 - (j + 1)) 1) = cl (z (K - 1 - (j + 1))) + 1 := by rw [h7]; omega
      rw [e2, e1] at h1; rw [e2, e3] at h2; rw [e1] at h3; rw [e2] at h4
      exact huffLen_heap_step (m := j) h1 h2 h3 h4 h5 h6' h7' ih'
  refine ⟨?_, fun a ha => hz a ha ?_⟩
  · have := key (K - 1) (by omega)
    rw [show K - 1 + 1 = K by omega, show K - 1 - (K - 1) = 0 by omega] at this
    exact this
  · have := key (K - 2 - a) (by omega)
    rw [show K - 2 - a + 1 = K - (a + 1) by omega, show K - 1 - (K - 2 - a) = a + 1 by omega] at this
    exact this

/-! ## 4. The `build_tree` Loop-3 merge history -/

/-- Facts of merge `b` of `build_tree` Loop 3: `Hcur` is the heap (size `K - b`) before `pqremove`,
`Hmid` the heap after it, `Hnext` the heap after inserting node `elems + b`; both popped nodes are
weight minima and the new node carries their (16-bit) summed weight. -/
def MergeStep (elems K b : Nat) (fw Hcur Hmid Hnext : Nat → Nat) : Prop :=
  PermOn Hmid (fun i => if i = 1 then Hcur (K - b) else Hcur i) (K - b - 1) ∧
  PermOn Hnext (fun i => if i = 1 then elems + b else Hmid i) (K - b - 1) ∧
  (∀ i, 1 ≤ i → i ≤ K - b → Hcur i < elems + b) ∧
  (∀ i, 1 ≤ i → i ≤ K - b → fw (Hcur 1) ≤ fw (Hcur i)) ∧
  (∀ i, 1 ≤ i → i ≤ K - b - 1 → fw (Hmid 1) ≤ fw (Hmid i)) ∧
  fw (elems + b) = (fw (Hcur 1) + fw (Hmid 1)) % 65536

/-- History of the first `a` merges of `build_tree` Loop 3 (heaps `Hc b`, post-`pqremove` heaps
`Hm b`), with the initial heap `Hc 0` enumerating the used leaves and the popped nodes stored in
`Hhi` at slots `572 - 2b`, `571 - 2b`. -/
def MergeHist (elems maxCode K a : Nat) (fw Hcur Hhi : Nat → Nat) : Prop :=
  ∃ Hc Hm : Nat → Nat → Nat, Hc a = Hcur ∧
    (∀ i, 1 ≤ i → i ≤ K → Hc 0 i ≤ maxCode ∧ fw (Hc 0 i) ≠ 0) ∧
    (∀ i i', 1 ≤ i → i ≤ K → 1 ≤ i' → i' ≤ K → Hc 0 i = Hc 0 i' → i = i') ∧
    (∀ u, u ≤ maxCode → fw u ≠ 0 → ∃ i, 1 ≤ i ∧ i ≤ K ∧ Hc 0 i = u) ∧
    (∀ b < a, MergeStep elems K b fw (Hc b) (Hm b) (Hc (b + 1)) ∧
      Hhi (572 - 2 * b) = Hc b 1 ∧ Hhi (571 - 2 * b) = Hm b 1)

theorem MergeStep.mid_lt {elems K b : Nat} {fw Hcur Hmid Hnext : Nat → Nat}
    (h : MergeStep elems K b fw Hcur Hmid Hnext) : ∀ i, 1 ≤ i → i ≤ K - b - 1 → Hmid i < elems + b := by
  obtain ⟨hp1, _, hlt, _⟩ := h
  exact permOn_pos (P := fun u => u < elems + b) hp1 (fun i h1 h2 => by
    split
    · exact hlt (K - b) (by omega) (Nat.le_refl _)
    · exact hlt i h1 (by omega))

theorem MergeStep.congr {elems K b : Nat} {fw fw' Hcur Hmid Hnext : Nat → Nat}
    (h : MergeStep elems K b fw Hcur Hmid Hnext) (hb : b + 2 ≤ K) (hf : ∀ u, u ≤ elems + b → fw' u = fw u) :
    MergeStep elems K b fw' Hcur Hmid Hnext := by
  have hml := h.mid_lt
  obtain ⟨hp1, hp2, hlt, hm1, hm2, hnw⟩ := h
  have hc1 := hlt 1 (Nat.le_refl _) (by omega)
  have hm1' := hml 1 (Nat.le_refl _) (by omega)
  refine ⟨hp1, hp2, hlt, fun i h1 h2 => ?_, fun i h1 h2 => ?_, ?_⟩
  · rw [hf _ (by omega), hf _ (by have := hlt i h1 h2; omega)]
    exact hm1 i h1 h2
  · rw [hf _ (by omega), hf _ (by have := hml i h1 h2; omega)]
    exact hm2 i h1 h2
  · rw [hf _ (Nat.le_refl _), hf _ (by omega), hf _ (by omega)]
    exact hnw

theorem mergeHist_init {elems maxCode K : Nat} {fw H1 H2 Hhi : Nat → Nat}
    (hH1_inj : ∀ i i', 1 ≤ i → i ≤ K → 1 ≤ i' → i' ≤ K → H1 i = H1 i' → i = i')
    (hH1_iff : ∀ u, (∃ i, 1 ≤ i ∧ i ≤ K ∧ H1 i = u) ↔ (u ≤ maxCode ∧ fw u ≠ 0))
    (hperm : PermOn H2 H1 K) : MergeHist elems maxCode K 0 fw H2 Hhi := by
  refine ⟨fun _ => H2, fun _ => H2, rfl, fun i h1 h2 => ?_, ?_, fun u hu hnz => ?_, fun b hb => absurd hb (by omega)⟩
  · show H2 i ≤ maxCode ∧ fw (H2 i) ≠ 0
    obtain ⟨σ, hr, _, he⟩ := hperm
    rw [he i h1 h2]; exact (hH1_iff _).mp ⟨σ i, (hr i h1 h2).1, (hr i h1 h2).2, rfl⟩
  · exact PermOn.inj_of_inj' hperm hH1_inj
  · obtain ⟨j, hj1, hj2, rfl⟩ := (hH1_iff u).mpr ⟨hu, hnz⟩
    exact PermOn.preimage hperm j hj1 hj2
where
  PermOn.inj_of_inj' {H' H : Nat → Nat} {len : Nat} (hp : PermOn H' H len)
      (hinj : ∀ i i', 1 ≤ i → i ≤ len → 1 ≤ i' → i' ≤ len → H i = H i' → i = i') :
      ∀ i i', 1 ≤ i → i ≤ len → 1 ≤ i' → i' ≤ len → H' i = H' i' → i = i' := by
    obtain ⟨σ, hr, hi, he⟩ := hp
    intro i i' a b c d heq
    rw [he i a b, he i' c d] at heq
    exact hi i i' a b c d (hinj _ _ (hr i a b).1 (hr i a b).2 (hr i' c d).1 (hr i' c d).2 heq)

theorem mergeHist_step {elems maxCode K a : Nat} {fw fw' Hcur Hhi Hmid Hnext : Nat → Nat}
    (hh : MergeHist elems maxCode K a fw Hcur Hhi) (ha : a + 1 < K) (hK : K ≤ 286)
    (hmc : maxCode < elems)
    (hcur_lt : ∀ i, 1 ≤ i → i ≤ K - a → Hcur i < elems + a)
    (hp1 : PermOn Hmid (fun i => if i = 1 then Hcur (K - a) else Hcur i) (K - a - 1))
    (hp2 : PermOn Hnext (fun i => if i = 1 then elems + a else Hmid i) (K - a - 1))
    (hmin1 : ∀ i, 1 ≤ i → i ≤ K - a → fw (Hcur 1) ≤ fw (Hcur i))
    (hmin2 : ∀ i, 1 ≤ i → i ≤ K - a - 1 → fw (Hmid 1) ≤ fw (Hmid i))
    (hfw' : ∀ u, u ≠ elems + a → fw' u = fw u)
    (hnew : fw' (elems + a) = (fw (Hcur 1) + fw (Hmid 1)) % 65536) :
    MergeHist elems maxCode K (a + 1) fw' Hnext
      (fun q => if q = 572 - 2 * a then Hcur 1 else if q = 571 - 2 * a then Hmid 1 else Hhi q) := by
  obtain ⟨Hc, Hm, hca, hl1, hl2, hl3, hst⟩ := hh
  have hmid_lt : ∀ i, 1 ≤ i → i ≤ K - a - 1 → Hmid i < elems + a :=
    permOn_pos (P := fun u => u < elems + a) hp1 (fun i h1 h2 => by
      split
      · exact hcur_lt (K - a) (by omega) (Nat.le_refl _)
      · exact hcur_lt i h1 (by omega))
  have hc1 := hcur_lt 1 (Nat.le_refl _) (by omega)
  have hm1 := hmid_lt 1 (Nat.le_refl _) (by omega)
  have hms0 : MergeStep elems K a fw' Hcur Hmid Hnext := by
    refine ⟨hp1, hp2, hcur_lt, fun i h1 h2 => ?_, fun i h1 h2 => ?_, ?_⟩
    · rw [hfw' _ (by omega), hfw' _ (by have := hcur_lt i h1 h2; omega)]; exact hmin1 i h1 h2
    · rw [hfw' _ (by omega), hfw' _ (by have := hmid_lt i h1 h2; omega)]; exact hmin2 i h1 h2
    · rw [hnew, hfw' _ (by omega), hfw' _ (by omega)]
  refine ⟨fun b => if b = a + 1 then Hnext else Hc b, fun b => if b = a then Hmid else Hm b,
    by simp, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    simp only [show (0 : Nat) ≠ a + 1 by omega, ↓reduceIte]
    have := hl1 i h1 h2; rw [hfw' _ (by omega)]; exact this
  · intro i i' h1 h2 h3 h4 e
    simp only [show (0 : Nat) ≠ a + 1 by omega, ↓reduceIte] at e
    exact hl2 i i' h1 h2 h3 h4 e
  · intro u hu hne
    rw [hfw' u (by omega)] at hne
    simp only [show (0 : Nat) ≠ a + 1 by omega, ↓reduceIte]
    exact hl3 u hu hne
  · intro b hb
    by_cases eb : b = a
    · subst eb
      simp only [show b ≠ b + 1 by omega, ↓reduceIte, hca]
      exact ⟨hms0, by simp, by simp [show 571 - 2 * b ≠ 572 - 2 * b by omega]⟩
    · have hb' : b < a := by omega
      obtain ⟨hms, hs1, hs2⟩ := hst b hb'
      simp only [show b ≠ a + 1 by omega, show b + 1 ≠ a + 1 by omega, eb, ↓reduceIte]
      refine ⟨hms.congr (by omega) (fun u hu => hfw' u (by omega)), ?_, ?_⟩
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hs1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hs2

/-! ## 5. Gap-`0` near-optimality of the final `build_tree` + `gen_bitlen` lengths -/

/-- **Huffman optimality of `build_tree` (no overflow).** For the history of all `K - 1` merges,
the final tree `H'` (`PShape`), its `gen_bitlen` depths `cl` clamped at `15`, and final lengths
`len = cl` on the leaves when no overflow occurs: if the leaf weights `f` (equal to the merge
weights `fw` on used symbols) total `< 2584`, `len` is optimal among all Kraft-valid codes with
lengths `1..16`. -/
theorem nearOpt_of_mergeHist {elems maxCode K hm : Nat} {fw Hcur Hhi H' cl f len : Nat → Nat}
    (hh : MergeHist elems maxCode K (K - 1) fw Hcur Hhi) (hK2 : 2 ≤ K)
    (hmc : maxCode < elems) (hhm : hm = 573 - 2 * (K - 1) - 1)
    (hS : PShape H' hm (K - 1) elems maxCode) (hC : Clamped H' hm (K - 1) elems 15 cl)
    (hH : ∀ q, hm < q → q < 573 → H' q = Hhi q) (hroot : H' hm = Hcur 1)
    (hleaf : ∀ u ≤ maxCode, fw u ≠ 0 → ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = u)
    (hov0 : ovfC H' hm (K - 1) elems 15 cl = 0 →
      ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = i) → len i = cl i)
    (hf : ∀ u ≤ maxCode, f u = fw u) (hfz : ∀ u, maxCode < u → u < elems → f u = 0)
    (hW : rs f elems < 2584) :
    ∀ alt : Nat → Nat, (∀ i < elems, 1 ≤ alt i ∧ alt i ≤ 16) →
      rs (fun i => 2 ^ (16 - alt i)) elems ≤ 2 ^ 16 →
      rs (fun i => f i * len i) elems ≤ rs (fun i => f i * alt i) elems := by
  intro alt halt hk
  obtain ⟨Hc, Hm, hca, hl1, hl2, hl3, hst⟩ := hh
  have hHS : HEAP_SIZE = 573 := rfl
  have hm_eq := hS.hm_eq
  have hKe : K ≤ 287 := by omega
  have hcl1 : ∀ b, b + 1 < K → cl (Hc b 1) = min (cl (elems + b) + 1) 15 := by
    intro b hb
    have hst1 := hC.step (2 * (K - 1) - 1 - 2 * b) (by omega)
    rw [show hm + 1 + (2 * (K - 1) - 1 - 2 * b) = 572 - 2 * b by omega,
      hH _ (by omega) (by omega), (hst b (by omega)).2.1] at hst1
    rw [hst1, show dadP elems (572 - 2 * b) = elems + b by unfold dadP; omega]
  have hcl2 : ∀ b, b + 1 < K → cl (Hm b 1) = min (cl (elems + b) + 1) 15 := by
    intro b hb
    have hst1 := hC.step (2 * (K - 1) - 2 - 2 * b) (by omega)
    rw [show hm + 1 + (2 * (K - 1) - 2 - 2 * b) = 571 - 2 * b by omega,
      hH _ (by omega) (by omega), (hst b (by omega)).2.2] at hst1
    rw [hst1, show dadP elems (571 - 2 * b) = elems + b by unfold dadP; omega]
  have hroot' : cl (Hc (K - 1) 1) = 0 := by rw [hca, ← hroot]; exact hC.root
  have hpos : ∀ i, 1 ≤ i → i ≤ K → 1 ≤ fw (Hc 0 i) := fun i h1 h2 => by
    have := (hl1 i h1 h2).2; omega
  let P : Nat → Nat := fun i => Hc 0 (i + 1)
  have hP : ∀ i < K, P i < elems := fun i hi => by
    have := (hl1 (i + 1) (by omega) (by omega)).1; show Hc 0 (i + 1) < elems; omega
  have hPinj : ∀ i j, i < K → j < K → P i = P j → i = j := fun i j hi hj e => by
    have := hl2 (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) e; omega
  have hcov : ∀ v < elems, f v ≠ 0 → ∃ j < K, P j = v := by
    intro v hv hfv
    have hvm : v ≤ maxCode := by
      apply Classical.byContradiction; intro h; exact hfv (hfz v (by omega) hv)
    obtain ⟨i, h1, h2, e⟩ := hl3 v hvm (by rw [← hf v hvm]; exact hfv)
    exact ⟨i - 1, by omega, by show Hc 0 (i - 1 + 1) = v; rw [Nat.sub_add_cancel h1]; exact e⟩
  have hWeq : rs (fun i => fw (Hc 0 (i + 1))) K = rs f elems := by
    have := rs_comp_eq (G := fun _ => 1) hP hPinj hcov
    rw [rs_congr (G := f) (fun v _ => Nat.mul_one _)] at this
    rw [← this]; apply rs_congr; intro i hi
    show fw (Hc 0 (i + 1)) = f (Hc 0 (i + 1)) * 1
    rw [Nat.mul_one, hf _ (hl1 (i + 1) (by omega) (by omega)).1]
  obtain ⟨hHL, hz14⟩ := huff_noclamp (z := fun b => elems + b) (cl := cl) Hc Hm (by omega)
    (fun a ha => by
      obtain ⟨⟨p1, p2, _, m1, m2, nw⟩, _, _⟩ := hst a (by omega)
      exact ⟨p1, p2, m1, m2, nw, hcl1 a ha, hcl2 a ha⟩)
    hroot' hpos (by rw [hWeq]; exact hW)
  have hovz : ovfC H' hm (K - 1) elems 15 cl = 0 := by
    unfold ovfC
    refine rs_eq_zero (fun i hi => ?_)
    rw [hS.dadP_eq i hi]
    have h14 : cl (elems + (2 * (K - 1) - 1 - i) / 2) ≤ 14 := hz14 _ (by omega)
    rw [ite_eq_right (by omega)]
  have hlen : ∀ j < K, len (P j) = cl (P j) := fun j hj => by
    have hl := hl1 (j + 1) (by omega) (by omega)
    exact hov0 hovz _ hl.1 (hleaf _ hl.1 hl.2)
  have hH' : HuffLen K (fun j => f (P j)) (fun j => len (P j)) :=
    hHL.congr _ _ (fun i hi => (hf _ (hl1 (i + 1) (by omega) (by omega)).1).symm)
      (fun i hi => (hlen i hi).symm)
  exact huff_full_opt (L := 16) hP hPinj hcov hH' alt (fun i hi => (halt i hi).2) hk

end Zlib.Proof.Math.HuffmanOpt2
