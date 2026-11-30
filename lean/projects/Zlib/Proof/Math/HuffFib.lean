import Zlib.Proof.Math.HuffmanOpt2

/-!
# Fibonacci facts of Huffman trees (`Zlib.Proof.Math.HuffFib`)

HAND-OFF (fib pass). Task: remove `hHdrSmall : TreesFlushBlock.HdrSmallObl` from
`frozenTreesSpecs` (`Zlib/Proof/TreesBundle.lean`).

* Type of `hHdrSmall`: `Zlib.Proof.TreesFlushBlock.HdrSmallObl` (`TreesFlushBlockFrame.lean:52`): for
  every `pblk litBuf n bv0 maxL maxD blcodes lLen dLen blLen` with `128 ≤ litBuf ≤ 32768`,
  `litBuf < 384`, and the code-length hypotheses of `dyn_compress_prefix_safe'` (activity, `≤ 15`,
  `blLen ≤ 7`, both Kraft sums, `DynTreeNearOpt`) plus `hopt_lt` (dynamic < static), the header bound
  `hdr + 19 ≤ 6 * litBuf`. It quantifies over arbitrary `lLen dLen blLen`, hence is not provable;
  it is consumed only in `tfb_dyn_bounds` (`TreesFlushBlockDynSem.lean`), called from `tfb_dynSem`.
  All other `trFlushBlockSpec*` levels only thread it through (`trFlushBlockSpec_of_stages` ignores it).
* `HdrSmall.tfb_dyn_caps_final` (`TreesHdrSmallBridge.lean:106`) takes, besides the hypotheses of
  `tfb_dyn_caps`: `hRLE : HdrTinyRLE`, `DummyOnly`/`FibDepth`/`FibWeight` for
  `(symLtreeFreq pblk litBuf n, lLen, 286)` and `(symDtreeFreq pblk litBuf n, dLen, 30)`, and
  `BlTreeNearOpt 1 2 lLen dLen blLen maxL maxD`. Only its `litBuf < 384` branch needs the facts
  (`tfb_dyn_caps_named`: `dyn_compress_prefix_safe_small` with `HdrTinyObl` below `252`, `hdr_mid` up to
  `384`), so the facts are needed only for tree weights `≤ litBuf < 384` (no `gen_bitlen` overflow:
  `fib 18 = 2584`).
* Where the information lives: the `build_tree` proof's tail
  (`TreesBuildTreeLoops.buildTree_tail_genCodes_vc`) has the merge history `hhist : MergeHist ...`,
  the final heap shape `hS' : PShape`, the clamped depths `hC' : Clamped` and the no-overflow
  identification `hov0`; `HuffmanOpt2.nearOpt_of_mergeHist` builds from them
  `HuffLen K (f ∘ P) (len ∘ P)` over the used leaves `P` (dummies included as weight-1 leaves) but
  only exported the optimality inequality. The dummies (`D`, `freq1 = if D then 1 else freq0`,
  `D u → u < 3 ∧ freq0 u = 0`, `D → K = 2`, `hdummy_len1`) are in the same context.
  Added here / in `TreesFibPost.lean`: `hf_huffLen_of_mergeHist` (the `HuffLen` itself),
  `hf_huffLen_fibW` (new sibling-property lemma), the pure facts, and a new last conjunct
  `HfFacts tk.maxLen tk.elems freq0 lenFinal` of `BuildTreePost` (`TreesBuildTreeSetup.lean`).
* Dummy convention: the zero-frequency dummies `build_tree` adds carry weight `1` in the model, hence
  `rs freq0 + 2` in `FibDepth` and `max (freq i) 1` in `FibWeight`. With a dummy present (`K = 2`)
  every used length is `1` (`hfDummyLen1`), so `FibWeight` is vacuous and `FibDepth` is `fib 3 ≤ 2`.
* STATUS (closed). Exported by `BuildTreePost` (last two conjuncts): `HfFacts`
  (`DummyOnly`, `DummyShape` = `hfDummyLen1`, `FibDepth`/`FibWeight` below weight `2584` for
  `max_length = 15`, non-emptiness) and `HfLimModel tk.maxLen` (`Math/HuffFib2.lean`, pure model of
  the final lengths incl. overflow repair, for weight `< 65536`). `BuildBlTreePost`
  (`TreesBlTree.lean`) carries `∃ f = blFreq, HfLimModel 7 19 f blLen`. `TreesFibFlush.lean`:
  `tf_blNear` (bit-length gap from `BlNearOpt.bl_nearOpt_half` / `bl_nearOpt_one`), `tf_dyn_bounds`
  (the small-buffer branch of `HdrSmall.tfb_dyn_caps_closed2`), `tf_dynSem`, `trFlushBlockSpecFib`.
  `TreesBundle.frozenTreesSpecs h userExt` and `trFlushBlockSpecF_closed0 h userExt` take no
  further hypothesis.

Contents: the fact predicates (`hfDummyOnly`, `hfDummyLen1`, `hfFibDepth`, `hfFibWeight`, `HfFacts`,
literally the bodies of `TreesHdrSmall.DummyOnly`, `FibDepth`, `TreesHdrSmallFinal.FibWeight`);
`hf_huffLen_fibW`; `hf_fibDepth_of_huffLen`, `hf_fibWeight_of_huffLen`; `hf_huffLen_of_mergeHist`.
-/

namespace Zlib.Proof.Math.HuffFib

open Zlib.Proof.Math.Trees Zlib.Proof.Math.HuffmanOpt Zlib.Proof.Math.HuffmanOpt2

/-! ## 1. The fact predicates -/

/-- Zero-frequency symbols with a code are `build_tree`'s forced dummies (index `≤ 2`). -/
def hfDummyOnly (freq len : Nat → Nat) (N : Nat) : Prop :=
  ∀ i < N, freq i = 0 → len i ≠ 0 → i ≤ 2

/-- If a dummy leaf exists, every length is `≤ 1`. -/
def hfDummyLen1 (freq len : Nat → Nat) (N : Nat) : Prop :=
  (∃ i < N, freq i = 0 ∧ len i ≠ 0) → ∀ i < N, len i ≤ 1

def hfFibDepth (freq len : Nat → Nat) (N : Nat) : Prop :=
  ∀ i < N, len i ≠ 0 → fib (len i + 2) ≤ rs freq N + 2

def hfFibWeight (freq len : Nat → Nat) (N : Nat) : Prop :=
  ∀ i < N, ∀ j < N, len i ≠ 0 → len j ≠ 0 → len i < len j →
    fib (len j - len i + 1) ≤ max (freq i) 1

/-- The facts exported by `build_tree` (`BuildTreePost`, last conjunct). The Fibonacci facts are
stated below the overflow threshold of `max_length = 15` trees. -/
def HfFacts (maxLen N : Nat) (freq len : Nat → Nat) : Prop :=
  hfDummyOnly freq len N ∧ hfDummyLen1 freq len N ∧
    (maxLen = 15 → rs freq N < 2584 → hfFibDepth freq len N ∧ hfFibWeight freq len N) ∧
    (∃ i < N, len i ≠ 0)

/-! ## 2. Sibling property with Fibonacci growth -/

theorem fib_pos_of {n : Nat} (h : 1 ≤ n) : 1 ≤ fib n := by
  have := fib_mono h; rw [fib_one] at this; exact this

/-- **Sibling-property bound.** In a Huffman tree whose weights are all `≥ μ`, a leaf `i` that is
shallower than a leaf `j` (by `Δ = d j - d i ≥ 1`) has
`w j * fib Δ + μ * fib (Δ - 1) ≤ w i`: the ancestor of `j` one level below `i`'s depth is
not heavier than `i`, and weighs at least that much. -/
theorem hf_huffLen_fibW {m : Nat} {w d : Nat → Nat} (h : HuffLen m w d) :
    ∀ μ, (∀ i < m, μ ≤ w i) → ∀ i < m, ∀ j < m, d i < d j →
      w j * fib (d j - d i) + μ * fib (d j - d i - 1) ≤ w i := by
  induction h with
  | base0 => intro _ _ i hi; omega
  | @base1 w d hd =>
    intro μ _ i hi j hj hij
    rw [show i = 0 by omega, show j = 0 by omega] at hij; omega
  | @merge m w d d' h01 hmin hd0 hd1 hds _ ih =>
    intro μ hμ i hi j hj hij
    have ih' := ih (w 1) (fun k hk => by
      by_cases e : k = 0
      · subst e; simp [mergeW]
      · simp only [mergeW, e, ↓reduceIte]; exact hmin (k + 1) (by omega) (by omega))
    have hμ0 := hμ 0 (by omega)
    by_cases hi01 : i < 2
    · by_cases hj01 : j < 2
      · have : d i = d j := by
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> omega
        omega
      · -- `i ∈ {0,1}`, `j ≥ 2`
        obtain ⟨b, rfl⟩ : ∃ b, j = b + 2 := ⟨j - 2, by omega⟩
        have hdi : d i = d' 0 + 1 := by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega
        have hwi : w 0 ≤ w i := by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega
        have hdj := hds b (by omega)
        have hlt : d' 0 < d' (b + 1) := by omega
        have h0 := ih' 0 (by omega) (b + 1) (by omega) hlt
        simp only [mergeW, show b + 1 ≠ 0 by omega, ↓reduceIte, ↓reduceIte] at h0
        rw [show b + 1 + 1 = b + 2 by omega] at h0
        have hwj : w 1 ≤ w (b + 2) := hmin (b + 2) (by omega) (by omega)
        generalize hD : d (b + 2) - d i = D at *
        have eD1 : d' (b + 1) - d' 0 = D + 1 := by omega
        have eD2 : d' (b + 1) - d' 0 - 1 = D := by omega
        rw [eD1, Nat.add_sub_cancel] at h0
        have hD1 : 1 ≤ D := by omega
        have hf1 := fib_pos_of hD1
        have hf2 := fib_pos_of (show 1 ≤ D + 1 by omega)
        have a1 : w (b + 2) * 1 ≤ w (b + 2) * fib (D + 1) := Nat.mul_le_mul_left _ hf2
        have a2 : w 1 * 1 ≤ w 1 * fib D := Nat.mul_le_mul_left _ hf1
        have hwe : w (b + 2) ≤ w 0 := by omega
        by_cases hD1' : D = 1
        · subst hD1'; simp only [fib_one, fib_zero, Nat.sub_self, Nat.mul_one, Nat.mul_zero]; omega
        · have hf3 : 2 ≤ fib (D + 1) := by
            have := fib_mono (show 3 ≤ D + 1 by omega); rw [show fib 3 = 2 by decide] at this; exact this
          have a3 : w (b + 2) * 2 ≤ w (b + 2) * fib (D + 1) := Nat.mul_le_mul_left _ hf3
          have hz : w (b + 2) = 0 := by omega
          have hz0 : w 0 = 0 := by omega
          have hμz : μ = 0 := by omega
          rw [hz, hμz]; simp
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 2 := ⟨i - 2, by omega⟩
      have hdi := hds a (by omega)
      have hwi : w 1 ≤ w (a + 2) := hmin (a + 2) (by omega) (by omega)
      by_cases hj01 : j < 2
      · -- `i ≥ 2`, `j ∈ {0,1}`
        have hdj : d j = d' 0 + 1 := by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> omega
        have hwj : w j ≤ w 1 := by rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> omega
        by_cases heq : d (a + 2) = d' 0
        · rw [show d j - d (a + 2) = 1 by omega]
          simp only [fib_one, fib_zero, Nat.sub_self, Nat.mul_one, Nat.mul_zero]; omega
        · have hlt : d' (a + 1) < d' 0 := by omega
          have h0 := ih' (a + 1) (by omega) 0 (by omega) hlt
          simp only [mergeW, show a + 1 ≠ 0 by omega, ↓reduceIte] at h0
          rw [show a + 1 + 1 = a + 2 by omega] at h0
          generalize hD : d j - d (a + 2) = D at *
          obtain ⟨E, rfl⟩ : ∃ E, D = E + 2 := ⟨D - 2, by omega⟩
          have e1 : d' 0 - d' (a + 1) = E + 1 := by omega
          have e2 : d' 0 - d' (a + 1) - 1 = E := by omega
          rw [e1, Nat.add_sub_cancel] at h0
          rw [show E + 2 - 1 = E + 1 by omega, fib_add_two]
          have b1 : w j * (fib E + fib (E + 1)) ≤ w 1 * (fib E + fib (E + 1)) := Nat.mul_le_mul_right _ hwj
          have b2 : μ * fib (E + 1) ≤ w 0 * fib (E + 1) := Nat.mul_le_mul_right _ hμ0
          rw [Nat.mul_add, Nat.mul_add] at b1
          rw [Nat.add_mul] at h0
          rw [Nat.mul_add]
          omega
      · -- both `≥ 2`
        obtain ⟨b, rfl⟩ : ∃ b, j = b + 2 := ⟨j - 2, by omega⟩
        have hdj := hds b (by omega)
        have h0 := ih' (a + 1) (by omega) (b + 1) (by omega) (by omega)
        simp only [mergeW, show a + 1 ≠ 0 by omega, show b + 1 ≠ 0 by omega, ↓reduceIte] at h0
        rw [show a + 1 + 1 = a + 2 by omega, show b + 1 + 1 = b + 2 by omega, ← hdi, ← hdj] at h0
        have := Nat.mul_le_mul_right (fib (d (b + 2) - d (a + 2) - 1)) (hμ 1 (by omega))
        omega
  | @perm m w d σ hσ hinj _ ih =>
    intro μ hμ i hi j hj hij
    have ih' := ih μ (fun k hk => hμ (σ k) (hσ k hk))
    obtain ⟨i', hi', ei⟩ := inj_surj σ m hσ hinj i hi
    obtain ⟨j', hj', ej⟩ := inj_surj σ m hσ hinj j hj
    have := ih' i' hi' j' hj' (by dsimp only; rw [ei, ej]; exact hij)
    dsimp only at this; rw [ei, ej] at this; exact this

/-! ## 3. The facts on a full alphabet -/

/-- `FibDepth` for the used symbols `P 0, …, P (K-1)` (weights `≥ 1`) of a Huffman tree. -/
theorem hf_fibDepth_of_huffLen {K N : Nat} {P f len : Nat → Nat}
    (hP : ∀ j < K, P j < N) (hinj : ∀ i j, i < K → j < K → P i = P j → i = j)
    (hcov : ∀ v < N, f v ≠ 0 → ∃ j < K, P j = v)
    (hpos : ∀ j < K, 1 ≤ f (P j)) (hsupp : ∀ v < N, len v ≠ 0 → f v ≠ 0)
    (hH : HuffLen K (fun j => f (P j)) (fun j => len (P j))) :
    hfFibDepth f len N := by
  intro i hi hl
  obtain ⟨a, ha, rfl⟩ := hcov i hi (hsupp i hi hl)
  have hW : rs (fun j => f (P j)) K = rs f N := by
    have := rs_comp_eq (G := fun _ => 1) hP hinj hcov
    simp only [Nat.mul_one] at this; exact this
  have h1 := huffLen_fib hH 1 (fun j hj => hpos j hj) a ha
  rw [hW] at h1
  rw [fib_add_two]
  have := Nat.mul_le_mul_right (fib (len (P a) + 1)) (hpos a ha)
  omega

/-- `FibWeight` for the used symbols of a Huffman tree. -/
theorem hf_fibWeight_of_huffLen {K N : Nat} {P f len : Nat → Nat}
    (hcov : ∀ v < N, f v ≠ 0 → ∃ j < K, P j = v)
    (hpos : ∀ j < K, 1 ≤ f (P j)) (hsupp : ∀ v < N, len v ≠ 0 → f v ≠ 0)
    (hH : HuffLen K (fun j => f (P j)) (fun j => len (P j))) :
    hfFibWeight f len N := by
  intro i hi j hj hli hlj hlt
  obtain ⟨a, ha, rfl⟩ := hcov i hi (hsupp i hi hli)
  obtain ⟨b, hb, rfl⟩ := hcov j hj (hsupp j hj hlj)
  have h1 := hf_huffLen_fibW hH 1 (fun k hk => hpos k hk) a ha b hb hlt
  generalize hD : len (P b) - len (P a) = D at *
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
  rw [show E + 1 - 1 = E by omega] at h1
  rw [show E + 1 + 1 = E + 2 by omega, fib_add_two]
  have := Nat.mul_le_mul_right (fib (E + 1)) (hpos b hb)
  have := Nat.le_max_left (f (P a)) 1
  omega

/-! ## 4. The Huffman tree of the `build_tree` merge history -/

/-- The `HuffLen` built inside `HuffmanOpt2.nearOpt_of_mergeHist` (no overflow below weight `2584`),
exported with the leaf enumeration `P`. -/
theorem hf_huffLen_of_mergeHist {elems maxCode K hm : Nat} {fw Hcur Hhi H' cl f len : Nat → Nat}
    (hh : MergeHist elems maxCode K (K - 1) fw Hcur Hhi) (hK2 : 2 ≤ K)
    (hmc : maxCode < elems) (hhm : hm = 573 - 2 * (K - 1) - 1)
    (hS : PShape H' hm (K - 1) elems maxCode) (hC : Clamped H' hm (K - 1) elems 15 cl)
    (hH : ∀ q, hm < q → q < 573 → H' q = Hhi q) (hroot : H' hm = Hcur 1)
    (hleaf : ∀ u ≤ maxCode, fw u ≠ 0 → ∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = u)
    (hov0 : ovfC H' hm (K - 1) elems 15 cl = 0 →
      ∀ i ≤ maxCode, (∃ q, hm < q ∧ q < HEAP_SIZE ∧ H' q = i) → len i = cl i)
    (hf : ∀ u ≤ maxCode, f u = fw u) (hfz : ∀ u, maxCode < u → u < elems → f u = 0)
    (hW : rs f elems < 2584) :
    ∃ P : Nat → Nat, (∀ j < K, P j < elems) ∧ (∀ i j, i < K → j < K → P i = P j → i = j) ∧
      (∀ v < elems, f v ≠ 0 → ∃ j < K, P j = v) ∧ (∀ j < K, 1 ≤ f (P j)) ∧
      HuffLen K (fun j => f (P j)) (fun j => len (P j)) := by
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
  refine ⟨P, hP, hPinj, hcov, fun j hj => ?_, hH'⟩
  have hl := hl1 (j + 1) (by omega) (by omega)
  show 1 ≤ f (Hc 0 (j + 1))
  rw [hf _ hl.1]; have := hl.2; omega

end Zlib.Proof.Math.HuffFib
