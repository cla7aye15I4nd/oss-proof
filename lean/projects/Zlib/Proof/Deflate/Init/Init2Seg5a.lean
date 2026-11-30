import Zlib.Proof.Deflate.Init.Init2Seg4

/-!
# `deflateInit2_` segment 5 helpers (`Zlib.Proof.DeflateInit2Seg5a`): local-effect bookkeeping

Accumulates the `LocalEffect` of the field writes and buffer allocations of `deflateInit2_`
(`D5Can`), so that the failure path can show that `deflateEnd` frees everything allocated.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem d5_norm {m m' : Mem} {os os' : OSState} {mr mr' : List (BlockId × Nat × Nat)}
    {mb al al' fr fr' : BlockId → Prop}
    (h : LocalEffect m m' os os' mr mb al fr)
    (hmb : ∀ b, mb b → (m.blocks b).isSome = true → False)
    (hal : ∀ b, al b → al' b) (hfr : ∀ b, fr b ↔ fr' b)
    (hmr : ∀ b i, (m.blocks b).isSome = true → InMutRanges mr b i → InMutRanges mr' b i)
    (hmrt : ∀ b, (m.blocks b).isSome = true → TouchesBlock mr b → TouchesBlock mr' b) :
    LocalEffect m m' os os' mr' (fun _ => False) al' fr' := by
  rcases h with ⟨hn, hos, hp, hm, hf, ha⟩
  refine ⟨hn, hos, ?_, ?_, ?_, ?_⟩
  · intro b hs hnt _ hnf
    exact hp b hs (fun ht => hnt (hmrt b hs ht)) (fun hb => hmb b hb hs) (fun h => hnf ((hfr b).1 h))
  · intro b blk hb _ hnf
    have hs : (m.blocks b).isSome = true := by simp [hb]
    have hnf' : ¬ fr b := fun h => hnf ((hfr b).1 h)
    by_cases htm1 : TouchesBlock mr b ∨ mb b
    · obtain ⟨blk', hb', hmeta, hbytes⟩ := hm b blk hb htm1 hnf'
      exact ⟨blk', hb', hmeta, fun _ i hi =>
        hbytes (fun hmb' => hmb b hmb' hs) i (fun hi1 => hi (hmr b i hs hi1))⟩
    · have hnot := not_or.mp htm1
      exact ⟨blk, (hp b hs hnot.1 hnot.2 hnf').trans hb, BlockMetaEq.refl blk, fun _ _ _ => rfl⟩
  · intro b hfb; exact hf b ((hfr b).2 hfb)
  · intro b blk hn hs
    obtain ⟨h1, h2, hd⟩ := ha b blk hn hs
    exact ⟨h1, h2, hd.imp id (fun ⟨x, y, z⟩ => ⟨hal b x, y, z⟩)⟩

/-- Blocks survive (with their metadata) a local effect that frees nothing. -/
theorem d5_keep {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb al : BlockId → Prop} {b : BlockId} {blk : Block}
    (h : LocalEffect m m' os os' mr mb al (fun _ => False)) (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' := by
  rcases h with ⟨_, _, hp, hm, _, _⟩
  by_cases htm : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb htm (fun h => h)
    exact ⟨blk', hb', hmeta⟩
  · have hnot := not_or.mp htm
    exact ⟨blk, (hp b (by simp [hb]) hnot.1 hnot.2 (fun h => h)).trans hb, BlockMetaEq.refl blk⟩

theorem d5_none_of {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb al : BlockId → Prop} {b : BlockId}
    (h : LocalEffect m m' os os' mr mb al (fun _ => False)) (hb : m'.blocks b = none) :
    m.blocks b = none := by
  cases hmb : m.blocks b with
  | none => rfl
  | some blk =>
    obtain ⟨blk', hb', _⟩ := d5_keep h hmb
    rw [hb] at hb'; cases hb'

/-- Accumulated effect from base memory `mB`: no foreign block is freed, every block of `A`
is a live heap block of `mi` that was absent from `mB`. -/
def D5Can (mB mi : Mem) (os : OSState) (R : List (BlockId × Nat × Nat)) (A : BlockId → Prop) : Prop :=
  LocalEffect mB mi os os R (fun _ => False) A (fun _ => False) ∧
  (∀ b, A b → ∃ blk, mi.blocks b = some blk ∧ blk.kind = .heap) ∧
  (∀ b, A b → mB.blocks b = none)

theorem d5_can_init (m : Mem) (os : OSState) (R : List (BlockId × Nat × Nat)) :
    D5Can m m os R (fun _ => False) :=
  ⟨LocalEffect.mono (fun _ _ h => by rcases h with ⟨_, h, _⟩; cases h)
      (fun _ h => by rcases h with ⟨_, h, _⟩; cases h) (fun _ h => h) (fun _ h => h) (LocalEffect.refl m os),
    fun _ h => h.elim, fun _ h => h.elim⟩

theorem d5_mr_app {R : List (BlockId × Nat × Nat)} {b : BlockId} {i : Nat}
    (h : InMutRanges (R ++ R) b i) : InMutRanges R b i := by
  rcases h with ⟨r, hr, h1⟩
  rcases List.mem_append.mp hr with h | h <;> exact ⟨r, h, h1⟩

theorem d5_mrt_app {R : List (BlockId × Nat × Nat)} {b : BlockId}
    (h : TouchesBlock (R ++ R) b) : TouchesBlock R b := by
  rcases h with ⟨r, hr, h1⟩
  rcases List.mem_append.mp hr with h | h <;> exact ⟨r, h, h1⟩

theorem d5_mr_nil {R : List (BlockId × Nat × Nat)} {b : BlockId} {i : Nat}
    (h : InMutRanges (R ++ []) b i) : InMutRanges R b i := by
  rwa [List.append_nil] at h

theorem d5_mrt_nil {R : List (BlockId × Nat × Nat)} {b : BlockId}
    (h : TouchesBlock (R ++ []) b) : TouchesBlock R b := by
  rwa [List.append_nil] at h

/-- A field-write step (effect confined to `R`, nothing allocated or freed). -/
theorem d5_step_sh {mB mi mj : Mem} {os : OSState} {R : List (BlockId × Nat × Nat)} {A : BlockId → Prop}
    (hc : D5Can mB mi os R A)
    (hs : LocalEffect mi mj os os R (fun _ => False) (fun _ => False) (fun _ => False)) :
    D5Can mB mj os R A := by
  refine ⟨d5_norm (hc.1.trans hs) ?_ ?_ ?_ (fun _ _ _ h => d5_mr_app h) (fun _ _ h => d5_mrt_app h), ?_, hc.2.2⟩
  · rintro b (h | h | ⟨hn, _⟩) hsm
    · exact h
    · exact h
    · revert hn hsm; cases mB.blocks b <;> simp
  · rintro b (⟨h, _⟩ | h)
    · exact h
    · exact h.elim
  · intro b; simp
  · intro b hb
    obtain ⟨blk, hblk, hk⟩ := hc.2.1 b hb
    obtain ⟨blk', hb', hmeta⟩ := d5_keep hs hblk
    exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩

/-- An allocation step (`DI2AllocFact`). -/
theorem d5_step_al {mB mi mj : Mem} {os : OSState} {R : List (BlockId × Nat × Nat)} {A : BlockId → Prop}
    {v : Val} {sz : Nat}
    (hc : D5Can mB mi os R A) (hf : DI2AllocFact mi mj os v sz) :
    D5Can mB mj os R (fun x => A x ∨ v = .ptr x 0) ∧ (∀ b, v = .ptr b 0 → ¬ A b) := by
  rcases hf with ⟨rfl, hle⟩ | ⟨nb, nblk, rfl, hn, _, hs, hk, _, _, _, _, hle, _⟩
  · refine ⟨⟨d5_norm (hc.1.trans hle) ?_ ?_ ?_ (fun _ _ _ h => d5_mr_nil h) (fun _ _ h => d5_mrt_nil h),
      ?_, ?_⟩, fun _ h => Val.noConfusion h⟩
    · rintro b (h | h | ⟨hn, _⟩) hsm
      · exact h
      · exact h
      · revert hn hsm; cases mB.blocks b <;> simp
    · rintro b (⟨h, _⟩ | h)
      · exact Or.inl h
      · exact h.elim
    · intro b; simp
    · rintro b (hb | hb)
      · obtain ⟨blk, hblk, hk⟩ := hc.2.1 b hb
        obtain ⟨blk', hb', hmeta⟩ := d5_keep hle hblk
        exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
      · exact Val.noConfusion hb
    · rintro b (hb | hb)
      · exact hc.2.2 b hb
      · exact Val.noConfusion hb
  · have hnA : ∀ b, Val.ptr nb 0 = .ptr b 0 → ¬ A b := by
      intro b he hb; injection he with he1; subst he1
      obtain ⟨blk, hblk, _⟩ := hc.2.1 nb hb
      rw [hn] at hblk; cases hblk
    refine ⟨⟨d5_norm (hc.1.trans hle) ?_ ?_ ?_ (fun _ _ _ h => d5_mr_nil h) (fun _ _ h => d5_mrt_nil h),
      ?_, ?_⟩, hnA⟩
    · rintro b (h | h | ⟨hn, _⟩) hsm
      · exact h
      · exact h
      · revert hn hsm; cases mB.blocks b <;> simp
    · rintro b (⟨h, _⟩ | h)
      · exact Or.inl h
      · subst h; exact Or.inr rfl
    · intro b; simp
    · rintro b (hb | hb)
      · obtain ⟨blk, hblk, hk⟩ := hc.2.1 b hb
        obtain ⟨blk', hb', hmeta⟩ := d5_keep hle hblk
        exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
      · injection hb with hb1; subst hb1; exact ⟨nblk, hs, hk⟩
    · rintro b (hb | hb)
      · exact hc.2.2 b hb
      · injection hb with hb1; subst hb1; exact d5_none_of hc.1 hn

theorem d5_optPtr_eq {o : Option BlockId} {b : BlockId} : optPtr o = .ptr b 0 ↔ o = some b := by
  cases o <;> simp [optPtr]

theorem d5_optPtr_inj {o o' : Option BlockId} (h : optPtr o = optPtr o') : o = o' := by
  cases o <;> cases o' <;> simp_all [optPtr]

theorem d5_opt_of_alloc {mc m' : Mem} {os : OSState} {v : Val} {sz : Nat}
    (hf : DI2AllocFact mc m' os v sz) : ∃ o, v = optPtr o := by
  rcases hf with ⟨rfl, _⟩ | ⟨b, _, rfl, _⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some b, rfl⟩

end Zlib.Proof
