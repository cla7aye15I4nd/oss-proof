import Zlib.Proof.Gzwrite.Api.Close.W8

/-! # `gzclose_w` semantics: the accumulated effect (`Zlib.Proof.GzwriteApiCloseW9`)

`GzwaCwAcc gw gw5 m mX`: the effect from the entry `m` (witness `gw`) through the `gz_comp` step (witness `gw5`)
and the callees of the tail: mutated / freed blocks are `gw`'s or fresh, allocated blocks are `gw5`'s and still
live.  `GzwaCwAcc.final`: once every block of `gw5` is gone, this is `GzHandleEffW gw`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def GzwaCwAcc (gw gw5 : GzWitness) (m mX : Mem) (os osX : OSState) : Prop :=
  ∃ mr mb al fr, OSLocalEffect m mX os osX mr mb al fr ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw.ownedList ∨ (m.blocks b).isNone = true) ∧
    (∀ b, fr b → b ∈ gw.ownedList ∨ (m.blocks b).isNone = true) ∧
    (∀ b, al b → b ∈ gw5.ownedList ∧ (mX.blocks b).isSome = true) ∧
    osX.readBudget = os.readBudget

theorem GzwaCwAcc.step {gw gw5 : GzWitness} {m mX mY : Mem} {os osX osY : OSState}
    {mr2 : List (BlockId × Nat × Nat)} {mb2 a2 f2 : BlockId → Prop}
    (E : GzwaCwAcc gw gw5 m mX os osX) (h12 : OSLocalEffect mX mY osX osY mr2 mb2 a2 f2)
    (hsub5 : ∀ b ∈ gw5.ownedList, b ∈ gw.ownedList ∨ (m.blocks b).isNone = true)
    (hmod : ∀ b, (TouchesBlock mr2 b ∨ mb2 b) → b ∈ gw5.ownedList) (hfr : ∀ b, f2 b → b ∈ gw5.ownedList)
    (hal : ∀ b, a2 b → False) (hbud : osY.readBudget = osX.readBudget)
    (hstr : osY.strerrorBlk = osX.strerrorBlk) :
    GzwaCwAcc gw gw5 m mY os osY := by
  obtain ⟨mr, mb, al, fr, h01, hm1, hf1, ha1, hb1⟩ := E
  refine ⟨_, _, _, _, h01.trans h12, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, hbud.trans hb1⟩
  · rcases hb with ⟨r, hr, hrb⟩ | hb
    · rcases List.mem_append.mp hr with hr | hr
      · exact hm1 b (Or.inl ⟨r, hr, hrb⟩)
      · exact hsub5 b (hmod b (Or.inl ⟨r, hr, hrb⟩))
    · rcases hb with hb | hb | ⟨hn, _⟩
      · exact hm1 b (Or.inr hb)
      · exact hsub5 b (hmod b (Or.inr hb))
      · exact Or.inr hn
  · rcases hb with hb | ⟨hb, _⟩
    · exact hf1 b hb
    · exact hsub5 b (hfr b hb)
  · rcases hb with ⟨ha, hnf⟩ | ha
    · obtain ⟨h5, hlive⟩ := ha1 b ha
      refine ⟨h5, ?_⟩
      obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hlive
      cases hY : mY.blocks b with
      | some _ => rfl
      | none =>
        exfalso
        rcases h12.2.2.2.2.2.2.2.2.1 b blk hblk hY with h | ⟨_, h⟩
        · exact hnf h
        · exact h hstr
    · exact (hal b ha).elim

theorem GzwaCwAcc.final {gw gw5 : GzWitness} {m m7 : Mem} {os os7 : OSState}
    (E : GzwaCwAcc gw gw5 m m7 os os7) (hgone5 : ∀ b ∈ gw5.ownedList, m7.blocks b = none) :
    GzHandleEffW gw m m7 os os7 := by
  obtain ⟨mr, mb, al, fr, heff, hmod, hfr, hal, hbud⟩ := E
  refine ⟨mr, mb, al, fr, heff, hmod, hfr, fun b ha => ?_, hbud⟩
  obtain ⟨h1, h2⟩ := hal b ha
  rw [hgone5 b h1] at h2; cases h2

/-- The accumulator after the `gz_comp` step. -/
theorem gzwa_cw_acc0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m m5 : Mem} {os os5 : OSState}
    {gw gw5 : GzWitness} (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5) :
    GzwaCwAcc gw gw5 m m5 os os5 ∧ (∀ b ∈ gw5.ownedList, b ∈ gw.ownedList ∨ (m.blocks b).isNone = true) := by
  obtain ⟨⟨_, _, hbud, _, _, hinv5, _, _, hnew, _⟩, mr, mb, heff, hbnd⟩ := F
  have hsub5 : ∀ b ∈ gw5.ownedList, b ∈ gw.ownedList ∨ (m.blocks b).isNone = true := fun b hb => by
    by_cases hg : b ∈ gw.ownedList
    · exact Or.inl hg
    · exact Or.inr (hnew b hb hg)
  refine ⟨⟨mr, mb, _, _, heff, fun b hb => (hbnd b hb).elim Or.inl (hsub5 b), fun b hb => Or.inl hb.1,
    fun b hb => ⟨hb.1, ?_⟩, hbud⟩, hsub5⟩
  obtain ⟨blk, h1, _⟩ := hinv5.owned_heap b hb.1
  rw [h1]; rfl

end Zlib.Proof.GzwriteApi
