import Zlib.Proof.Gzread.Rd.Loop.Loop19

/-! # `gz_read` loop: composition of two step posts with extra sets (`Zlib.Proof.GzreadRdLoop20`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_frozenStep_trans {c1 c2 : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os1 os2 : OSState} {gw gw1 gw2 : GzWitness} {X1 X2 : BlockSet}
    (hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true)
    (P1 : FrozenGzReadStepPostCore c1 prog gEnv m0 os0 m os gw X1 m1 os1 gw1)
    (P2 : FrozenGzReadStepPostCore c2 prog gEnv m0 os0 m1 os1 gw1 X2 m2 os2 gw2) :
    FrozenGzReadStepPostCore c2 prog gEnv m0 os0 m os gw (fun b => X1 b ∨ X2 b) m2 os2 gw2 := by
  obtain ⟨⟨_, e1, gz1, pa1, _, _, _, new1, _, str1, _, sp1, _, _⟩, mr1, mb1, eff1, mod1⟩ := P1
  obtain ⟨⟨L2, e2, gz2, pa2, inv2, mo2, hf2, new2, sv2, str2, _, sp2, _, ms2⟩, mr2, mb2, eff2, mod2⟩ := P2
  have own2 : ∀ b ∈ gw2.ownedList, ∃ blk, m2.blocks b = some blk := fun b hb =>
    let ⟨blk, h1, _⟩ := inv2.owned_heap b hb; ⟨blk, h1⟩
  have hrev : ∀ b blk blk2, m.blocks b = some blk → m1.blocks b = none → m2.blocks b = some blk2 → False := by
    intro b blk blk2 h0 h1 h2
    have e2' := eff2
    rcases e2' with ⟨_, _, _, _, _, _, _, _, _, hal⟩
    have ha : m1.nextBlock ≤ b := (hal b blk2 h1 h2).1
    have hb : b < m.nextBlock := lt_nextBlock_of_some h0
    exact absurd (Nat.lt_of_lt_of_le hb eff1.1) (Nat.not_lt.mpr ha)
  have hmid : ∀ b, b ∈ gw1.ownedList → b ∉ gw.ownedList → m.blocks b = none := fun b h1 h0 =>
    Option.isNone_iff_eq_none.mp (new1 b h1 h0)
  have hg1 : ∀ b, (m.blocks b).isSome = true → b ∈ gw1.ownedList → b ∈ gw.ownedList := fun b hs h1 =>
    Classical.byContradiction fun h0 => by rw [hmid b h1 h0] at hs; cases hs
  have hnew : ∀ b ∈ gw2.ownedList, b ∉ gw.ownedList → (m.blocks b).isNone = true := by
    intro b hb2 hb0
    by_cases hb1 : b ∈ gw1.ownedList
    · exact new1 b hb1 hb0
    · have h1n := Option.isNone_iff_eq_none.mp (new2 b hb2 hb1)
      cases hm : m.blocks b with
      | none => rfl
      | some blk => obtain ⟨blk2, h2⟩ := own2 b hb2; exact (hrev b blk blk2 hm h1n h2).elim
  have hstr : ∀ b, os2.strerrorBlk = some b → os.strerrorBlk = some b ∨ (m.blocks b).isNone = true := by
    intro b hs
    rcases str2 b hs with h | h
    · exact str1 b h
    · right
      have h' := Option.isNone_iff_eq_none.mp h
      cases hm : m.blocks b with
      | none => rfl
      | some blk => obtain ⟨_, _, _, blk2, h2, _⟩ := sv2 b hs; exact (hrev b blk blk2 hm h' h2).elim
  have C1 := gzL_osEff_restrictLive (eff1.trans eff2)
  have C := gzAv_osEff_congr (a2 := fun b => b ∈ gw2.ownedList ∧ b ∉ gw.ownedList)
    (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ gw2.ownedList)
    (fun b => ⟨fun ha => ?a1, fun ha => ?a2⟩) (fun b => ⟨fun hf => ?f1, fun hf => ?f2⟩) C1
  case a1 =>
    rcases ha with ⟨⟨h1, h0⟩, hnf⟩ | ⟨h2, hn1⟩
    · exact ⟨Classical.byContradiction fun h => hnf ⟨h1, h⟩, h0⟩
    · refine ⟨h2, fun h0 => ?_⟩
      obtain ⟨blk, hb, _, hb1⟩ := eff1.2.2.2.2.2.2.2.1 b ⟨h0, hn1⟩
      obtain ⟨blk2, hb2⟩ := own2 b h2
      exact hrev b blk blk2 hb hb1 hb2
  case a2 =>
    obtain ⟨h2, h0⟩ := ha
    by_cases h1 : b ∈ gw1.ownedList
    · exact Or.inl ⟨⟨h1, h0⟩, fun ⟨_, h⟩ => h h2⟩
    · exact Or.inr ⟨h2, h1⟩
  case f1 =>
    rcases hf with ⟨h0, hn1⟩ | ⟨⟨h1, hn2⟩, hs⟩
    · refine ⟨h0, fun h2 => ?_⟩
      obtain ⟨blk, hb, _, hb1⟩ := eff1.2.2.2.2.2.2.2.1 b ⟨h0, hn1⟩
      obtain ⟨blk2, hb2⟩ := own2 b h2
      exact hrev b blk blk2 hb hb1 hb2
    · exact ⟨hg1 b hs h1, hn2⟩
  case f2 =>
    obtain ⟨h0, hn2⟩ := hf
    by_cases h1 : b ∈ gw1.ownedList
    · exact Or.inr ⟨⟨h1, hn2⟩, hown b h0⟩
    · exact Or.inl ⟨h0, h1⟩
  have MOD : ∀ b, (TouchesBlock ((mr1 ++ mr2).filter (fun r => (m.blocks r.1).isSome)) b ∨
      ((mb1 b ∨ mb2 b ∨ ((m.blocks b).isNone = true ∧ (b ∈ gw1.ownedList ∧ b ∉ gw.ownedList))) ∧
        (m.blocks b).isSome = true)) → b ∈ gw.ownedList ∨ b ∈ gw2.ownedList ∨ (X1 b ∨ X2 b) := by
    intro b hb
    have hs : (m.blocks b).isSome = true := by
      rcases hb with ⟨r, hr, hrb⟩ | ⟨_, hs⟩
      · have := (List.mem_filter.mp hr).2; rw [hrb] at this; exact this
      · exact hs
    have ht : (TouchesBlock mr1 b ∨ mb1 b) ∨ (TouchesBlock mr2 b ∨ mb2 b) := by
      rcases hb with ⟨r, hr, hrb⟩ | ⟨hmb, _⟩
      · rcases List.mem_append.mp (List.mem_filter.mp hr).1 with h | h
        · exact Or.inl (Or.inl ⟨r, h, hrb⟩)
        · exact Or.inr (Or.inl ⟨r, h, hrb⟩)
      · rcases hmb with h | h | ⟨hn, _⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
        · rw [Option.isNone_iff_eq_none] at hn; rw [hn] at hs; cases hs
    rcases ht with ht | ht
    · rcases mod1 b ht with h | h | h
      · exact Or.inl h
      · exact Or.inl (hg1 b hs h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases mod2 b ht with h | h | h
      · exact Or.inl (hg1 b hs h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  have FR : FramePreserved m m2 (fun b => b ∈ gw.ownedList ∨ b ∈ gw2.ownedList ∨ (X1 b ∨ X2 b) ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os2.strerrorBlk = some b) := by
    refine OSLocalEffect.to_framePreserved C (fun b hs hna => ⟨fun ht => ?_, fun hmb => ?_, fun hf => hna (Or.inl hf.1),
      fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun he => (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))).elim⟩)
      (fun b _ hna ha => hna (Or.inr (Or.inl ha.1)))
    · rcases MOD b (Or.inl ht) with h | h | h
      · exact hna (Or.inl h)
      · exact hna (Or.inr (Or.inl h))
      · exact hna (Or.inr (Or.inr (Or.inl h)))
    · rcases MOD b (Or.inr hmb) with h | h | h
      · exact hna (Or.inl h)
      · exact hna (Or.inr (Or.inl h))
      · exact hna (Or.inr (Or.inr (Or.inl h)))
  have SP := sp1.trans sp2
  exact ⟨⟨L2, e2.trans e1, gz2.trans gz1, pa2.trans pa1, inv2, mo2, hf2, hnew, sv2, hstr, FR, SP,
    OSLocalEffect.to_noHeapLeak C (fun b ha => ha.1), ms2⟩, _, _, C, MOD⟩

theorem gzrd_frozenStep_mono {c : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {X Y : BlockSet} (hXY : ∀ b, X b → Y b)
    (P : FrozenGzReadStepPostCore c prog gEnv m0 os0 m os gw X m' os' gw') :
    FrozenGzReadStepPostCore c prog gEnv m0 os0 m os gw Y m' os' gw' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hfp, hsp, a13, a14⟩, mr, mb, heff, hmod⟩ := P
  have hS : ∀ b, (b ∈ gw.ownedList ∨ b ∈ gw'.ownedList ∨ X b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨
      os'.strerrorBlk = some b) → (b ∈ gw.ownedList ∨ b ∈ gw'.ownedList ∨ Y b ∨ b = os.errnoBlk ∨
      os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) := fun b h => by
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (hXY b h)))
    · exact Or.inr (Or.inr (Or.inr h))
  refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ⟨fun b hs hna => hfp.1 b hs (fun h => hna (hS b h)),
    fun b blk hn hs hna => hfp.2 b blk hn hs (fun h => hna (hS b h))⟩, hsp.mono hXY, a13, a14⟩, mr, mb, heff,
    fun b hb => ?_⟩
  rcases hmod b hb with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (hXY b h))

end Zlib.Proof.GzreadRd
