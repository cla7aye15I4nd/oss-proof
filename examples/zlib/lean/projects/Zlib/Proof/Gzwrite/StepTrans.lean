import Zlib.Proof.Gzwrite.Base

/-! # Composition of two `GZ_WRITE` step postconditions (`Zlib.Proof.GzwriteStepTrans`)

Adapted copy of the `GZ_READ` composition (`frozenGzReadStepPost_trans`), not imported. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzw_osEff_congr {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb a1 a2 f1 f2 : BlockId → Prop} (ha : ∀ b, a1 b ↔ a2 b) (hf : ∀ b, f1 b ↔ f2 b)
    (h : OSLocalEffect m m' os os' mr mb a1 f1) : OSLocalEffect m m' os os' mr mb a2 f2 := by
  have e1 : a1 = a2 := funext fun b => propext (ha b)
  have e2 : f1 = f2 := funext fun b => propext (hf b)
  subst e1 e2; exact h

/-- Ranges / mutable-block marks on blocks absent from the pre-state can be dropped. -/
theorem gzw_osEff_restrictLive {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb a f : BlockId → Prop} (h : OSLocalEffect m m' os os' mr mb a f) :
    OSLocalEffect m m' os os' (mr.filter (fun r => (m.blocks r.1).isSome))
      (fun b => mb b ∧ (m.blocks b).isSome = true) a f := by
  rcases h with ⟨hn, he, hbud, hstr, hp, hm, hew, hfr, hdr, hal⟩
  have hT : ∀ b, TouchesBlock (mr.filter (fun r => (m.blocks r.1).isSome)) b → TouchesBlock mr b :=
    fun b ⟨r, hr, hrb⟩ => ⟨r, (List.mem_filter.mp hr).1, hrb⟩
  have hT' : ∀ b, (m.blocks b).isSome = true → TouchesBlock mr b →
      TouchesBlock (mr.filter (fun r => (m.blocks r.1).isSome)) b :=
    fun b hs ⟨r, hr, hrb⟩ => ⟨r, List.mem_filter.mpr ⟨hr, by show (m.blocks r.1).isSome = true; rw [hrb]; exact hs⟩, hrb⟩
  have hI' : ∀ b i, (m.blocks b).isSome = true → InMutRanges mr b i →
      InMutRanges (mr.filter (fun r => (m.blocks r.1).isSome)) b i :=
    fun b i hs ⟨r, hr, hrb, h1, h2⟩ =>
      ⟨r, List.mem_filter.mpr ⟨hr, by show (m.blocks r.1).isSome = true; rw [hrb]; exact hs⟩, hrb, h1, h2⟩
  refine ⟨hn, he, hbud, hstr, fun b hs hnt hnm hnf hne hse => ?_, fun b blk hb hne htm hnf hse => ?_,
    fun eblk heb hnf hse => let ⟨e', h1, h2, h3⟩ := hew eblk heb hnf hse
      ⟨e', h1, h2, fun hc ht hm => h3 hc (fun t => ht (hT' _ (by simp [heb]) t)) (fun x => hm ⟨x, by simp [heb]⟩)⟩,
    hfr, hdr, hal⟩
  · exact hp b hs (fun ht => hnt (hT' b hs ht)) (fun hmb => hnm ⟨hmb, hs⟩) hnf hne hse
  · have hs : (m.blocks b).isSome = true := by simp [hb]
    have htm' : TouchesBlock mr b ∨ mb b := by
      rcases htm with ht | ⟨hmb, _⟩
      · exact Or.inl (hT b ht)
      · exact Or.inr hmb
    obtain ⟨blk', h1, h2, h3⟩ := hm b blk hb hne htm' hnf hse
    exact ⟨blk', h1, h2, fun hnm i hni => h3 (fun hmb => hnm ⟨hmb, hs⟩) i (fun hi => hni (hI' b i hs hi))⟩

theorem gzw_frozenStepPost_trans {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os os1 os2 : OSState} {gw gw1 gw2 : GzWitness}
    {c1 c2 : Bool}
    (P1 : FrozenGzWriteStepPostCore c1 prog gEnv m0 os0 m os gw m1 os1 gw1)
    (P2 : FrozenGzWriteStepPostCore c2 prog gEnv m0 os0 m1 os1 gw1 m2 os2 gw2) :
    FrozenGzWriteStepPostCore c2 prog gEnv m0 os0 m os gw m2 os2 gw2 := by
  obtain ⟨⟨_, e1, rb1, gz1, pa1, inv1, _, _, new1, _, str1, _, sp1, _, _⟩, mr1, mb1, eff1, mod1⟩ := P1
  obtain ⟨⟨L2, e2, rb2, gz2, pa2, inv2, mo2, hf2, new2, sv2, str2, _, sp2, _, ms2⟩, mr2, mb2, eff2, mod2⟩ := P2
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
  have C1 := gzw_osEff_restrictLive (eff1.trans eff2)
  have C := gzw_osEff_congr (a2 := fun b => b ∈ gw2.ownedList ∧ b ∉ gw.ownedList)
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
    · refine Or.inr ⟨⟨h1, hn2⟩, ?_⟩
      obtain ⟨blk1, hb1, hk1, _⟩ := inv1.owned_heap b h1
      cases hm : m.blocks b with
      | some _ => rfl
      | none =>
        rcases eff1.2.2.2.2.2.2.2.2.2 b blk1 hm hb1 with ⟨_, _, ⟨hk, _⟩ | ⟨⟨_, hn⟩, _⟩⟩
        · rw [hk1] at hk; cases hk
        · exact (hn h0).elim
    · exact Or.inl ⟨h0, h1⟩
  have MOD : ∀ b, (TouchesBlock ((mr1 ++ mr2).filter (fun r => (m.blocks r.1).isSome)) b ∨
      ((mb1 b ∨ mb2 b ∨ ((m.blocks b).isNone = true ∧ (b ∈ gw1.ownedList ∧ b ∉ gw.ownedList))) ∧
        (m.blocks b).isSome = true)) → b ∈ gw.ownedList ∨ b ∈ gw2.ownedList := by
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
    · rcases mod1 b ht with h | h
      · exact Or.inl h
      · exact Or.inl (hg1 b hs h)
    · rcases mod2 b ht with h | h
      · exact Or.inl (hg1 b hs h)
      · exact Or.inr h
  have FR : FramePreserved m m2 (fun b => b ∈ gw.ownedList ∨ b ∈ gw2.ownedList ∨
      b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os2.strerrorBlk = some b) := by
    refine OSLocalEffect.to_framePreserved C (fun b hs hna => ⟨fun ht => ?_, fun hmb => ?_, fun hf => hna (Or.inl hf.1),
      fun he => hna (Or.inr (Or.inr (Or.inl he))), fun he => (hna (Or.inr (Or.inr (Or.inr (Or.inl he))))).elim⟩)
      (fun b _ hna ha => hna (Or.inr (Or.inl ha.1)))
    · rcases MOD b (Or.inl ht) with h | h
      · exact hna (Or.inl h)
      · exact hna (Or.inr (Or.inl h))
    · rcases MOD b (Or.inr hmb) with h | h
      · exact hna (Or.inl h)
      · exact hna (Or.inr (Or.inl h))
  have SP0 := sp1.trans sp2
  have SP : StackPostPreserved m m2 (fun _ => False) :=
    ⟨SP0.1, fun b blk hb hk => let ⟨a, c⟩ := SP0.2 b blk hb hk; ⟨fun _ => a (fun h => h.elim id id), c⟩⟩
  exact ⟨⟨L2, e2.trans e1, rb2.trans rb1, gz2.trans gz1, pa2.trans pa1, inv2, mo2, hf2, hnew, sv2, hstr, FR, SP,
    OSLocalEffect.to_noHeapLeak C (fun b ha => ha.1), ms2⟩, _, _, C, MOD⟩

end Zlib.Proof
