import Zlib.Proof.Gzread.Avail.Wire

/-! # `gz_avail`: transporting the `gz_load` step post back to the `gz_avail` entry state
(`Zlib.Proof.GzreadAvailTrans`)

`gz_avail` allocates the stack slot `got`, `memmove`s the unread input to the start of `state->in`
and then calls `gz_load(state, in + have, size - have, &got)`.  The lemmas here move the callee's
`FrozenGzReadStepPost` (relative to the post-`memmove` memory, with `extraMod ⊆ {got, in}`) to the
caller's entry memory, after freeing `got`, with `extraMod = ∅`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAv_freeStack_single {m : Mem} {bid : BlockId} {blk : Block} (hb : m.blocks bid = some blk)
    (hk : blk.kind = .stack) : m.freeStack [bid] = dropBlks m [bid] := by
  cases m with
  | mk blks nb frs =>
    simp only [Mem.freeStack, dropBlks]; congr 1; funext b
    by_cases hm : b = bid
    · subst hm; dsimp only at hb; simp [hb, hk]
    · simp [hm]

theorem gzAv_osEff_congr {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb a1 a2 f1 f2 : BlockId → Prop} (ha : ∀ b, a1 b ↔ a2 b) (hf : ∀ b, f1 b ↔ f2 b)
    (h : OSLocalEffect m m' os os' mr mb a1 f1) : OSLocalEffect m m' os os' mr mb a2 f2 := by
  have e1 : a1 = a2 := funext fun b => propext (ha b)
  have e2 : f1 = f2 := funext fun b => propext (hf b)
  subst e1 e2; exact h

/-- Ranges / mutable-block marks on a block absent from the pre-state can be dropped. -/
theorem gzAv_osEff_restrict {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb a f : BlockId → Prop} {x : BlockId} (hx : m.blocks x = none)
    (h : OSLocalEffect m m' os os' mr mb a f) :
    OSLocalEffect m m' os os' (mr.filter (fun r => r.1 != x)) (fun b => mb b ∧ b ≠ x) a f := by
  rcases h with ⟨hn, he, hbud, hstr, hp, hm, hew, hfr, hdr, hal⟩
  have hT : ∀ b, TouchesBlock (mr.filter (fun r => r.1 != x)) b → TouchesBlock mr b :=
    fun b ⟨r, hr, hrb⟩ => ⟨r, (List.mem_filter.mp hr).1, hrb⟩
  have hT' : ∀ b, b ≠ x → TouchesBlock mr b → TouchesBlock (mr.filter (fun r => r.1 != x)) b :=
    fun b hb ⟨r, hr, hrb⟩ => ⟨r, List.mem_filter.mpr ⟨hr, by simp [hrb, hb]⟩, hrb⟩
  have hI' : ∀ b i, b ≠ x → InMutRanges mr b i → InMutRanges (mr.filter (fun r => r.1 != x)) b i :=
    fun b i hb ⟨r, hr, hrb, h1, h2⟩ => ⟨r, List.mem_filter.mpr ⟨hr, by simp [hrb, hb]⟩, hrb, h1, h2⟩
  have hsx : ∀ b, (m.blocks b).isSome = true → b ≠ x := fun b hs he => by subst he; rw [hx] at hs; cases hs
  refine ⟨hn, he, hbud, hstr, fun b hs hnt hnm hnf hne hse => ?_, fun b blk hb hne htm hnf hse => ?_,
    fun eblk heb hnf hse => let ⟨e', h1, h2, h3⟩ := hew eblk heb hnf hse
      ⟨e', h1, h2, fun hc ht hm => h3 hc (fun t => ht (hT' _ (hsx _ (by simp [heb])) t))
        (fun y => hm ⟨y, hsx _ (by simp [heb])⟩)⟩, hfr, hdr, hal⟩
  · have hbx := hsx b hs
    exact hp b hs (fun ht => hnt (hT' b hbx ht)) (fun hmb => hnm ⟨hmb, hbx⟩) hnf hne hse
  · have hbx : b ≠ x := hsx b (by simp [hb])
    have htm' : TouchesBlock mr b ∨ mb b := by
      rcases htm with ht | ⟨hmb, _⟩
      · exact Or.inl (hT b ht)
      · exact Or.inr hmb
    obtain ⟨blk', h1, h2, h3⟩ := hm b blk hb hne htm' hnf hse
    exact ⟨blk', h1, h2, fun hnm i hni => h3 (fun hmb => hnm ⟨hmb, hbx⟩) i (fun hi => hni (hI' b i hbx hi))⟩

theorem gzAv_drop_nonStack {m_after : Mem} {bs : List BlockId} {b : BlockId} {blk : Block}
    (hstk : ∀ x ∈ bs, ∃ b0, m_after.blocks x = some b0 ∧ b0.kind = .stack)
    (hb : m_after.blocks b = some blk) (hns : blk.kind ≠ .stack) :
    b ∉ bs ∧ (dropBlks m_after bs).blocks b = some blk := by
  have hnot : b ∉ bs := by
    intro hm
    obtain ⟨b0, hb0, hk0⟩ := hstk b hm
    rw [hb0] at hb; cases hb; exact hns hk0
  exact ⟨hnot, by rw [dropBlks_blocks_not_mem m_after bs hnot]; exact hb⟩

/-- `GzReadStepPostCore.drop` where the slot may have been written (it only has to stay a stack block). -/
theorem gzAv_postCore_drop {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∃ b0, m_after.blocks x = some b0 ∧ b0.kind = .stack)
    (hlib0 : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hp : GzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m_after os' gw') :
    GzReadStepPostCore cX prog gEnv m0 os0 m_clean os gw extra (dropBlks m_after bs) os' gw' := by
  obtain ⟨hlib, herr, hbid, hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩ := hp
  obtain ⟨gblk, hgb, hgk, _⟩ := hinv.owned_heap gw'.gzBid (by simp [GzWitness.ownedList])
  have hgz_not : gw'.gzBid ∉ bs := (gzAv_drop_nonStack hstk hgb (by rw [hgk]; decide)).1
  refine ⟨hslot.drop_libGlobalsOk hlib0 hlib, herr, hbid, hpid, ?_, ?_, hfresh,
    fun b hb hnb => hslot.isNone_clean (hnew b hb hnb), ?_,
    fun b hb => (hstr2 b hb).imp id hslot.isNone_clean, hslot.drop_framePreserved hfp,
    hslot.drop_stackPostPreserved' hspp, hslot.drop_noHeapLeak hnhl,
    hsafe.congr_block (dropBlks_blocks_not_mem _ _ hgz_not) rfl⟩
  · exact GzStateInvBase.congr_blocks
      (fun b hb => by
        obtain ⟨blk, hblk, hk, _⟩ := hinv.owned_heap b hb
        exact dropBlks_blocks_not_mem _ _ (gzAv_drop_nonStack hstk hblk (by rw [hk]; decide)).1)
      (fun b _ hba hgk' _ => dropBlks_blocks_not_mem _ _ (gzAv_drop_nonStack hstk hba (by rw [hgk']; decide)).1) hinv
  · rw [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not)]; exact hmode
  · intro b hb
    obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstr b hb
    exact ⟨h1, h2, h3, blk, (gzAv_drop_nonStack hstk hblk (by rw [hk]; decide)).2, hk, hpm⟩

theorem gzAv_frozenPost_drop {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∃ b0, m_after.blocks x = some b0 ∧ b0.kind = .stack)
    (hlib0 : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m_after os' gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 m_clean os gw extra (dropBlks m_after bs) os' gw' := by
  obtain ⟨hc, mr, mb, heff, hmod⟩ := hp
  refine ⟨gzAv_postCore_drop hslot hstk hlib0 hc, mr, mb, heff.post_drop hslot ?_, hmod⟩
  intro b hb hf
  obtain ⟨blk, hbm, hk, _⟩ := heff.2.2.2.2.2.2.2.1 b hf
  obtain ⟨b0, hb0, hk0⟩ := hslot.is_stack b hb
  rw [hb0] at hbm; cases hbm; rw [hk0] at hk; cases hk

/-- The callee's pre-state differs from ours only inside an owned heap block. -/
theorem gzAv_frozen_pre {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {ma mm m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet} {inBid : BlockId} {lo hi : Nat}
    (hmut : MemMutRange ma mm inBid lo hi) (hinb : ∃ blk, ma.blocks inBid = some blk ∧ blk.kind = .heap)
    (hinS : inBid ∈ gw.ownedList ∨ inBid ∈ gw'.ownedList)
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 mm os gw extra m' os' gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 ma os gw extra m' os' gw' := by
  obtain ⟨iblk, hib, hik⟩ := hinb
  obtain ⟨iblk', hib', _, _⟩ := hmut.2.2 iblk hib
  have hsome : ∀ b, (mm.blocks b).isSome = true → (ma.blocks b).isSome = true := fun b hs => by
    by_cases hb : b = inBid
    · subst hb; simp [hib]
    · rwa [← hmut.2.1 b hb]
  have hnone : ∀ b, (mm.blocks b).isNone = true → (ma.blocks b).isNone = true := fun b hs => by
    by_cases hb : b = inBid
    · subst hb; rw [hib'] at hs; cases hs
    · rwa [← hmut.2.1 b hb]
  have hinS' : ∀ b, b = inBid → b ∈ gw.ownedList ∨ b ∈ gw'.ownedList := fun b hb => hb ▸ hinS
  obtain ⟨⟨hlib, herr, hbid, hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := hp
  have E1 : OSLocalEffect ma mm os os [(inBid, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl ma os).mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmut (by simp [hib]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hfS : ∀ b, (b ∈ gw.ownedList ∧ b ∉ gw'.ownedList) → (ma.blocks b).isSome = true := fun b hf => by
    obtain ⟨blk, hbm, _⟩ := heff.2.2.2.2.2.2.2.1 b hf
    exact hsome b (by simp [hbm])
  have T := gzAv_osEff_congr (a2 := fun b => b ∈ gw'.ownedList ∧ b ∉ gw.ownedList)
    (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ gw'.ownedList)
    (fun b => ⟨fun h => h.elim (fun h => h.1.elim) id, fun h => Or.inr h⟩)
    (fun b => ⟨fun h => h.elim False.elim (fun h => h.1), fun h => Or.inr ⟨h, hfS b h⟩⟩) (E1.trans heff)
  refine ⟨⟨hlib, herr, hbid, hpid, hinv, hmode, hfresh, fun b hb hnb => hnone b (hnew b hb hnb), hstr,
    fun b hb => (hstr2 b hb).imp id (hnone b), ?_, ?_, ?_, hsafe⟩, _, _, T, ?_⟩
  · refine ⟨fun b hs hna => ?_, fun b blk hn hs hna => ?_⟩
    · have hb : b ≠ inBid := fun he => hna (by
        rcases hinS' b he with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
      rw [← hmut.2.1 b hb] at hs ⊢; exact hfp.1 b hs hna
    · have hb : b ≠ inBid := fun he => by rw [he, hib] at hn; cases hn
      exact hfp.2 b blk (by rw [hmut.2.1 b hb]; exact hn) hs hna
  · refine ⟨Nat.le_trans hmut.1 hspp.1, fun b blk hb hk => ?_⟩
    have hbi : b ≠ inBid := fun he => by rw [he, hib] at hb; cases hb; rw [hik] at hk; cases hk
    exact hspp.2 b blk (by rw [hmut.2.1 b hbi]; exact hb) hk
  · intro b blk hb hk
    exact (hnhl b blk hb hk).imp (hsome b) id
  · intro b hb
    rcases hb with ⟨r, hr, hrb⟩ | hmb
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_singleton] at hr; subst hr
        rcases hinS' b hrb.symm with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact hmod b (Or.inl ⟨r, hr, hrb⟩)
    · rcases hmb with h | h | ⟨_, h⟩
      · exact h.elim
      · exact hmod b (Or.inr h)
      · exact h.elim

/-- Shrink `extraMod ⊆ {bid, inBid}` to `∅` once `bid` is gone and `inBid` is owned. -/
theorem gzAv_frozen_shrink {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m'' : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet} {bid inBid : BlockId}
    (hbid : m.blocks bid = none) (hbid'' : m''.blocks bid = none)
    (hinS : inBid ∈ gw.ownedList ∨ inBid ∈ gw'.ownedList)
    (hinb : ∃ blk, m.blocks inBid = some blk ∧ blk.kind = .heap)
    (hext : ∀ b, extra b → b = bid ∨ b = inBid)
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m'' os' gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw (fun _ => False) m'' os' gw' := by
  obtain ⟨iblk, hib, hik⟩ := hinb
  obtain ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := hp
  have hS : ∀ b, ((m.blocks b).isSome = true ∨ (m''.blocks b).isSome = true) → extra b →
      b ∈ gw.ownedList ∨ b ∈ gw'.ownedList := by
    intro b hs he
    rcases hext b he with h1 | h1
    · subst h1
      rcases hs with hs | hs
      · rw [hbid] at hs; cases hs
      · rw [hbid''] at hs; cases hs
    · subst h1; exact hinS
  refine ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, ?_, ?_, hnhl, hsafe⟩, _, _,
    gzAv_osEff_restrict hbid heff, ?_⟩
  · refine ⟨fun b hs hna => hfp.1 b hs (fun hS' => hna ?_), fun b blk hn hs hna => hfp.2 b blk hn hs (fun hS' => hna ?_)⟩
    · rcases hS' with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases hS b (Or.inl hs) h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hS' with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases hS b (Or.inr (by simp [hs])) h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  · refine ⟨hspp.1, fun b blk hb hk => ⟨fun _ => (hspp.2 b blk hb hk).1 (fun he => ?_), (hspp.2 b blk hb hk).2⟩⟩
    rcases hext b he with h1 | h1
    · subst h1; rw [hbid] at hb; cases hb
    · subst h1; rw [hib] at hb; cases hb; rw [hik] at hk; cases hk
  · intro b hb
    have hbx : b ≠ bid ∧ (TouchesBlock mr b ∨ mb b) := by
      rcases hb with ⟨r, hr, hrb⟩ | ⟨hmb, hbx⟩
      · have hmf := List.mem_filter.mp hr
        refine ⟨fun he => ?_, Or.inl ⟨r, hmf.1, hrb⟩⟩
        subst he; simp [hrb] at hmf
      · exact ⟨hbx, Or.inr hmb⟩
    rcases hmod b hbx.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hext b h with h1 | h1
      · exact absurd h1 hbx.1
      · subst h1
        rcases hinS with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)

/-- The whole transport: callee post at the post-`memmove` memory ⟹ caller post at the entry memory
with `got` freed. -/
theorem gzAvail_transport {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw gw1 gw' : GzWitness} {bid inBid : BlockId} {A : Nat} {mm m' : Mem}
    {os' : OSState} {extra : BlockSet}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw) (hin : gw.in? = some inBid)
    (hcop : GzAvailCopied prog m bid inBid A mm)
    (hinS : inBid ∈ gw1.ownedList ∨ inBid ∈ gw'.ownedList)
    (hext : ∀ b, extra b → b = bid ∨ b = inBid)
    (P : FrozenGzReadStepPost prog gEnv m0 os0 mm os gw1 extra m' os' gw') :
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw1 (fun _ => False) (m'.freeStack [bid]) os' gw' := by
  obtain ⟨hle, base, hba, hmut, _⟩ := hcop
  have hslot : StackSlotExt [bid] m (allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32)))
      (max 1 (alignofTy prog.tags (.int .u32))) .rw .stack base (fun _ => .undef) (of_eq_true (decl_sz_int _ _))
      (of_eq_true (decl_al_int _ _)) hba) :=
    ⟨Nat.le_trans hle (Nat.le_succ _), fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact m.fresh _ hle,
      fun b hb => allocAt_blocks_ne m bid hle _ _ .rw .stack base _ _ _ hba (by simpa using hb),
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact Nat.lt_succ_self _,
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩⟩
  obtain ⟨iblk, hib, hik, _⟩ := hstep.2.1.owned_heap inBid (by simp [GzWitness.ownedList, hin])
  have hbne : bid ≠ inBid := fun he => by rw [← he, m.fresh bid hle] at hib; cases hib
  have hib_a := (hslot.agree inBid (by simp [Ne.symm hbne])).trans hib
  have P1 := gzAv_frozen_pre hmut ⟨iblk, hib_a, hik⟩ hinS P
  obtain ⟨sblk, hsb, hsk⟩ := hslot.is_stack bid (List.mem_singleton_self _)
  have hbmm := (hmut.2.1 _ hbne).trans hsb
  obtain ⟨_, blk', hb', hk'⟩ := P.1.2.2.2.2.2.2.2.2.2.2.2.1.2 bid _ hbmm hsk
  have hstk : ∀ x ∈ [bid], ∃ b0, m'.blocks x = some b0 ∧ b0.kind = .stack := fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact ⟨blk', hb', hk'⟩
  have P2 := gzAv_frozenPost_drop hslot hstk hstep.1 P1
  rw [gzAv_freeStack_single hb' hk']
  exact gzAv_frozen_shrink (m.fresh bid hle) (dropBlks_blocks_mem _ _ (List.mem_singleton_self _)) hinS
    ⟨iblk, hib, hik⟩ hext P2

end Zlib.Proof
