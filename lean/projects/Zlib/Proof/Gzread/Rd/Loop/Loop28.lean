import Zlib.Proof.Gzread.Rd.Loop.Loop27

/-! # `gz_read` loop exit: dropping the slot `n` after its bytes changed, and removing it from the extra set
(`Zlib.Proof.GzreadRdLoop28`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_dropNS {m_after : Mem} {bs : List BlockId} {b : BlockId} {blk : Block}
    (hstk : ∀ x ∈ bs, ∃ b0, m_after.blocks x = some b0 ∧ b0.kind = .stack)
    (hb : m_after.blocks b = some blk) (hns : blk.kind ≠ .stack) :
    b ∉ bs ∧ (dropBlks m_after bs).blocks b = some blk := by
  have hnot : b ∉ bs := by
    intro hm
    obtain ⟨b0, hb0, hk0⟩ := hstk b hm
    rw [hb0] at hb; cases hb; exact hns hk0
  exact ⟨hnot, by rw [dropBlks_blocks_not_mem m_after bs hnot]; exact hb⟩

theorem gzrd_drop_gzStateInvBase {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m_after : Mem}
    {bs : List BlockId} {gw : GzWitness} (hstk : ∀ x ∈ bs, ∃ b0, m_after.blocks x = some b0 ∧ b0.kind = .stack)
    (hi : GzStateInvBase tP cX cI tags gEnv m_after gw) : GzStateInvBase tP cX cI tags gEnv (dropBlks m_after bs) gw :=
  GzStateInvBase.congr_blocks
    (fun b hb => dropBlks_blocks_not_mem _ _ (gzrd_dropNS hstk (hi.owned_heap b hb).choose_spec.1
      (by rw [(hi.owned_heap b hb).choose_spec.2.1]; decide)).1)
    (fun b _ hba hgk _ => dropBlks_blocks_not_mem _ _ (gzrd_dropNS hstk hba (by rw [hgk]; decide)).1) hi

theorem gzrd_drop_osStrerrorValid {m0 m_after : Mem} {os : OSState} {disj : BlockId → Prop} {bs : List BlockId}
    (hstk : ∀ x ∈ bs, ∃ b0, m_after.blocks x = some b0 ∧ b0.kind = .stack)
    (h : OsStrerrorValid m0 m_after os disj) : OsStrerrorValid m0 (dropBlks m_after bs) os disj := by
  intro b hb
  obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := h b hb
  exact ⟨h1, h2, h3, blk, (gzrd_dropNS hstk hblk (by rw [hk]; decide)).2, hk, hp⟩

theorem gzrd_frozenStep_dropW {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∃ b0, m_after.blocks x = some b0 ∧ b0.kind = .stack)
    (hlib0 : LibGlobalsOk prog gEnv m0 os0 m_clean os)
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw extra m_after os' gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 m_clean os gw extra (dropBlks m_after bs) os' gw' := by
  obtain ⟨⟨hlib, herr, hbid, hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := hp
  obtain ⟨gblk, hgb, hgk, _⟩ := hinv.owned_heap gw'.gzBid (by simp [GzWitness.ownedList])
  have hgz_not : gw'.gzBid ∉ bs := (gzrd_dropNS hstk hgb (by rw [hgk]; decide)).1
  refine ⟨⟨hslot.drop_libGlobalsOk hlib0 hlib, herr, hbid, hpid, gzrd_drop_gzStateInvBase hstk hinv, ?_, hfresh,
    fun b hb hnb => hslot.isNone_clean (hnew b hb hnb), gzrd_drop_osStrerrorValid hstk hstr,
    fun b hb => (hstr2 b hb).imp id hslot.isNone_clean, hslot.drop_framePreserved hfp,
    hslot.drop_stackPostPreserved' hspp, hslot.drop_noHeapLeak hnhl,
    hsafe.congr_block (dropBlks_blocks_not_mem _ _ hgz_not) rfl⟩, mr, mb, heff.post_drop_no_stack_freed hslot, hmod⟩
  rw [readIntField?_congr_block prog.tags (dropBlks_blocks_not_mem _ _ hgz_not)]; exact hmode

/-- A block absent before and after can be removed from the extra set. -/
theorem gzrd_frozenStep_dropX {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {X : BlockSet} {bid : BlockId}
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw (fun b => X b ∨ b = bid) m' os' gw')
    (h0 : m.blocks bid = none) (h0' : m'.blocks bid = none) :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw X m' os' gw' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hfp, hsp, a13, a14⟩, mr, mb, heff, hmod⟩ := hp
  have hS : ∀ b, b ≠ bid → ¬ (b ∈ gw.ownedList ∨ b ∈ gw'.ownedList ∨ X b ∨ b = os.errnoBlk ∨
      os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) → ¬ (b ∈ gw.ownedList ∨ b ∈ gw'.ownedList ∨
      (X b ∨ b = bid) ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) := by
    intro b hne hna hc
    rcases hc with h | h | h | h
    · exact hna (Or.inl h)
    · exact hna (Or.inr (Or.inl h))
    · rcases h with h | h
      · exact hna (Or.inr (Or.inr (Or.inl h)))
      · exact hne h
    · exact hna (Or.inr (Or.inr (Or.inr h)))
  have hne_of_some : ∀ b, (m.blocks b).isSome = true → b ≠ bid := fun b hs he => by
    subst he; rw [h0] at hs; cases hs
  refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    ⟨fun b hs hna => hfp.1 b hs (hS b (hne_of_some b hs) hna),
     fun b blk hn hs hna => hfp.2 b blk hn hs (hS b (fun he => by subst he; rw [h0'] at hs; cases hs) hna)⟩,
    ⟨hsp.1, fun b blk hb hk => ⟨fun hnx => (hsp.2 b blk hb hk).1 (fun hc => hc.elim hnx
      (fun he => by subst he; rw [h0] at hb; cases hb)), (hsp.2 b blk hb hk).2⟩⟩, a13, a14⟩,
    _, _, gzL_osEff_restrictLive heff, fun b hb => ?_⟩
  have hs : (m.blocks b).isSome = true := by
    rcases hb with ⟨r, hr, hrb⟩ | ⟨_, hs⟩
    · have := (List.mem_filter.mp hr).2; rw [hrb] at this; exact this
    · exact hs
  have ht : TouchesBlock mr b ∨ mb b := by
    rcases hb with ⟨r, hr, hrb⟩ | ⟨hmb, _⟩
    · exact Or.inl ⟨r, (List.mem_filter.mp hr).1, hrb⟩
    · exact Or.inr hmb
  rcases hmod b ht with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h (hne_of_some b hs)

end Zlib.Proof.GzreadRd
