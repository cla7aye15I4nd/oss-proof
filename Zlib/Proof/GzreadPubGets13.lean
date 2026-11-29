import Zlib.Proof.GzreadPubGets12

/-! # `gzgets` loop body: read steps survive a call that leaves every block unchanged (`gz_room`, `memchr`)
(`Zlib.Proof.GzreadPubGets13`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_stepPre_unch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m' : Mem} {os : OSState} {gw : GzWitness}
    (hpre : GzReadStepPre prog gEnv m0 os0 m1 os gw) (hu : MemBlocksUnchanged m1 m') :
    GzReadStepPre prog gEnv m0 os0 m' os gw := by
  obtain ⟨hlib, hinv, hmode, hfresh, hsv, hms⟩ := hpre
  have hblk : ∀ b, m'.blocks b = m1.blocks b := hu.2
  obtain ⟨eblk, heb, hes, hea, hep, hek⟩ := hlib.2.2.errnoValid
  have hgz := hblk gw.gzBid
  refine ⟨?_, GzStateInvBase.congr_blocks (fun b _ => hblk b) (fun b _ _ _ _ => hblk b) hinv,
    by rw [readIntField?_congr_block prog.tags hgz]; exact hmode, hfresh, ?_, hms.congr_block hgz rfl⟩
  · refine LibGlobalsOk.of_framePreserved hlib (modSet := fun _ => False)
      ⟨fun b _ _ => hblk b, fun b blk hn hs _ => by rw [hblk b, hn] at hs; cases hs⟩
      (fun _ _ _ he => he) rfl ⟨eblk, (hblk _).trans heb, hes, hea, hep, hek⟩
  · intro b hb
    obtain ⟨h1, h2, h3, blk, hb1, hk, hp⟩ := hsv b hb
    exact ⟨h1, h2, h3, blk, (hblk b).trans hb1, hk, hp⟩

theorem gzrp_frozenStep_unch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {X : BlockSet} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    {m' : Mem} (F : FrozenGzReadStepPost prog gEnv m0 os0 m2 os2 gw2 X m1 os1 gw1) (hu : MemBlocksUnchanged m1 m') :
    FrozenGzReadStepPost prog gEnv m0 os0 m2 os2 gw2 X m' os1 gw1 := by
  obtain ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := F
  obtain ⟨hlib', hinv', hmode', _, hstr', hsafe'⟩ :=
    gzrp_stepPre_unch ⟨hlib, hinv, hmode, hfresh, hstr, hsafe⟩ hu
  have hblk : ∀ b, m'.blocks b = m1.blocks b := hu.2
  have hgzS : (m1.blocks gw1.gzBid).isSome = true := by
    obtain ⟨blk, h1, _⟩ := hinv.owned_heap gw1.gzBid (by simp [GzWitness.ownedList]); rw [h1]; rfl
  refine ⟨⟨hlib', herr, hbid', hpid, hinv', hmode', hfresh, hnew, hstr', hstr2,
    ⟨fun b hs hna => by rw [hblk b]; exact hfp.1 b hs hna,
      fun b blk hn hs hna => by rw [hblk b] at hs; exact hfp.2 b blk hn hs hna⟩,
    ⟨Nat.le_trans hspp.1 hu.1, fun b blk hb hk => ⟨fun hnx => by rw [hblk b]; exact (hspp.2 b blk hb hk).1 hnx, by
        rw [hblk b]; exact (hspp.2 b blk hb hk).2⟩⟩,
    fun b blk hb hk => by rw [hblk b] at hb; exact hnhl b blk hb hk,
    hsafe'⟩, mr ++ [(gw1.gzBid, 0, 0)], fun b => mb b ∨ False ∨ ((m2.blocks b).isNone = true ∧
      (b ∈ gw1.ownedList ∧ b ∉ gw2.ownedList)), ?_, fun b hb => ?_⟩
  · have E2 : OSLocalEffect m1 m' os1 os1 [(gw1.gzBid, 0, 0)] (fun _ => False) (fun _ => False) (fun _ => False) :=
      OSLocalEffect.step_range_in (OSLocalEffect.refl_mr m1 os1 _) (Zlib.Proof.Gzread.gzr_mmr_of_unchanged hu _)
        hgzS (Nat.le_refl _) (Nat.le_refl _)
    exact gzAv_osEff_congr (fun b => ⟨fun h => h.elim (fun h => h.1) False.elim, fun h => Or.inl ⟨h, id⟩⟩)
      (fun b => ⟨fun h => h.elim id (fun h => h.1.elim), Or.inl⟩) (heff.trans E2)
  · rcases hb with ⟨r, hr, hrb⟩ | h | h | ⟨_, h⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hmod b (Or.inl ⟨r, hr, hrb⟩)
      · simp only [List.mem_singleton] at hr; subst hr
        exact Or.inr (Or.inl (by rw [← hrb]; simp [GzWitness.ownedList]))
    · exact hmod b (Or.inr h)
    · exact h.elim
    · exact Or.inr (Or.inl h.1)

/-- The in-iteration state survives a call leaving every block unchanged. -/
theorem gzrp_GI_unch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {S0 : SymState}
    {gz b : BlockId} {o : Int64} {bv : BitVec 32} {j : Nat} {s : SymState} {gw2 : GzWitness}
    {m' : Mem} (r' : RegEnv) (G : GzrpGI prog gEnv m0 os0 S0 gz b o bv j s gw2) (hu : MemBlocksUnchanged s.mem m') :
    GzrpGI prog gEnv m0 os0 S0 gz b o bv j { regs := r', stack := s.stack, mem := m', os := s.os } gw2 := by
  obtain ⟨hr0, hj, ho0, h2, ⟨gw1, S1, hg1, F1⟩, S2, hg2, c1, c2, ⟨blk, hbk, hrw, hsz⟩, hap, hsk, hstk, hpb, ht⟩ := G
  have hblk : ∀ x, m'.blocks x = s.mem.blocks x := hu.2
  have hgz := hblk gz
  refine ⟨hr0, hj, ho0, h2, ⟨gw1, S1, hg1, gzrp_frozenStep_unch F1 hu⟩, gzrp_stepPre_unch S2 hu, hg2, c1, c2,
    ⟨blk, (hblk b).trans hbk, hrw, hsz⟩, hap, by rw [readIntField?_congr_block prog.tags hgz]; exact hsk, hstk,
    fun x hx => hpb x (by rw [readIntField?_congr_block prog.tags hgz] at hx; exact hx), fun x hx hlt => ?_⟩
  rw [readIntField?_congr_block prog.tags hgz] at hx
  exact GzStateInvBase.congr_blocks (fun x _ => hblk x) (fun x _ _ _ _ => hblk x) (ht x hx hlt)

end Zlib.Proof.GzreadPub
