import Zlib.Proof.Gzread.Rd.Loop.Loop9

/-! # `gz_read` loop: the step post and the loop-head facts survive writes to the slot `n`
(`Zlib.Proof.GzreadRdLoop10`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_frozenStep_slotMut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {X : BlockSet} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    {m' : Mem} {bid : BlockId} {lo hi : Nat} {sblk : Block}
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m2 os2 gw2 X m1 os1 gw1) (hX : X bid)
    (hm0 : (m0.blocks bid).isNone = true) (hsb : m1.blocks bid = some sblk) (hsk : sblk.kind = .stack)
    (hmut : MemMutRange m1 m' bid lo hi) :
    FrozenGzReadStepPost prog gEnv m0 os0 m2 os2 gw2 X m' os1 gw1 := by
  obtain ⟨⟨hlib, herr, hbid', hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := F
  obtain ⟨hlib', hinv', hmode', _, hstr', hsafe'⟩ :=
    gzrd_stepPre_slotMut ⟨hlib, hinv, hmode, hfresh, hstr, hsafe⟩ hm0 hsb hsk hmut
  have hblk : ∀ b, b ≠ bid → m'.blocks b = m1.blocks b := hmut.2.1
  obtain ⟨sblk', hsb', hmeta, _⟩ := hmut.2.2 sblk hsb
  have hsk' : sblk'.kind = .stack := hmeta.2.2.2.1.trans hsk
  have hXb : ∀ b, b = bid → X b := fun b he => by subst he; exact hX
  refine ⟨⟨hlib', herr, hbid', hpid, hinv', hmode', hfresh, hnew, hstr', hstr2,
    ⟨fun b hs hna => by
        have hne : b ≠ bid := fun he => hna (Or.inr (Or.inr (Or.inl (hXb b he))))
        rw [hblk b hne]; exact hfp.1 b hs hna,
      fun b blk hn hs hna => by
        have hne : b ≠ bid := fun he => hna (Or.inr (Or.inr (Or.inl (hXb b he))))
        rw [hblk b hne] at hs; exact hfp.2 b blk hn hs hna⟩,
    ⟨Nat.le_trans hspp.1 hmut.1, fun b blk hb hk => ⟨fun hnx => by
        have hne : b ≠ bid := fun he => hnx (hXb b he)
        rw [hblk b hne]; exact (hspp.2 b blk hb hk).1 hnx, by
        by_cases hne : b = bid
        · subst hne; exact ⟨sblk', hsb', hsk'⟩
        · rw [hblk b hne]; exact (hspp.2 b blk hb hk).2⟩⟩,
    fun b blk hb hk => by
      by_cases hne : b = bid
      · subst hne; rw [hsb'] at hb; cases hb; rw [hsk'] at hk; cases hk
      · rw [hblk b hne] at hb; exact hnhl b blk hb hk,
    hsafe'⟩, mr ++ [(bid, lo, hi)], fun b => mb b ∨ False ∨ ((m2.blocks b).isNone = true ∧
      (b ∈ gw1.ownedList ∧ b ∉ gw2.ownedList)), ?_, fun b hb => ?_⟩
  · have E2 : OSLocalEffect m1 m' os1 os1 [(bid, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) :=
      OSLocalEffect.step_range_in (OSLocalEffect.refl_mr m1 os1 _) hmut (by rw [hsb]; rfl) (Nat.le_refl _) (Nat.le_refl _)
    exact gzAv_osEff_congr (fun b => ⟨fun h => h.elim (fun h => h.1) False.elim, fun h => Or.inl ⟨h, id⟩⟩)
      (fun b => ⟨fun h => h.elim id (fun h => h.1.elim), Or.inl⟩) (heff.trans E2)
  · rcases hb with ⟨r, hr, hrb⟩ | h | h | ⟨_, h⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hmod b (Or.inl ⟨r, hr, hrb⟩)
      · simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (Or.inr (hXb b hrb.symm))
    · exact hmod b (Or.inr h)
    · exact h.elim
    · exact Or.inr (Or.inl h.1)

end Zlib.Proof.GzreadRd
