import Zlib.Proof.Gzread.Avail.Trans

/-! # `gz_avail`: extending a step post by `gz_state`-only stores (`Zlib.Proof.GzreadAvailTrans2`)

After `gz_load` returns, `gz_avail` stores `strm->avail_in` and `strm->next_in` (bytes `[136, 148)`
of the `gz_state` block).  `gzAv_post_gzMut` extends the callee's `FrozenGzReadStepPost` over such
stores, given the re-established invariant at the final memory. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzAv_post_gzMut {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mm m' m5 : Mem} {os os' : OSState} {gw gw' : GzWitness} {extra : BlockSet} {lo hi : Nat}
    (hp : FrozenGzReadStepPostCore cX prog gEnv m0 os0 mm os gw extra m' os' gw')
    (hmut : MemMutRange m' m5 gw'.gzBid lo hi)
    (hd : (hi ≤ 24 ∨ 44 ≤ lo) ∧ (hi ≤ 184 ∨ 192 ≤ lo))
    (hinv5 : GzStateInvCore cX true prog.tags gEnv m5 gw') :
    FrozenGzReadStepPostCore cX prog gEnv m0 os0 mm os gw extra m5 os' gw' := by
  obtain ⟨⟨hlib, herr, hbid, hpid, hinv, hmode, hfresh, hnew, hstr, hstr2, hfp, hspp, hnhl, hsafe⟩, mr, mb, heff,
    hmod⟩ := hp
  have hgzmem : gw'.gzBid ∈ gw'.ownedList := by simp [GzWitness.ownedList]
  obtain ⟨gblk, hgb, hgk, _⟩ := hinv.owned_heap gw'.gzBid hgzmem
  have hgz0 := hfresh gw'.gzBid hgzmem
  have hne_err : gw'.gzBid ≠ os'.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact hgz0.2
  have E : OSLocalEffect m' m5 os' os' [(gw'.gzBid, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m' os').mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmut (by simp [hgb]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have hkeep : ∀ b, b ≠ gw'.gzBid → m5.blocks b = m'.blocks b := hmut.2.1
  have hnt : ∀ b, (m0.blocks b).isSome = true → ¬ TouchesBlock [(gw'.gzBid, lo, hi)] b := by
    intro b hm0 ⟨r, hr, hrb⟩
    simp only [List.mem_singleton] at hr; subst hr; subst hrb
    have h1 := hgz0.1; rw [Option.isNone_iff_eq_none] at h1; dsimp only at hm0; rw [h1] at hm0; cases hm0
  have hlib5 := OSLocalEffect.to_libGlobalsOk hlib E (fun b hm0 _ => ⟨hnt b hm0, id, id, fun _ => rfl⟩)
    (fun _ => rfl)
  have hmode5 : readIntField? prog.tags m5 (.ptr gw'.gzBid 0) "gz_state" "mode" = some 7247 := by
    unfold readIntField?
    rw [readField?_gz_of_osLocalEffect h E hgb hne_err id (fun _ => rfl)
      (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)]
    exact hmode
  have hsafe5 := gzStrmMsgSafe_of_osLocalEffect h E hgb hne_err id rfl
    (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hd) hsafe
  have T := gzAv_osEff_congr (a2 := fun b => b ∈ gw'.ownedList ∧ b ∉ gw.ownedList)
    (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ gw'.ownedList)
    (fun b => ⟨fun h => h.elim (fun h => h.1) False.elim, fun h => Or.inl ⟨h, id⟩⟩)
    (fun b => ⟨fun h => h.elim id (fun h => h.1.elim), Or.inl⟩) (heff.trans E)
  refine ⟨⟨hlib5, herr, hbid, hpid, hinv5, hmode5, hfresh, hnew, fun b hb => ?_, hstr2, ?_, ?_, ?_, hsafe5⟩,
    _, _, T, ?_⟩
  · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstr b hb
    exact ⟨h1, h2, h3, blk, (hkeep b (fun he => h1 (he ▸ hgzmem))).trans hblk, hk, hpm⟩
  · refine ⟨fun b hs hna => ?_, fun b blk hn hs hna => ?_⟩
    · have hbz : b ≠ gw'.gzBid := fun he => hna (Or.inr (Or.inl (by rw [he]; exact hgzmem)))
      rw [hkeep b hbz]; exact hfp.1 b hs hna
    · have hbz : b ≠ gw'.gzBid := fun he => hna (Or.inr (Or.inl (by rw [he]; exact hgzmem)))
      exact hfp.2 b blk hn (by rw [← hkeep b hbz]; exact hs) hna
  · refine ⟨Nat.le_trans hspp.1 hmut.1, fun b blk hb hk => ?_⟩
    obtain ⟨hA, blk', hb', hk'⟩ := hspp.2 b blk hb hk
    have hbz : b ≠ gw'.gzBid := fun he => by
      rw [he, hgb] at hb'; cases hb'; rw [hgk] at hk'; cases hk'
    exact ⟨fun hn => (hkeep b hbz).trans (hA hn), blk', (hkeep b hbz).trans hb', hk'⟩
  · intro b blk hb hk
    by_cases hbz : b = gw'.gzBid
    · exact Or.inr (by rw [hbz]; exact hgzmem)
    · exact hnhl b blk (by rw [← hkeep b hbz]; exact hb) hk
  · intro b hb
    rcases hb with ⟨r, hr, hrb⟩ | hmb
    · rcases List.mem_append.mp hr with hr | hr
      · exact hmod b (Or.inl ⟨r, hr, hrb⟩)
      · simp only [List.mem_singleton] at hr; subst hr
        exact Or.inr (Or.inl (by rw [← hrb]; exact hgzmem))
    · rcases hmb with h1 | h1 | ⟨_, h1⟩
      · exact hmod b (Or.inr h1)
      · exact h1.elim
      · exact Or.inr (Or.inl h1.1)

/-- Two consecutive single-block mutations of the same block compose. -/
theorem gzAv_memMut_trans {m1 m2 m3 : Mem} {b : BlockId} {lo1 hi1 lo2 hi2 lo hi : Nat}
    (h12 : MemMutRange m1 m2 b lo1 hi1) (h23 : MemMutRange m2 m3 b lo2 hi2)
    (hl1 : lo ≤ lo1) (hh1 : hi1 ≤ hi) (hl2 : lo ≤ lo2) (hh2 : hi2 ≤ hi) : MemMutRange m1 m3 b lo hi := by
  refine ⟨Nat.le_trans h12.1 h23.1, fun x hx => (h23.2.1 x hx).trans (h12.2.1 x hx), fun blk hb => ?_⟩
  obtain ⟨blk2, hb2, hm2, hy2⟩ := h12.2.2 blk hb
  obtain ⟨blk3, hb3, hm3, hy3⟩ := h23.2.2 blk2 hb2
  refine ⟨blk3, hb3, ⟨hm3.1.trans hm2.1, hm3.2.1.trans hm2.2.1, hm3.2.2.1.trans hm2.2.2.1,
    hm3.2.2.2.1.trans hm2.2.2.2.1, hm3.2.2.2.2.trans hm2.2.2.2.2⟩, fun i hi' => ?_⟩
  rw [hy3 i (by omega), hy2 i (by omega)]

end Zlib.Proof
