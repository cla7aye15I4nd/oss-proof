import Zlib.Proof.Gzwrite.Comp.ResetC

/-! # Preliminaries for the post-`deflateReset` state (`Zlib.Proof.GzwriteResetPre`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_dw_unique_alloc {tags : TypeEnv} {m : Mem} {sp : Val} {dw1 dw2 : DeflateWitness}
    (h1 : DeflateAllocInv tags m sp dw1) (h2 : DeflateAllocInv tags m sp dw2) : dw1 = dw2 := by
  obtain ⟨s1, w1, p1, hd1, b1⟩ := dw1
  obtain ⟨s2, w2, p2, hd2, b2⟩ := dw2
  obtain ⟨_, ⟨hst1, _⟩, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwin1, _, hprev1, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhead1, _⟩, _⟩, ⟨_, _, _, _, _, _, _, hpb1, _⟩, _⟩ := h1
  obtain ⟨_, ⟨hst2, _⟩, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwin2, _, hprev2, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhead2, _⟩, _⟩, ⟨_, _, _, _, _, _, _, hpb2, _⟩, _⟩ := h2
  have e0 := hst1.symm.trans hst2
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at e0
  subst e0
  have e1 := hwin1.symm.trans hwin2
  have e2 := hprev1.symm.trans hprev2
  have e3 := hhead1.symm.trans hhead2
  have e4 := hpb1.symm.trans hpb2
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

theorem gzw_frozenStep_localMB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {c c' : Bool}
    {m m1 : Mem} {os : OSState} {gw : GzWitness}
    (hpre : GzWriteStepPreCore c prog gEnv m0 os0 m os gw)
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    (heff : OSLocalEffect m m1 os os mr mb (fun _ => False) (fun _ => False))
    (htouch : ∀ b, TouchesBlock mr b ∨ mb b → b ∈ gw.ownedList)
    (hinv1 : GzStateInvBase true true c' prog.tags gEnv m1 gw)
    (hmode1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hms1 : GzStrmMsgSafe prog.tags m1 os gw.gzBid) :
    FrozenGzWriteStepPostCore c' prog gEnv m0 os0 m os gw m1 os gw := by
  obtain ⟨hlib, hinv, _, hfresh, hsv, _⟩ := hpre
  have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os := OSLocalEffect.to_libGlobalsOk hlib heff
    (fun b hm0 _ => ⟨fun ht => (by
        have := (hfresh _ (htouch b (Or.inl ht))).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0),
      fun hmb => (by
        have := (hfresh _ (htouch b (Or.inr hmb))).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0),
      id, fun _ => rfl⟩) (fun _ => rfl)
  have hsv1 : OsStrerrorValid m0 m1 os (fun b => b ∈ gw.ownedList) := fun b hb => by
    obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hsv b hb
    exact ⟨h1, h2, h3, blk, (heff.2.2.2.2.1 b (by rw [hblk]; rfl) (fun ht => h1 (htouch b (Or.inl ht)))
      (fun hmb => h1 (htouch b (Or.inr hmb))) id h3 (fun _ => rfl)).trans hblk, hk, hp⟩
  have FR : FramePreserved m m1 (fun b =>
      b ∈ gw.ownedList ∨ b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os.strerrorBlk = some b) :=
    OSLocalEffect.to_framePreserved heff
      (fun b _ hna => ⟨fun ht => hna (Or.inl (htouch b (Or.inl ht))), fun hmb => hna (Or.inl (htouch b (Or.inr hmb))),
        id, fun e => hna (Or.inr (Or.inr (Or.inl e))), fun _ => rfl⟩) (fun b _ _ h => h.elim)
  have SP : StackPostPreserved m m1 (fun _ => False) := heff.to_stackPostPreserved_lib hlib rfl
    (fun b blk hb hk => ⟨fun ht => (by
      obtain ⟨blk', h1, h2, _⟩ := hinv.owned_heap b (htouch b (Or.inl ht))
      rw [hb] at h1; cases h1; rw [hk] at h2; cases h2), fun hmb => (by
      obtain ⟨blk', h1, h2, _⟩ := hinv.owned_heap b (htouch b (Or.inr hmb))
      rw [hb] at h1; cases h1; rw [hk] at h2; cases h2)⟩)
  have NHL : NoHeapLeak m m1 (fun b => b ∈ gw.ownedList) := OSLocalEffect.to_noHeapLeak heff (fun b h => h.elim)
  refine ⟨⟨hlib1, rfl, rfl, rfl, rfl, hinv1, hmode1, hfresh, fun b hb hn => absurd hb hn, hsv1, fun b hb => Or.inl hb,
    FR, SP, NHL, hms1⟩, mr, mb, ?_, fun b hb => ?_⟩
  · exact gzw_osEff_congr (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩)
      (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩) heff
  · exact Or.inl (htouch b hb)

end Zlib.Proof
