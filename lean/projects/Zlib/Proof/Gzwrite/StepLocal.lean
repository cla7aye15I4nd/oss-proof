import Zlib.Proof.Gzwrite.InvTransfer

/-! # `GZ_WRITE` step posts of local updates (`Zlib.Proof.GzwriteStepLocal`)

A footprint effect on owned blocks (stores into `gz_state`, a `memset` of the `in` buffer) with the invariant
re-established at the end is a frozen step post; the identity step is one. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_frozenStep_local {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {c c' : Bool}
    {m m1 : Mem} {os : OSState} {gw : GzWitness}
    (hpre : GzWriteStepPreCore c prog gEnv m0 os0 m os gw)
    {mr : List (BlockId × Nat × Nat)}
    (heff : OSLocalEffect m m1 os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (htouch : ∀ b, TouchesBlock mr b → b ∈ gw.ownedList)
    (hinv1 : GzStateInvBase true true c' prog.tags gEnv m1 gw)
    (hmode1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hms1 : GzStrmMsgSafe prog.tags m1 os gw.gzBid) :
    FrozenGzWriteStepPostCore c' prog gEnv m0 os0 m os gw m1 os gw := by
  obtain ⟨hlib, hinv, _, hfresh, hsv, _⟩ := hpre
  have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os := OSLocalEffect.to_libGlobalsOk hlib heff
    (fun b hm0 _ => ⟨fun ht => (by
        have := (hfresh _ (htouch b ht)).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0),
      id, id, fun _ => rfl⟩) (fun _ => rfl)
  have hsv1 : OsStrerrorValid m0 m1 os (fun b => b ∈ gw.ownedList) := fun b hb => by
    obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hsv b hb
    exact ⟨h1, h2, h3, blk, (heff.2.2.2.2.1 b (by rw [hblk]; rfl) (fun ht => h1 (htouch b ht)) id id h3
      (fun _ => rfl)).trans hblk, hk, hp⟩
  have FR : FramePreserved m m1 (fun b =>
      b ∈ gw.ownedList ∨ b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os.strerrorBlk = some b) :=
    OSLocalEffect.to_framePreserved heff
      (fun b _ hna => ⟨fun ht => hna (Or.inl (htouch b ht)), id, id, fun e => hna (Or.inr (Or.inr (Or.inl e))),
        fun _ => rfl⟩) (fun b _ _ h => h.elim)
  have SP : StackPostPreserved m m1 (fun _ => False) := heff.to_stackPostPreserved_lib hlib rfl
    (fun b blk hb hk => ⟨fun ht => (by
      obtain ⟨blk', h1, h2, _⟩ := hinv.owned_heap b (htouch b ht)
      rw [hb] at h1; cases h1; rw [hk] at h2; cases h2), id⟩)
  have NHL : NoHeapLeak m m1 (fun b => b ∈ gw.ownedList) := OSLocalEffect.to_noHeapLeak heff (fun b h => h.elim)
  refine ⟨⟨hlib1, rfl, rfl, rfl, rfl, hinv1, hmode1, hfresh, fun b hb hn => absurd hb hn, hsv1, fun b hb => Or.inl hb,
    FR, SP, NHL, hms1⟩, mr, fun _ => False, ?_, fun b hb => ?_⟩
  · exact gzw_osEff_congr (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩)
      (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 h1).elim⟩) heff
  · rcases hb with ht | h
    · exact Or.inl (htouch b ht)
    · exact h.elim

theorem gzw_frozenStep_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {c : Bool}
    {m : Mem} {os : OSState} {gw : GzWitness} (hpre : GzWriteStepPreCore c prog gEnv m0 os0 m os gw) :
    FrozenGzWriteStepPostCore c prog gEnv m0 os0 m os gw m os gw :=
  gzw_frozenStep_local hpre (OSLocalEffect.refl m os) (fun _ ⟨_, hr, _⟩ => by cases hr) hpre.2.1 hpre.2.2.1
    hpre.2.2.2.2.2

end Zlib.Proof
