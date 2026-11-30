import Zlib.Proof.Gzread.Rd.Loop.Loop10

/-! # `gz_read` loop: `GzrdReadHead` survives writes to the slot `n` (`Zlib.Proof.GzreadRdLoop11`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_slotOK_mut {m1 m' : Mem} {bid : BlockId} {lo hi : Nat} (hs : GzrdSlotOK m1 bid)
    (hmut : MemMutRange m1 m' bid lo hi) : GzrdSlotOK m' bid := by
  obtain ⟨blk, hb, hrw, hk, hal, hin⟩ := hs
  obtain ⟨blk', hb', hmeta, _⟩ := hmut.2.2 blk hb
  obtain ⟨hsz, hal', hp, hkd, hba⟩ := hmeta
  refine ⟨blk', hb', hp.trans hrw, hkd.trans hk, ?_, ?_⟩
  · unfold Mem.isAligned at hal ⊢; rw [hba]; exact hal
  · unfold Mem.inBounds at hin ⊢; rw [hsz]; exact hin

theorem gzrd_head_slotMut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {bb : BlockId} {boff : Int64} {len0 : BitVec 64} {bid : BlockId} {m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {got len : BitVec 64} {boffC : Int64} {m' : Mem} {lo hi : Nat}
    (hH : GzrdReadHead prog gEnv m0 os0 bb boff len0 bid m2 os2 gw2 m1 os1 gw1 got len boffC)
    (hm0 : (m0.blocks bid).isNone = true) (hmut : MemMutRange m1 m' bid lo hi) :
    GzrdReadHead prog gEnv m0 os0 bb boff len0 bid m2 os2 gw2 m' os1 gw1 got len boffC := by
  obtain ⟨S, F, B1, B2, T, hsum, hlen, hoff, hrd, hpor, hwr, hdj, hslot, hskip⟩ := hH
  obtain ⟨sblk, hsb, _, hsk, _⟩ := id hslot
  have hblk : ∀ b, b ≠ bid → m'.blocks b = m1.blocks b := hmut.2.1
  have hbb : m'.blocks bb = m1.blocks bb := hblk bb (fun h => hdj (Or.inr (Or.inr (Or.inr h))))
  have hown : ∀ b ∈ gw1.ownedList, m'.blocks b = m1.blocks b := fun b hb => by
    obtain ⟨blk, h1, h2, _⟩ := S.2.1.owned_heap b hb
    exact hblk b (gzrd_ne_of_stack h1 hsb hsk (by rw [h2]; decide))
  have hgz := hown gw1.gzBid (by simp [GzWitness.ownedList])
  refine ⟨gzrd_stepPre_slotMut S hm0 hsb hsk hmut, gzrd_frozenStep_slotMut F (Or.inr rfl) hm0 hsb hsk hmut,
    B1, B2, fun hi => ?_, hsum, hlen, hoff, ?_, PreservesOutsideRange.congr_block rfl hbb hpor, ?_, hdj,
    gzrd_slotOK_mut hslot hmut, by rw [readIntField?_congr_block prog.tags hgz]; exact hskip⟩
  · rcases T hi with h | h
    · exact Or.inl (GzStateInvBase.congr_blocks hown (fun b blk h1 h2 _ => hblk b (gzrd_ne_of_stack h1 hsb hsk
        (by rw [h2]; decide))) h)
    · exact Or.inr (by rw [readIntField?_congr_block prog.tags hgz]; exact h)
  · rcases hrd with h | h
    · exact Or.inl h
    · exact Or.inr (Readable.congr_block hbb h)
  · obtain ⟨b, off, blk, hp, hb, hperm, hin⟩ := hwr
    cases hp
    exact ⟨bb, boffC, blk, rfl, hbb.trans hb, hperm, hin⟩

end Zlib.Proof.GzreadRd
