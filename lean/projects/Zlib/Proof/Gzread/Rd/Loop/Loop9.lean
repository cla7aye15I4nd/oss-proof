import Zlib.Proof.Gzread.Rd.Loop.Loop8
import Zlib.Proof.Gzread.Load.VC5

/-! # `gz_read` loop: the loop-head facts survive writes to the stack slot `n` (`Zlib.Proof.GzreadRdLoop9`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_ne_of_stack {m : Mem} {b bid : BlockId} {blk sblk : Block} (hb : m.blocks b = some blk)
    (hs : m.blocks bid = some sblk) (hsk : sblk.kind = .stack) (hk : blk.kind ≠ .stack) : b ≠ bid := by
  rintro rfl; rw [hb] at hs; cases hs; exact hk hsk

/-- `GzReadStepPre` is not affected by a write to a stack block outside the library state. -/
theorem gzrd_stepPre_slotMut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m' : Mem} {os : OSState} {gw : GzWitness} {bid : BlockId} {lo hi : Nat} {sblk : Block}
    (hpre : GzReadStepPre prog gEnv m0 os0 m1 os gw) (hm0 : (m0.blocks bid).isNone = true)
    (hsb : m1.blocks bid = some sblk) (hsk : sblk.kind = .stack) (hmut : MemMutRange m1 m' bid lo hi) :
    GzReadStepPre prog gEnv m0 os0 m' os gw := by
  obtain ⟨hlib, hinv, hmode, hfresh, hsv, hms⟩ := hpre
  have hblk : ∀ b, b ≠ bid → m'.blocks b = m1.blocks b := hmut.2.1
  have hown : ∀ b ∈ gw.ownedList, m'.blocks b = m1.blocks b := fun b hb => by
    obtain ⟨blk, h1, h2, _⟩ := hinv.owned_heap b hb
    exact hblk b (gzrd_ne_of_stack h1 hsb hsk (by rw [h2]; decide))
  obtain ⟨eblk, heb, hes, hea, hep, hek⟩ := hlib.2.2.errnoValid
  have hne_err : os.errnoBlk ≠ bid := gzrd_ne_of_stack heb hsb hsk (by rw [hek]; decide)
  have hgz := hown gw.gzBid (by simp [GzWitness.ownedList])
  refine ⟨?_, GzStateInvBase.congr_blocks hown (fun b blk h1 h2 _ => hblk b (gzrd_ne_of_stack h1 hsb hsk
      (by rw [h2]; decide))) hinv, by rw [readIntField?_congr_block prog.tags hgz]; exact hmode, hfresh, ?_,
    hms.congr_block hgz rfl⟩
  · refine LibGlobalsOk.of_framePreserved hlib (modSet := fun b => b = bid)
      ⟨fun b _ hna => hblk b hna, fun b blk hn hs hna => by rw [hblk b hna, hn] at hs; cases hs⟩
      (fun b hb _ he => by subst he; rw [Option.isNone_iff_eq_none] at hm0; rw [hm0] at hb; cases hb) rfl
      ⟨eblk, (hblk _ hne_err).trans heb, hes, hea, hep, hek⟩
  · intro b hb
    obtain ⟨h1, h2, h3, blk, hb1, hk, hp⟩ := hsv b hb
    exact ⟨h1, h2, h3, blk, (hblk b (gzrd_ne_of_stack hb1 hsb hsk (by rw [hk]; decide))).trans hb1, hk, hp⟩

end Zlib.Proof.GzreadRd
