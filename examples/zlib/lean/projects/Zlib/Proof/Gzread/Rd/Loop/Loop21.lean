import Zlib.Proof.Gzread.Rd.Loop.Loop20
import Zlib.Proof.Gzread.Fetch.Post

/-! # `gz_read` loop: the loop-head facts through a `GZ_READ` step without extra blocks, and the exit
facts from the head facts (`Zlib.Proof.GzreadRdLoop21`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The user block and the slot survive a step without extra blocks. -/
theorem gzrd_step_keep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m3 : Mem} {os1 os3 : OSState} {gw1 gw3 : GzWitness} {bb bid : BlockId}
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m3 os3 gw3)
    (hd : ¬ (bb ∈ gw1.ownedList ∨ bb = os1.errnoBlk ∨ os1.strerrorBlk = some bb ∨ bb = bid))
    (hbS : (m1.blocks bb).isSome = true) (hslot : GzrdSlotOK m1 bid) :
    m3.blocks bb = m1.blocks bb ∧ m3.blocks bid = m1.blocks bid ∧
    ¬ (bb ∈ gw3.ownedList ∨ bb = os3.errnoBlk ∨ os3.strerrorBlk = some bb ∨ bb = bid) ∧ GzrdSlotOK m3 bid := by
  have heq : m3.blocks bb = m1.blocks bb :=
    gzrd_block_eq_of_step F (fun h => hd (h.elim Or.inl (fun h => Or.inr (h.elim Or.inl
      (fun h => Or.inr (Or.inl h)))))) id hbS
  obtain ⟨sblk, hsb, hrw, hsk, hal, hin⟩ := hslot
  have hseq : m3.blocks bid = some sblk := ((F.1.2.2.2.2.2.2.2.2.2.2.2.1).2 bid sblk hsb hsk).1 id
  refine ⟨heq, hseq.trans hsb.symm, fun hc => ?_, ⟨sblk, hseq, hrw, hsk, hal, hin⟩⟩
  rcases hc with h | h | h | h
  · by_cases h1 : bb ∈ gw1.ownedList
    · exact hd (Or.inl h1)
    · have := F.1.2.2.2.2.2.2.2.1 bb h h1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hbS; cases hbS
  · exact hd (Or.inr (Or.inl (h.trans F.1.2.1)))
  · rcases F.1.2.2.2.2.2.2.2.2.2.1 bb h with h1 | h1
    · exact hd (Or.inr (Or.inr (Or.inl h1)))
    · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hbS; cases hbS
  · exact hd (Or.inr (Or.inr (Or.inr h)))

theorem gzrd_head_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {bb : BlockId} {boff : Int64}
    {len0 : BitVec 64} {bid : BlockId} {m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {got len : BitVec 64} {boffC : Int64}
    {m3 : Mem} {os3 : OSState} {gw3 : GzWitness}
    (hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true)
    (H : GzrdReadHead prog gEnv m0 os0 bb boff len0 bid m2 os2 gw2 m1 os1 gw1 got len boffC)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m3 os3 gw3)
    (hst3 : GzReadStepPre prog gEnv m0 os0 m3 os3 gw3)
    (hb1 : ∀ rb, os1.readBudget = some rb → ∃ rb', os3.readBudget = some rb' ∧ rb' ≤ rb)
    (hb2 : os1.readBudget.isSome = true → os3.readBudget.isSome = true)
    (hrel : GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m3 gw3 ∨
      readIntField? prog.tags m3 (.ptr gw3.gzBid 0) "gzFile_s" "pos" = some (2 ^ 63 - 1))
    (hsk3 : readIntField? prog.tags m3 (.ptr gw3.gzBid 0) "gz_state" "skip" = some 0) :
    GzrdReadHead prog gEnv m0 os0 bb boff len0 bid m2 os2 gw2 m3 os3 gw3 got len boffC := by
  obtain ⟨_, F1, b1, b2, _, hsum, hlen, hoff, hrd, hpres, hwr, hd, hslot, _⟩ := H
  have hbS : (m1.blocks bb).isSome = true := by
    obtain ⟨b', o', blk, hp, hb, _⟩ := hwr; cases hp; rw [hb]; rfl
  obtain ⟨heq, _, hd3, hslot3⟩ := gzrd_step_keep F hd hbS hslot
  refine ⟨hst3, gzrd_frozenStep_mono (fun b h => h.elim id False.elim) (gzrd_frozenStep_trans hown2 F1 F),
    fun rb h => ?_, fun h => hb2 (b2 h), hrel, hsum, hlen, hoff, ?_,
    hpres.trans (PreservesOutsideRange.congr_block rfl heq (PreservesOutsideRange.refl m1 bb boff _)),
    ?_, hd3, hslot3, hsk3⟩
  · obtain ⟨rb', h1, hle⟩ := b1 rb h
    obtain ⟨rb'', h2, hle'⟩ := hb1 rb' h1
    exact ⟨rb'', h2, Nat.le_trans hle' hle⟩
  · rcases hrd with h0 | hr
    · exact Or.inl h0
    · exact Or.inr (Readable.congr_block heq hr)
  · obtain ⟨b', o', blk, hp, hb, hrw, hin⟩ := hwr
    cases hp
    exact ⟨bb, boffC, blk, rfl, heq.trans hb, hrw, hin⟩

/-- With `x.have = 0` the tight bound holds at a loop head. -/
theorem gzrd_tight_of_have0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m2 : Mem} {gw2 : GzWitness}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    (hst : GzReadStepPre prog gEnv m0 os0 m1 os1 gw1)
    (hrel : GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m1 gw1 ∨
      readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some (2 ^ 63 - 1))
    (hh : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0) :
    GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m1 gw1 := fun h2 =>
  (hrel h2).elim id fun hp => Zlib.Proof.Gzread.gzr_inv_tight_of_bound hst.2.1 hp hh (by omega)

theorem gzrd_exit_of_head {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {bb : BlockId} {boff : Int64}
    {len0 : BitVec 64} {bid : BlockId} {m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {got len : BitVec 64} {boffC : Int64}
    (H : GzrdReadHead prog gEnv m0 os0 bb boff len0 bid m2 os2 gw2 m1 os1 gw1 got len boffC)
    (ht : GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m1 gw1) :
    GzrdReadExitFacts prog gEnv m0 os0 bb boff len0 bid m2 os2 gw2 m1 os1 gw1 got len boffC :=
  let ⟨a1, a2, a3, a4, _, a6, _, a8, a9, a10, a11, a12, a13, a14⟩ := H
  ⟨a1, a2, a3, a4, ht, a6, a8, a9, a10, a12, a13, by
    obtain ⟨b', o', blk, hp, hb, _⟩ := a11; cases hp; rw [hb]; rfl, GzrdSkipHaveOK.of_skip0 a14⟩

theorem gzrd_exit_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {bb : BlockId} {boff : Int64}
    {len0 : BitVec 64} {bid : BlockId} {m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {got len : BitVec 64} {boffC : Int64}
    {m3 : Mem} {os3 : OSState} {gw3 : GzWitness}
    (hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true)
    (H : GzrdReadExitFacts prog gEnv m0 os0 bb boff len0 bid m2 os2 gw2 m1 os1 gw1 got len boffC)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m3 os3 gw3)
    (hst3 : GzReadStepPre prog gEnv m0 os0 m3 os3 gw3)
    (hb1 : ∀ rb, os1.readBudget = some rb → ∃ rb', os3.readBudget = some rb' ∧ rb' ≤ rb)
    (hb2 : os1.readBudget.isSome = true → os3.readBudget.isSome = true)
    (hT : GzStateInv prog.tags gEnv m1 gw1 → GzStateInv prog.tags gEnv m3 gw3)
    (hsk3 : readIntField? prog.tags m3 (.ptr gw3.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip")
    (hhv3 : readNatField? prog.tags m3 (.ptr gw3.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have") :
    GzrdReadExitFacts prog gEnv m0 os0 bb boff len0 bid m2 os2 gw2 m3 os3 gw3 got len boffC := by
  obtain ⟨_, F1, b1, b2, ht, hsum, hoff, hrd, hpres, hd, hslot, hbS, hSH⟩ := H
  obtain ⟨heq, _, hd3, hslot3⟩ := gzrd_step_keep F hd hbS hslot
  refine ⟨hst3, gzrd_frozenStep_mono (fun b h => h.elim id False.elim) (gzrd_frozenStep_trans hown2 F1 F),
    fun rb h => ?_, fun h => hb2 (b2 h), fun hi => hT (ht hi), hsum, hoff, ?_,
    hpres.trans (PreservesOutsideRange.congr_block rfl heq (PreservesOutsideRange.refl m1 bb boff _)),
    hd3, hslot3, by rw [heq]; exact hbS,
    fun s hv h1 h2 hne => hSH s hv (hsk3 ▸ h1) (hhv3 ▸ h2) hne⟩
  · obtain ⟨rb', h1, hle⟩ := b1 rb h
    obtain ⟨rb'', h2, hle'⟩ := hb1 rb' h1
    exact ⟨rb'', h2, Nat.le_trans hle' hle⟩
  · rcases hrd with h0 | hr
    · exact Or.inl h0
    · exact Or.inr (Readable.congr_block heq hr)

end Zlib.Proof.GzreadRd
