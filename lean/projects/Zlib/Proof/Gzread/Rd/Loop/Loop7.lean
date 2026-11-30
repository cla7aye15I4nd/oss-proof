import Zlib.Proof.Gzread.Rd.Loop.Loop6

/-! # `gz_read` loop: the invariant holds at the loop entry (`Zlib.Proof.GzreadRdLoop7`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_slotOK_alloc {tags : TypeEnv} {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid) {base : UInt64}
    {init : Nat → MemByte}
    (hsz : max 1 (sizeofTy tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy tags (.int .u32)))
    (hba : base.toNat % max 1 (alignofTy tags (.int .u32)) = 0) :
    GzrdSlotOK (allocAt m bid hle (max 1 (sizeofTy tags (.int .u32))) (max 1 (alignofTy tags (.int .u32)))
      .rw .stack base init hsz hal hba) bid := by
  refine ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl, rfl, ?_, ?_⟩
  · simp only [alignofTy_int] at hba
    simp [Mem.isAligned]
    refine ⟨by decide, ?_⟩
    have h4 : max 1 IntKind.u32.align = IntKind.u32.align := by decide
    rw [h4] at hba; exact hba
  · simp [Mem.inBounds]
    exact Nat.le_max_right _ _

/-- The loop invariant at the loop entry. -/
theorem gzrd_readCore_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {bufPtr : Val} {len : BitVec 64}
    {bid : BlockId} (hle : m.nextBlock ≤ bid) {base : UInt64}
    (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
    (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32)))
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    (hpre : GzReadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
    (hst : GzReadStepPre prog gEnv m0 os0 m os gw) (hne : len ≠ 0)
    (I : GzrdSkipInv prog gEnv m0 os0
      (allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
        .rw .stack base (fun _ => .undef) hsz hal hba) os gw m2 os2 gw2)
    (hskip0 : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0) :
    ∃ bb boff, bufPtr = .ptr bb boff ∧
      GzrdReadLoopCore prog gEnv m0 os0
        { regs := gzrdReadRegs gw.gzBid bufPtr len (.int .u64 0) (.int .i32 0), stack := [("n", bid, .int .u32)],
          mem := m2, os := os2 }
        { regs := gzrdReadRegs gw.gzBid bufPtr len (.int .u64 0) (.int .i32 0), stack := [("n", bid, .int .u32)],
          mem := m2, os := os2 } := by
  obtain ⟨gwP, bufP, lenP, hargs, hstP, hw, hdj⟩ := hpre
  have he := hargs
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at he
  obtain ⟨hg, rfl, hl⟩ := he
  cases hl
  have e := GzStateInvBase.gzr_witness_unique hstP.2.1 hst.2.1 hg.symm hstP.2.2.1
  subst e
  have hlen : 0 < len.toNat := by
    rcases Nat.eq_zero_or_pos len.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hne
    · exact h0
  rcases hw with h0 | ⟨bb, boff, blk, rfl, hb, hperm, hin⟩
  · exact absurd h0 (Nat.pos_iff_ne_zero.mp hlen)
  refine ⟨bb, boff, rfl, ?_⟩
  have hslot := gzrd_slot (init := fun _ => .undef) hle hsz hal hba
  have hbid : bb ≠ bid := fun he => by subst he; rw [m.fresh bb hle] at hb; cases hb
  have hbA : (allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
      .rw .stack base (fun _ => .undef) hsz hal hba).blocks bb = m.blocks bb :=
    hslot.agree bb (fun h => hbid (List.mem_singleton.mp h))
  have hd : ¬ (bb ∈ gwP.ownedList ∨ bb = os.errnoBlk ∨ os.strerrorBlk = some bb) := hdj bb rfl
  have F := I.2.1
  have hb2 := gzrd_block_eq_of_step F hd (fun h => h) (by rw [hbA, hb]; rfl)
  have hgz2 : gw2.gzBid = gwP.gzBid := F.1.2.2.1
  have hnew := F.1.2.2.2.2.2.2.2.1
  have hstr2 := F.1.2.2.2.2.2.2.2.2.2.1
  have hspp := F.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hsA := gzrd_slotOK_alloc (tags := prog.tags) (init := fun _ => .undef) hle hsz hal hba
  obtain ⟨sblk, hsb, hsr, hsk, hsal, hsin⟩ := hsA
  have hs2 : GzrdSlotOK m2 bid := ⟨sblk, (hspp.2 bid sblk hsb hsk).1 id, hsr, hsk, hsal, hsin⟩
  have hSA : ((allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
      .rw .stack base (fun _ => .undef) hsz hal hba).blocks bb).isSome = true := by rw [hbA, hb]; rfl
  have hd2 : ¬ (bb ∈ gw2.ownedList ∨ bb = os2.errnoBlk ∨ os2.strerrorBlk = some bb ∨ bb = bid) := by
    rintro (h | h | h | h)
    · by_cases h0 : bb ∈ gwP.ownedList
      · exact hd (Or.inl h0)
      · have := hnew bb h h0; rw [Option.isNone_iff_eq_none] at this; rw [this] at hSA; cases hSA
    · exact hd (Or.inr (Or.inl (h.trans F.1.2.1)))
    · rcases hstr2 bb h with h1 | h1
      · exact hd (Or.inr (Or.inr h1))
      · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hSA; cases hSA
    · exact hbid h
  refine ⟨gw2, bb, boff, len, bid, by dsimp only; rw [hgz2], rfl, I.1, gw2, 0, len, boff, by dsimp only; rw [hgz2]; exact rfl, rfl, I.1,
    gzrd_frozenStepPost_reflX I.1, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, fun h => Or.inl h, by simp, hlen,
    by simp, Or.inl rfl, PreservesOutsideRange.refl _ _ _ _, ⟨bb, boff, blk, rfl, by rw [hb2, hbA]; exact hb, hperm, hin⟩,
    hd2, hs2, by rw [hgz2]; exact hskip0⟩

end Zlib.Proof.GzreadRd
