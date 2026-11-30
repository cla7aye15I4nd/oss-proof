import Zlib.Proof.Gzread.Load.Post9

/-! # `gz_load` exit posts: prologue+loop footprint and the normal exit (`Zlib.Proof.GzreadLoadPost10`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzLoadMrD (gz bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64) :
    List (BlockId × Nat × Nat) :=
  [(gz, 76, 80), (hb, hoff.toInt.toNat, hoff.toInt.toNat + 4), (bb, bo, bo + len.toNat)]

namespace GzLoadPreW
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} {gw : GzWitness}
  {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64}

theorem gz_ne_err (W : GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff) : gw.gzBid ≠ os.errnoBlk := by
  rw [W.step.1.2.2.errnoBlkEq]; exact (W.step.2.2.2.1 _ (by simp [GzWitness.ownedList])).2

theorem bb_ne_gz (W : GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff) : bb ≠ gw.gzBid :=
  fun he => W.disj bb rfl (Or.inl he)

theorem hb_ne_bb (W : GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff) : hb ≠ bb :=
  fun he => W.disj2 bb rfl he.symm

theorem bb_ne_err (W : GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff) : bb ≠ os.errnoBlk :=
  fun he => W.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))

/-- The prologue stores as a footprint. -/
theorem prologue {m1 m2 m3 : Mem} (W : GzLoadPreW prog gEnv m0 os0 m os gw bb bo len hb hoff)
    (hw1 : Sem.writeVal m gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) (.int .i32 0) = some m1)
    (hw2 : Sem.writeVal m1 os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m2)
    (hw3 : Sem.writeVal m2 hb hoff (.int .u32) (.int .u32 0) = some m3) :
    OSLocalEffect m m3 os os (gzLoadMrD gw.gzBid bb bo len hb hoff) (fun _ => False) (fun _ => False) (fun _ => False) ∧
    Sem.readVal prog.tags m3 gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) = some (.int .i32 0) ∧
    m3.blocks bb = m.blocks bb := by
  obtain ⟨gblk, hgb, _⟩ := W.step.2.1.2.1
  have herrEq := W.step.1.2.2.errnoBlkEq
  rw [← herrEq] at hw2
  have hge := W.gz_ne_err
  obtain ⟨gblk1, hgb1, _⟩ := blocks_meta_of_writeVal hw1 hgb
  obtain ⟨gblk2, hgb2, _⟩ := blocks_meta_of_writeVal hw2 hgb1
  obtain ⟨_, _, hblk2, hp2, hhb2, _⟩ := TypedCell.of_writeVal hw2 (TypedCell.of_writeVal hw1 W.cell)
  cases hp2
  have hmut1 := memMutRange_of_writeVal_int hgb hw1
  have hmut3 := memMutRange_of_writeVal_int hhb2 hw3
  have e1 := OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr m os (gzLoadMrD gw.gzBid bb bo len hb hoff)) hmut1
    (by simp [hgb]) (.head _) (by decide) (by decide)
  have e2 := OSLocalEffect.trans_clean (a' := fun _ => False) e1 (OSLocalEffect.of_writeVal_errno hw2) (fun _ _ hf => hf)
    (fun _ h => h.elim id id)
  have e3 := OSLocalEffect.step_range_mem e2 hmut3 (by simp [hhb2]) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨e3, ?_, ?_⟩
  · have r1 := readVal_writeVal_same_int prog.tags hgb hw1
    have r2 : Sem.readVal prog.tags m2 gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) =
        Sem.readVal prog.tags m1 gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) :=
      readVal_congr_block_gz prog.tags (writeVal_blocks_ne hw2 hge)
    have r3 : Sem.readVal prog.tags m3 gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) =
        Sem.readVal prog.tags m2 gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) := by
      by_cases hhg : hb = gw.gzBid
      · subst hhg
        have h0 := W.hgzhb rfl; subst h0
        exact readVal_eq_of_memMutRange (tags := prog.tags) (os := os) (memMutRange_of_writeVal_int hgb2 hw3) hgb2 hge
          (by decide) (Or.inl (by decide))
      · exact readVal_congr_block_gz prog.tags (writeVal_blocks_ne hw3 (Ne.symm hhg))
    exact r3.trans (r2.trans r1)
  · rw [writeVal_blocks_ne hw3 (Ne.symm W.hb_ne_bb), writeVal_blocks_ne hw2 W.bb_ne_err,
      writeVal_blocks_ne hw1 W.bb_ne_gz]

end GzLoadPreW

end Zlib.Proof
