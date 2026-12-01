import Libpsl.Proof.LookupInner

/-! The local integer at the end of a key is read only on the branch that initializes it. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Libpsl.Spec Libpsl.Lookup

def endKeyBlock : AnnStmt :=
  .block [.stackDecl {name := "return_value", ty := .int .i32},
    .ifStmt grvCall (.returnStmt (some (.var "return_value"))) none,
    .ifStmt (.var "did_consume") (.returnStmt (some negOne)) none, .continueStmt]

theorem end_key {prog : Prog} {bt : BlockId} {baseEnv : Env} (hP : ProgFacts prog bt)
    (hno : ∀ name, name ∈ lookupFunctionNames → baseEnv.lookup name = none)
    {specs : SpecEnv prog strictPointerConfig libcExt} (hS : LkSpecs specs bt)
    (V : LkVars) (dc : BitVec IntKind.i32.bits) {m0 m : Mem} {os : OSState} {p o j : Nat} {mb : Val}
    (hsk : V.Stacked m) (hf0 : Frame m0 m V.cells) (st : V.State bt m p o j mb) (k : ContPost)
    (hcontinue : ∀ m', MemUnchanged m m' → dc = 0 →
      k.onContinue {regs := V.bregs dc, stack := V.stk, mem := m', os := os})
    (hret : ∀ r m', V.RetOK m0 m' → k.onReturn (.int .i32 r) m' os) :
    vcStmtGen true prog strictPointerConfig specs.toContracts baseEnv (.int .i32) k
      {regs := V.bregs dc, stack := V.stk, mem := m, os := os} endKeyBlock := by
  rw [endKeyBlock, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk]
  vc_unfold
  simp only [sizeofTy_int, alignofTy_int]
  refine ⟨by decide, by decide, rfl, fun rb hle base hba => ?_⟩
  let ma := allocAt m rb hle 4 4 .rw .stack base (fun _ => .undef) (by decide) (by decide) hba
  have hb := allocAt_blocks_eq m rb hle 4 4 .rw .stack base (fun _ => .undef) (by decide) (by decide) hba
  have he : ∀ b, b ≠ rb → ma.blocks b = m.blocks b := fun _ h => allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ h
  have hnone := m.fresh _ hle
  have hold : ∀ b, (m.blocks b).isSome → b ≠ rb := by
    intro b h e
    subst b
    rw [hnone] at h
    cases h
  have st1 : V.State bt ma p o j mb := st.of_blocks (fun b h => he b (hold b h))
  have hc : ICell ma rb := by
    refine ⟨_, hb, rfl, ?_, ?_⟩
    · rw [inBounds_iff]
      exact ⟨by decide, Nat.le_refl 4⟩
    · rw [isAligned_iff]
      exact ⟨by decide, by decide, hba⟩
  apply grv_call hP hno hS V dc st1 hc
  intro rv m2 hp
  obtain ⟨r, rfl, hq⟩ := hp
  obtain ⟨hf, hcell, hval⟩ := hq _ _ _ _ rfl
  obtain ⟨blk, hb2, hmeta⟩ := hf.2.2 rb (by simp) _ hb
  have hk2 : blk.kind = .stack := hmeta.2.2.2.1
  let cleared := m2.freeStack [rb]
  have clean : MemUnchanged m cleared := by
    refine ⟨Nat.le_trans (show m.nextBlock ≤ ma.nextBlock from Nat.le_succ_of_le hle) hf.1, fun b => ?_⟩
    by_cases e : b = rb
    · subst b
      exact (freeStack_blocks_mem_stack _ _ (by simp) hb2 hk2).trans hnone.symm
    · exact (freeStack_blocks_not_mem _ _ (by simpa using e)).trans
        ((hf.2.1 _ (by simpa using e)).trans (he _ e))
  have htotal := hf0.trans (Frame.of_memUnchanged V.cells clean)
  have ret : V.RetOK m0 (m2.freeStack (rb :: V.stk.map (·.2.1))) := by
    rw [show rb :: V.stk.map (·.2.1) = [rb] ++ V.stk.map (·.2.1) from rfl, ← freeStack_append]
    exact retOK_walk (hsk.of_frame (Frame.of_memUnchanged _ clean)) htotal
  rw [vcBranch_int]
  refine ⟨fun hn => ?_, fun hz => ?_⟩
  · obtain ⟨v, hv⟩ := hval hn
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_var_mk]
    simp only [LkVars.bregs, LkVars.regs, LkVars.stk]
    iterate 4 vc_unfold
    rw [hv prog.tags]
    vc_unfold
    exact ⟨⟨_, hb2⟩, hret _ _ ret⟩
  ·
    simp only [LkVars.bregs, LkVars.regs, LkVars.stk]
    iterate 4 vc_unfold
    refine ⟨fun _ => ?_, fun hdc => ?_⟩
    · simp only [negOne]
      vc_unfold
      exact ⟨by decide, hret _ _ ret⟩
    · exact hcontinue _ clean (by simpa using hdc)

end Libpsl.Proof
