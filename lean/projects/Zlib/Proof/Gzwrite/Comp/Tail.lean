import Zlib.Proof.Gzwrite.Comp.Loop

/-! # `gz_comp`, segment 7: `if (flush == Z_FINISH) state->reset = 1; return 0;`
(`Zlib.Proof.GzwriteCompTail`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzComp_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush : BitVec 32} {m : Mem} {os : OSState}
    {put hv writ ret : Val}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty)
    (Hfin : flush = 4 → ∀ m2, MemMutRange m m2 gz 104 108 →
      readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "reset" = some 1 → K.onReturn (.int .i32 0) m2 os)
    (Hnf : flush ≠ 4 → K.onReturn (.int .i32 0) m os) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzCompRegsV gz flush put hv writ ret, stack := [], mem := m, os := os } ((gzCompBodyList cfg).drop 8) := by
  unfold gzCompBodyList
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_eq (a := (flush : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits 4) ?_
  have hret : ∀ m' os', K.onReturn (.int .i32 0) m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzCompRegsV gz flush put hv writ ret, stack := [], mem := m', os := os' }
        [AnnStmt.returnStmt (some (CExpr.lit 0))] := by
    intro m' os' H
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_int rfl ?_
    dsimp only [SymState.exitFn, freeStack_nil]
    exact H
  by_cases hf : flush = 4
  · subst hf
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
      (by gz_schema_field_tac : gzStateSchema.field? "reset" = some _) (by decide) ?_
    rw [vcExprR_lit_mk]
    refine gzState_vc_write hsat (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "reset" = some _)).1
      rfl rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_int rfl ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩
    have hr2 : readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "reset" = some 1 :=
      hsat2.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
    exact hret m2 os (Hfin rfl m2 hmut2 hr2)
  · have hne : decide (flush.toInt = (BitVec.ofInt 32 4).toInt) = false := by
      simp only [decide_eq_false_iff_not]; intro he; exact hf (BitVec.eq_of_toInt_eq he)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact vcBranch_int_eq_zero rfl (hret m os (Hnf hf))

end Zlib.Proof
