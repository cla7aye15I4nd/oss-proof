import Zlib.Proof.Gzread.Pub.Close.R4

/-! # `gzclose_r` tail VC, `err` and `gz_error` (`Zlib.Proof.GzreadPubCloseR5`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `gz_error(state, Z_OK, NULL);` -/
theorem gzrp_cr_errOk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    {k : ContPost} {gz : BlockId} {e r : Val} {s2 : AnnStmt} {rest : List AnnStmt} {m : Mem} {os : OSState}
    (hpre : GzErrorCorePre prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0, .null])
    (H : ∀ rv m' os', GzErrorCorePost prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0, .null] rv m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzrpCRRegs gz e r, stack := [], mem := m', os := os' } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpCRRegs gz e r, stack := [], mem := m, os := os }
      (AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0]) :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]; rw [hlu_e]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpCRRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  erw [coerceCallArgs_gz_error_ok_null h userExt gz]
  dsimp only
  rw [(gz_errorCoreSpec h userExt).pre_eq, (gz_errorCoreSpec h userExt).post_eq]
  exact ⟨hpre, fun rv m' os' hpo => H rv m' os' hpo⟩

/-- The value stored in `err`. -/
def gzrpErrVal (ev : BitVec 32) : BitVec 32 := if ev.toInt = -5 then BitVec.ofInt 32 (-5) else 0

/-- `err = state->err == Z_BUF_ERROR ? Z_BUF_ERROR : Z_OK;` -/
theorem gzrp_cr_err {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {e r : Val} {vals : FieldVals} {ev : BitVec 32} {s2 : AnnStmt} {rest : List AnnStmt}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hv : vals "err" = some (.int .i32 ev))
    (H : vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzrpCRRegs gz (.int .i32 (gzrpErrVal ev)) r, stack := [], mem := m, os := os } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpCRRegs gz e r, stack := [], mem := m, os := os }
      (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "err")
          ((CExpr.binary BinOp.eq ((CExpr.var "state").arrow "err") (CExpr.unary UnOp.neg (CExpr.lit 5)).paren).cond
            (CExpr.unary UnOp.neg (CExpr.lit 5)).paren (CExpr.lit 0))) :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [gzrpCRRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte,
    vcDiscardAssignVarCont]
  rw [vcExprR_cond_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
    (by decide) (fun _ hp => by cases hp) hv ?_
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  dsimp only [CTy.decay]
  refine vcBinary_i32_eq (a' := ev) (ha := ⟨rfl⟩) ?_
  have hm5 : (BitVec.ofInt 32 (-5)).toInt = -5 := by decide
  have fin : ∀ rv : BitVec 32, rv = gzrpErrVal ev →
      (¬"err" ∈ ([] : List String) ∧ (CTy.int IntKind.i32).isConst = false ∧
        vcDiscardAssignStepCont prog zlibPointerConfig AssignOp.eq "err" [] [] 
          { regs := gzrpCRRegs gz e r, stack := [], mem := m, os := os } (CTy.int IntKind.i32) (.int .i32 rv)
          (.int .i32) (fun s1 _ _ =>
            vcStmtListGen true prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i32) k s1 (s2 :: rest))
          ((gzrpCRRegs gz e r).lookup "err")) := by
    intro rv hrv
    subst hrv
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    unfold vcDiscardAssignStepCont
    dsimp only [gzrpCRRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte,
      assignOpToBin?]
    refine ⟨rfl, vcCast_i32 ⟨vst_int _, vcBindVal_int_intro ?_⟩⟩
    dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    exact H
  by_cases hc : ev.toInt = -5
  · refine vcBranch_int_ne_zero (by simp [hc]; decide) ?_
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    exact fin _ (by simp [gzrpErrVal, hc])
  · refine vcBranch_int_eq_zero (by simp [hc]) ?_
    rw [vcExprR_lit_mk]
    exact fin _ (by simp [gzrpErrVal, hc]; rfl)

end Zlib.Proof.GzreadPub
