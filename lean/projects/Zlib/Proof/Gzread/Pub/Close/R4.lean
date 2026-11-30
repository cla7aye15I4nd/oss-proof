import Zlib.Proof.Gzread.Pub.Close.R3

/-! # `gzclose_r` tail VC, last statements (`Zlib.Proof.GzreadPubCloseR4`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrpCRRegs (gz : BlockId) (e r : Val) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("err", e, .int .i32), ("ret", r, .int .i32),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- `return ret ? Z_ERRNO : err;` -/
theorem gzrp_cr_ret {prog : Prog} {gEnv : Env} {contracts : ContractEnv} {k : ContPost} {gz : BlockId}
    {m : Mem} {os : OSState} {e rr : BitVec 32}
    (HR : k.onReturn (.int .i32 (if rr = 0 then e else BitVec.ofInt 32 (-1))) m os) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpCRRegs gz (.int .i32 e) (.int .i32 rr), stack := [], mem := m, os := os }
      [.returnStmt (some ((CExpr.var "ret").cond (CExpr.unary UnOp.neg (CExpr.lit 1)).paren (CExpr.var "err")))] := by
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_cond_mk]
  unfold vcExprR; try dsimp only [gzrpCRRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  by_cases hz : rr = 0
  · refine vcBranch_int_eq_zero hz ?_
    unfold vcExprR; try dsimp only [gzrpCRRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    try dsimp only
    refine vcReturn_i32 ?_
    simp only [SymState.exitFn_of_stack_nil]
    simpa [hz] using HR
  · refine vcBranch_int_ne_zero hz ?_
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    simp only [SymState.exitFn_of_stack_nil]
    simp only [hz, ↓reduceIte] at HR; exact HR

/-- `free(state);` -/
theorem gzrp_cr_freeState {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {e r : Val} {s2 : AnnStmt} {rest : List AnnStmt}
    (hc : contracts "free" = some c) (hsym : c.sym = "free") (hret : c.retTy = .void)
    (hpt : c.paramTys = [.ptr .void]) (hva : c.variadic = false) (hpost : c.post = FreePost)
    (hpre : c.pre m os [.ptr gz 0])
    (H : ∀ rv m' os', FreePost m os [.ptr gz 0] rv m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzrpCRRegs gz e r, stack := [], mem := m', os := os' } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpCRRegs gz e r, stack := [], mem := m, os := os }
      (AnnStmt.expr ((CExpr.var "free").call [CExpr.var "state"]) :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_free ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpCRRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  rw [hpt, hva]
  have hco : Sem.coerceCallArgs m [.ptr .void] false
      [(.ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy))] = some [.ptr gz 0] := by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, guard]
  erw [hco]
  refine ⟨hpre, fun rv m' os' hpo => ?_⟩
  rw [hpost] at hpo
  exact H rv m' os' hpo

/-- `free(state->fld);` for a pointer field. -/
theorem gzrp_cr_freeField {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {e r : Val} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : Val} {s2 : AnnStmt} {rest : List AnnStmt}
    (hc : contracts "free" = some c) (hsym : c.sym = "free") (hret : c.retTy = .void)
    (hpt : c.paramTys = [.ptr .void]) (hva : c.variadic = false)
    (hf : gzStateSchema.field? fld = some fd) (hfty : ∃ t, fd.ty = .ptr t)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hv : vals fld = some v)
    (hvp : v = .null ∨ ∃ b, v = .ptr b 0)
    (hpre : c.pre m os [v]) (hpost : c.post = FreePost)
    (H : ∀ rv m' os', FreePost m os [v] rv m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzrpCRRegs gz e r, stack := [], mem := m', os := os' } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpCRRegs gz e r, stack := [], mem := m, os := os }
      (AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow fld]) :: s2 :: rest) := by
  obtain ⟨t, hfty⟩ := hfty
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_free ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat hf (by rw [hfty]; rfl) (fun _ hp => by cases hp) hv ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  rw [hpt, hva]
  have hco : Sem.coerceCallArgs m [.ptr .void] false [(v, fd.ty)] = some [v] := by
    rw [hfty]
    rcases hvp with rfl | ⟨b, rfl⟩ <;>
      simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, guard] <;> rfl
  erw [hco]
  refine ⟨hpre, fun rv m' os' hpo => ?_⟩
  rw [hpost] at hpo
  exact H rv m' os' hpo

/-- `ret = close(state->fd);` -/
theorem gzrp_cr_close {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {e r : Val} {vals : FieldVals} {fdv : BitVec 32} {s2 : AnnStmt} {rest : List AnnStmt}
    (hc : contracts "close" = some c) (hsym : c.sym = "close") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = [.int .i32]) (hva : c.variadic = false) (hpost : c.post = ClosePost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hv : vals "fd" = some (.int .i32 fdv))
    (hpre : c.pre m os [.int .i32 fdv])
    (H : ∀ rv m' os', ClosePost m os [.int .i32 fdv] rv m' os' → ∀ rr : BitVec 32, rv = .int .i32 rr →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzrpCRRegs gz e (.int .i32 rr), stack := [], mem := m', os := os' } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpCRRegs gz e r, stack := [], mem := m, os := os }
      (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "ret") ((CExpr.var "close").call [(CExpr.var "state").arrow "fd"]))
        :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [gzrpCRRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte,
    vcDiscardAssignVarCont]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_close ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret], by rw [hpt], by rw [hva], ?_⟩
  unfold vcCallArgs
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _)
    (by decide) (fun _ hp => by cases hp) hv ?_
  unfold vcCallArgs
  simp only [List.nil_append]
  rw [hpt, hva]
  have hco : Sem.coerceCallArgs m [.int .i32] false [(.int .i32 fdv, CTy.decay (.int .i32))] =
      some [.int .i32 fdv] := by
    simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, CTy.decay, guard,
      Sem.ofIntCast, IntKind.signed]
    exact congrArg (Val.int IntKind.i32) BitVec.ofInt_toInt
  erw [hco]
  dsimp only
  refine ⟨hpre, fun rv m' os' hpo => ?_⟩
  rw [hpost] at hpo
  obtain ⟨_, rc, _, hrv⟩ := id hpo
  have HK := H rv m' os' hpo _ hrv
  subst hrv
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  unfold vcDiscardAssignStepCont
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, assignOpToBin?]
  refine ⟨rfl, vcCast_i32 ⟨vst_int _, vcBindVal_int_intro ?_⟩⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  exact HK

end Zlib.Proof.GzreadPub
