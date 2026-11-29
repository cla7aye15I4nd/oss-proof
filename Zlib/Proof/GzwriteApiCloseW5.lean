import Zlib.Proof.GzwriteApiCloseW4
import Zlib.Proof.GzreadApiDirect1

/-! # `gzclose_w` tail VC, the single statements (`Zlib.Proof.GzwriteApiCloseW5`)

Copies of the `gzclose_r` statement lemmas (`GzreadPubCloseR4..6`) for the `gzclose_w` registers
`gzwaCloseWRegsR`: `free(state)`, `free(state->fld)`, `gz_error(state, Z_OK, NULL)`; and the `gzclose_w`-only
statements `if (close(state->fd) == -1) ret = Z_ERRNO;`, `return ret;` and the `size` / `direct` block with
`(void)deflateEnd(&(state->strm))`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `free(state);` -/
theorem gzwa_cw_freeState {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {rx : Val} {s2 : AnnStmt} {rest : List AnnStmt}
    (hc : contracts "free" = some c) (hsym : c.sym = "free") (hret : c.retTy = .void)
    (hpt : c.paramTys = [.ptr .void]) (hva : c.variadic = false) (hpost : c.post = FreePost)
    (hpre : c.pre m os [.ptr gz 0])
    (H : ∀ rv m' os', FreePost m os [.ptr gz 0] rv m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m', os := os' } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m, os := os }
      (AnnStmt.expr ((CExpr.var "free").call [CExpr.var "state"]) :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_free ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzwaCloseWRegsR, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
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
theorem gzwa_cw_freeField {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {rx : Val} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : Val} {s2 : AnnStmt} {rest : List AnnStmt}
    (hc : contracts "free" = some c) (hsym : c.sym = "free") (hret : c.retTy = .void)
    (hpt : c.paramTys = [.ptr .void]) (hva : c.variadic = false)
    (hf : gzStateSchema.field? fld = some fd) (hfty : ∃ t, fd.ty = .ptr t)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hv : vals fld = some v)
    (hvp : v = .null ∨ ∃ b, v = .ptr b 0)
    (hpre : c.pre m os [v]) (hpost : c.post = FreePost)
    (H : ∀ rv m' os', FreePost m os [v] rv m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m', os := os' } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m, os := os }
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
/-- `gz_error(state, Z_OK, NULL);` -/
theorem gzwa_cw_errOk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    {k : ContPost} {gz : BlockId} {rx : Val} {s2 : AnnStmt} {rest : List AnnStmt} {m : Mem} {os : OSState}
    (hpre : GzErrorCorePre prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0, .null])
    (H : ∀ rv m' os', GzErrorCorePost prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 0, .null] rv m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m', os := os' } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m, os := os }
      (AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0]) :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]; rw [hlu_e]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzwaCloseWRegsR, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  erw [coerceCallArgs_gz_error_ok_null h userExt gz]
  dsimp only
  rw [(gz_errorCoreSpec h userExt).pre_eq, (gz_errorCoreSpec h userExt).post_eq]
  exact ⟨hpre, fun rv m' os' hpo => H rv m' os' hpo⟩

/-- `free(state->fld);` as the last statement of a block. -/
theorem gzwa_cw_freeFieldLast {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {rx : Val} {vals : FieldVals} {fld : String} {fd : FieldDesc} {v : Val}
    (hc : contracts "free" = some c) (hsym : c.sym = "free") (hret : c.retTy = .void)
    (hpt : c.paramTys = [.ptr .void]) (hva : c.variadic = false)
    (hf : gzStateSchema.field? fld = some fd) (hfty : ∃ t, fd.ty = .ptr t)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hv : vals fld = some v)
    (hvp : v = .null ∨ ∃ b, v = .ptr b 0)
    (hpre : c.pre m os [v]) (hpost : c.post = FreePost)
    (H : ∀ rv m' os', FreePost m os [v] rv m' os' →
      k.normal { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m', os := os' }) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m, os := os }
      [AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow fld])] := by
  obtain ⟨t, hfty⟩ := hfty
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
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

theorem gzwa_coerceCallArgs_deflateEnd {m : Mem} {sb : BlockId} {off : Int64} {t : CTy} :
    Sem.coerceCallArgs m (Zlib.Deflate.deflateTU_fn_deflateEnd.params.map (·.ty)) false
      [(.ptr sb off, .ptr t)] = some [.ptr sb off] := by
  have h1 := coerceCallArgs_of_valScalarTyped (m := m)
    (params := Zlib.Deflate.deflateTU_fn_deflateEnd.params)
    (args := [.ptr sb off]) rfl (by
      intro pv hpv
      simp only [Zlib.Deflate.deflateTU_fn_deflateEnd, List.zip, List.zipWith,
        List.mem_singleton] at hpv
      subst hpv; exact Or.inr ⟨sb, off, rfl⟩)
  unfold Sem.coerceCallArgs at h1 ⊢
  simpa [Zlib.Deflate.deflateTU_fn_deflateEnd] using h1

/-- `return ret;` -/
theorem gzwa_cw_ret {prog : Prog} {gEnv : Env} {contracts : ContractEnv} {k : ContPost} {gz : BlockId}
    {m : Mem} {os : OSState} {r : BitVec 32} (HR : k.onReturn (.int .i32 r) m os) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gz (.int .i32 r), stack := [], mem := m, os := os }
      [AnnStmt.returnStmt (some (CExpr.var "ret"))] := by
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_var_mk]
  dsimp only [gzwaCloseWRegsR, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcReturn_i32 ?_
  simp only [SymState.exitFn_of_stack_nil]
  exact HR

/-- The `ret` value after `if (close(state->fd) == -1) ret = Z_ERRNO;`. -/
def gzwaCwRet (rr r : BitVec 32) : BitVec 32 := if rr.toInt = -1 then BitVec.ofInt 32 (-1) else r

/-- `if (close(state->fd) == -1) ret = Z_ERRNO;` -/
theorem gzwa_cw_ifClose {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {r : BitVec 32} {vals : FieldVals} {fdv : BitVec 32} {s2 : AnnStmt} {rest : List AnnStmt}
    (hc : contracts "close" = some c) (hsym : c.sym = "close") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = [.int .i32]) (hva : c.variadic = false) (hpost : c.post = ClosePost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hv : vals "fd" = some (.int .i32 fdv))
    (hpre : c.pre m os [.int .i32 fdv])
    (H : ∀ rv m' os', ClosePost m os [.int .i32 fdv] rv m' os' → ∀ rr : BitVec 32, rv = .int .i32 rr →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzwaCloseWRegsR gz (.int .i32 (gzwaCwRet rr r)), stack := [], mem := m', os := os' } (s2 :: rest)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gz (.int .i32 r), stack := [], mem := m, os := os }
      (AnnStmt.ifStmt
        (CExpr.binary BinOp.eq ((CExpr.var "close").call [(CExpr.var "state").arrow "fd"])
          (CExpr.unary UnOp.neg (CExpr.lit 1)))
        (AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "ret") (CExpr.unary UnOp.neg (CExpr.lit 1)).paren)) none
        :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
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
  rw [hret]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcBinary_i32_eq ?_
  have e1 : (BitVec.ofInt 32 (-1 : Int)).toInt = -1 := by decide
  rw [e1]
  by_cases hz : (BitVec.ofInt 32 rc.toInt).toInt = -1
  · simp only [hz, decide_true, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [gzwaCloseWRegsR, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, vcDiscardAssignVarCont]
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    unfold vcDiscardAssignStepCont
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, assignOpToBin?]
    refine ⟨rfl, vcCast_i32 ⟨vst_int _, vcBindVal_int_intro ?_⟩⟩
    dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    simp only [gzwaCwRet, hz, ↓reduceIte] at HK
    exact HK
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    simp only [gzwaCwRet, hz, ↓reduceIte] at HK
    exact HK

/-- After the `direct` test: `free(state->in);` then the rest. -/
def GzwaCwInK (prog : Prog) (gEnv : Env) (contracts : ContractEnv) (cf : CallContract) (k : ContPost) (gz : BlockId)
    (rx : Val) (s2 : AnnStmt) (rest : List AnnStmt) (mX : Mem) (osX : OSState) : Prop :=
  ∃ valsX vi, StructAt prog.tags mX gz 0 gzStateSchema true valsX ∧ valsX "in" = some vi ∧
    (vi = .null ∨ ∃ b, vi = .ptr b 0) ∧ cf.pre mX osX [vi] ∧
    ∀ rv3 m3 os3, FreePost mX osX [vi] rv3 m3 os3 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m3, os := os3 } (s2 :: rest)

/-- `if (state->size) { if (!state->direct) { (void)deflateEnd(&(state->strm)); free(state->out); }
free(state->in); }` -/
theorem gzwa_cw_ifSize {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {cd cf : CallContract} {k : ContPost} {gz : BlockId} {m : Mem} {os : OSState}
    {rx : Val} {vals : FieldVals} {w d : BitVec 32} {s2 : AnnStmt} {rest : List AnnStmt}
    (hcd : contracts "deflateEnd" = some cd) (hsymd : cd.sym = "deflateEnd") (hretd : cd.retTy = .int .i32)
    (hptd : cd.paramTys = Zlib.Deflate.deflateTU_fn_deflateEnd.params.map (·.ty)) (hvad : cd.variadic = false)
    (hcf : contracts "free" = some cf) (hsymf : cf.sym = "free") (hretf : cf.retTy = .void)
    (hptf : cf.paramTys = [.ptr .void]) (hvaf : cf.variadic = false) (hpostf : cf.post = FreePost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvs : vals "size" = some (.int .u32 w))
    (hvd : vals "direct" = some (.int .i32 d))
    (H0 : w = 0 → vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m, os := os } (s2 :: rest))
    (H1 : w ≠ 0 → d = 0 → cd.pre m os [.ptr gz 136] ∧ ∀ rv m1 os1, cd.post m os [.ptr gz 136] rv m1 os1 →
      ∃ vals1 vo, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧ vals1 "out" = some vo ∧
        (vo = .null ∨ ∃ b, vo = .ptr b 0) ∧ cf.pre m1 os1 [vo] ∧
        ∀ rv2 m2 os2, FreePost m1 os1 [vo] rv2 m2 os2 → GzwaCwInK prog gEnv contracts cf k gz rx s2 rest m2 os2)
    (H2 : w ≠ 0 → d ≠ 0 → GzwaCwInK prog gEnv contracts cf k gz rx s2 rest m os) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gz rx, stack := [], mem := m, os := os }
      (AnnStmt.ifStmt ((CExpr.var "state").arrow "size")
        (AnnStmt.block
          [AnnStmt.ifStmt (CExpr.unary UnOp.logNot ((CExpr.var "state").arrow "direct"))
              (AnnStmt.block
                [AnnStmt.expr
                    (CExpr.cast CTy.void
                      ((CExpr.var "deflateEnd").call [((CExpr.var "state").arrow "strm").paren.addrOf])),
                  AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow "out"])])
              none,
            AnnStmt.expr ((CExpr.var "free").call [(CExpr.var "state").arrow "in"])])
        none :: s2 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (by decide) (fun _ hp => by cases hp) hvs ?_
  dsimp only [CTy.decay]
  by_cases hw : w = 0
  · exact vcBranch_int_eq_zero hw (H0 hw)
  refine vcBranch_int_ne_zero hw ?_
  have hIn : ∀ mX osX, GzwaCwInK prog gEnv contracts cf k gz rx s2 rest mX osX →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) k
        { regs := gzwaCloseWRegsR gz rx, stack := [], mem := mX, os := osX } (s2 :: rest) →
      True := fun _ _ _ _ => trivial
  clear hIn
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_unary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _)
    (by decide) (fun _ hp => by cases hp) hvd ?_
  refine (vcUnary_int_mk .logNot .i32 d _).mpr ⟨trivial, ?_⟩
  dsimp only [vcUnBody]
  split
  · rename_i hd
    have hd0 : d = 0 := (beq_iff_eq (α := BitVec IntKind.i32.bits)).mp hd
    refine vcBranch_int_ne_zero (by decide) ?_
    obtain ⟨hpre, HD⟩ := H1 hw hd0
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_cast_mk, vcExprR_cast_mk]
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateEnd ?_
    simp only [CTy.unqual]; rw [hcd]
    refine ⟨hsymd, hretd.symm, by rw [hptd], hvad.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk]
    unfold vcExprR; try dsimp only [gzwaCloseWRegsR, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay, CTy.unqual]
    rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
    dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append]
    rw [hptd, hvad]
    erw [gzwa_coerceCallArgs_deflateEnd]
    have h136 : Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)) = 136 := by decide
    dsimp only
    rw [h136]
    refine ⟨hpre, fun rv1 m1 os1 hpo1 => Zlib.Proof.GzreadApi.gzra_vcCast_void ?_⟩
    obtain ⟨vals1, vo, hsat1, hvo, hvop, hpre1, HF1⟩ := HD rv1 m1 os1 hpo1
    refine gzwa_cw_freeFieldLast h hcf hsymf hretf hptf hvaf (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      ⟨_, rfl⟩ hsat1 hvo hvop hpre1 hpostf (fun rv2 m2 os2 hpo2 => ?_)
    obtain ⟨vals2, vi, hsat2, hvi, hvip, hpre2, HF2⟩ := HF1 rv2 m2 os2 hpo2
    exact gzwa_cw_freeFieldLast h hcf hsymf hretf hptf hvaf (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      ⟨_, rfl⟩ hsat2 hvi hvip hpre2 hpostf (fun rv3 m3 os3 hpo3 => HF2 rv3 m3 os3 hpo3)
  · rename_i hd
    have hd1 : d ≠ 0 := fun e => hd ((beq_iff_eq (α := BitVec IntKind.i32.bits)).mpr e)
    refine vcBranch_int_eq_zero rfl ?_
    obtain ⟨vals2, vi, hsat2, hvi, hvip, hpre2, HF2⟩ := H2 hw hd1
    exact gzwa_cw_freeFieldLast h hcf hsymf hretf hptf hvaf (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      ⟨_, rfl⟩ hsat2 hvi hvip hpre2 hpostf (fun rv3 m3 os3 hpo3 => HF2 rv3 m3 os3 hpo3)

end Zlib.Proof.GzwriteApi
