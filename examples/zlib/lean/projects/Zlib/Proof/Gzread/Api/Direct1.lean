import Zlib.Proof.Gzread.Api.Pub

/-! # `gzdirect`: VC building blocks (`Zlib.Proof.GzreadApiDirect1`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

abbrev gzraFileTy : CTy := .typedef "gzFile" (.ptr (.structTy "gzFile_s"))
abbrev gzraDirRegs (gz : BlockId) : RegEnv := [("state", .ptr gz 0, gzrdStTy), ("file", .ptr gz 0, gzraFileTy)]

theorem gzra_vcCast_void {m : Mem} {v : Val} {K : Val → CTy → Prop} (hk : K .void .void) : vcCast m CTy.void v K := by
  unfold vcCast vcPureCast?; simpa [CTy.unqual, CTy.isVoid] using hk

theorem gzra_coerce_look {m : Mem} (gz : BlockId) {t1 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_look.params.map (·.ty)) false [(.ptr gz 0, t1)] = some [.ptr gz 0] := by
  simp [gzreadTU_fn_gz_look, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, guard]

/-- `(void)gz_look(state);` -/
theorem gzra_look_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m1 : Mem} {os1 : OSState}
    {gz : BlockId}
    (hc : contracts "gz_look" = some c) (hsym : c.sym = "gz_look") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_look.params.map (·.ty)) (hva : c.variadic = false)
    (hpre : c.pre m1 os1 [.ptr gz 0])
    (H : ∀ rv m2 os2, c.post m1 os1 [.ptr gz 0] rv m2 os2 →
      K.normal { regs := gzraDirRegs gz, stack := [], mem := m2, os := os2 }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzraDirRegs gz, stack := [], mem := m1, os := os1 }
      (.expr (CExpr.cast CTy.void ((CExpr.var "gz_look").call [CExpr.var "state"]))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_cast_mk, vcExprR_cast_mk]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_look ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, gzra_coerce_look]
  dsimp only
  exact ⟨hpre, fun rv m2 os2 hpo => gzra_vcCast_void (H rv m2 os2 hpo)⟩

/-- `gz_skip_have(state);` with the `gzdirect` registers. -/
theorem gzra_skipHave_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m1 : Mem} {os1 : OSState}
    {gz : BlockId}
    (hc : contracts "gz_skip_have" = some c) (hsym : c.sym = "gz_skip_have") (hret : c.retTy = .void)
    (hpt : c.paramTys = gzreadTU_fn_gz_skip_have.params.map (·.ty)) (hva : c.variadic = false)
    (hpre : c.pre m1 os1 [.ptr gz 0])
    (H : ∀ rv m2 os2, c.post m1 os1 [.ptr gz 0] rv m2 os2 →
      K.normal { regs := gzraDirRegs gz, stack := [], mem := m2, os := os2 }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzraDirRegs gz, stack := [], mem := m1, os := os1 }
      (.expr ((CExpr.var "gz_skip_have").call [CExpr.var "state"])) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_skip_have ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, gzrd_coerceCallArgs_state1]
  dsimp only
  exact ⟨hpre, fun rv m2 os2 hpo => H rv m2 os2 hpo⟩

end Zlib.Proof.GzreadApi
