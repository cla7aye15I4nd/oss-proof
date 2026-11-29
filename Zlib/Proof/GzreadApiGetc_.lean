import Zlib.Proof.GzreadApiCall

/-! # `gzgetc_`: `return gzgetc(file);` (`Zlib.Proof.GzreadApiGetc_`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

private theorem gzra_gzgetc_params_scalar : ∀ q ∈ gzreadTU_fn_gzgetc.params, isScalarPlaceTy q.ty = true :=
  fun q hq => by simp only [gzreadTU_fn_gzgetc, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; rfl

/-- `gzgetc` as a callee, from its body VC. -/
noncomputable def gzraGetcSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specsG : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (VG : vcFnSafeSplit prog zlibPointerConfig specsG gzreadTU_fn_gzgetc
      (annotateCStmt {} gzreadTU_fn_gzgetc.body) (annotateCStmt {} gzreadTU_fn_gzgetc.body)
      (GzraPre prog gEnv m0 os0) (GzraPost gzraRetI32 prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzgetc (GzraPre prog gEnv m0 os0)
      (GzraPost gzraRetI32 prog gEnv m0 os0) :=
  gzraSpecOfVC specsG gzreadTU_fn_gzgetc h.prog_fns_gzgetc gzra_gzgetc_params_scalar rfl VG

noncomputable def gzraGetc_Specs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (G : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzgetc (GzraPre prog gEnv m0 os0)
      (GzraPost gzraRetI32 prog gEnv m0 os0)) : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gzgetc" => some G.spec
  | _ => none

theorem gzra_gzgetc__body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract}
    (hc : contracts "gzgetc" = some c) (hsym : c.sym = "gzgetc") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gzgetc.params.map (·.ty)) (hva : c.variadic = false)
    {m : Mem} {os : OSState} {file : Val}
    (HC : c.pre m os [file] ∧ ∀ rv m' os', c.post m os [file] rv m' os' →
      GzraPost gzraRetI32 prog gEnv m0 os0 m os [file] rv m' os')
    (hne : file ≠ .undef) (hsv : ValScalarTyped gzraFileTy file) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv gzreadTU_fn_gzgetc_.retTy
      (fnEntryPost gzreadTU_fn_gzgetc_ (GzraPost gzraRetI32 prog gEnv m0 os0) m os [file])
      (fnEntryState gzreadTU_fn_gzgetc_ m os [file]) (annotateCStmt {} gzreadTU_fn_gzgetc_.body) := by
  dsimp only [gzreadTU_fn_gzgetc_, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gzgetc ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, hne, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, show gzreadTU_fn_gzgetc.params.map (·.ty) = [gzraFileTy] from rfl, coerceCallArgs_singleton_scalar hsv]
  dsimp only
  refine ⟨HC.1, fun rv m' os' hpo => ?_⟩
  have P := HC.2 rv m' os' hpo
  obtain ⟨r, rfl⟩ := P.1
  refine vcReturn_i32 ?_
  simp only [SymState.exitFn_of_stack_nil]
  exact P

theorem gzra_gzgetc__vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (G : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzgetc (GzraPre prog gEnv m0 os0)
      (GzraPost gzraRetI32 prog gEnv m0 os0)) :
    vcFnSafeSplit prog zlibPointerConfig (gzraGetc_Specs G) gzreadTU_fn_gzgetc_
      (annotateCStmt {} gzreadTU_fn_gzgetc_.body) (annotateCStmt {} gzreadTU_fn_gzgetc_.body)
      (GzraPre prog gEnv m0 os0) (GzraPost gzraRetI32 prog gEnv m0 os0) := by
  intro m os args _ hlen hpre
  have hpre0 := hpre
  obtain ⟨_, file, rest, rfl, hc⟩ := hpre
  have hr : rest = [] := by
    simp only [gzreadTU_fn_gzgetc_, List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hr
  have hne : file ≠ .undef := by
    rcases hc with rfl | ⟨_, rfl, _⟩ <;> exact fun h => Val.noConfusion h
  have hsv : ValScalarTyped gzraFileTy file := by
    rcases hc with rfl | ⟨_, rfl, _⟩ <;> simp [ValScalarTyped, CTy.unqual]
  have HCs : G.spec.pre m os [file] ∧ ∀ rv m' os', G.spec.post m os [file] rv m' os' →
      GzraPost gzraRetI32 prog gEnv m0 os0 m os [file] rv m' os' :=
    ⟨by rw [G.pre_eq]; exact hpre0, fun rv m' os' hpo => by rw [G.post_eq] at hpo; exact hpo⟩
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig (gzraGetc_Specs G).toContracts
      (prog.fnStatics gzreadTU_fn_gzgetc_.name ++ prog.globalEnv) gzreadTU_fn_gzgetc_.retTy _
      (fnEntryState gzreadTU_fn_gzgetc_ m os [file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzgetc_.name = [] from h.prog_fnStatics_gzgetc_, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_gzgetc__body h rfl G.sym_eq G.retTy_eq G.paramTys_eq G.variadic_eq HCs hne hsv
  · show vcStmtGen true prog zlibPointerConfig (gzraGetc_Specs G).toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gzgetc_.name ++ prog.globalEnv) gzreadTU_fn_gzgetc_.retTy _
      (fnEntryState gzreadTU_fn_gzgetc_ m os [file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzgetc_.name = [] from h.prog_fnStatics_gzgetc_, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_gzgetc__body h (c := G.spec.toTermSpec.toCallContract) rfl G.sym_eq G.retTy_eq G.paramTys_eq
      G.variadic_eq ⟨⟨hbud, HCs.1⟩, HCs.2⟩ hne hsv

/-- `gzgetc_` is safe, given `gzgetc`'s body VC (which provides `gzgetc` as a callee) and W10. -/
theorem gzra_gzgetc__safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (specsG : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (VG : vcFnSafeSplit prog zlibPointerConfig specsG gzreadTU_fn_gzgetc
      (annotateCStmt {} gzreadTU_fn_gzgetc.body) (annotateCStmt {} gzreadTU_fn_gzgetc.body)
      (GzraPre prog gEnv m0 os0) (GzraPost gzraRetI32 prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc__contract :=
  gzra_gzgetc__safeOfVC h hW10 (gzra_gzgetc__vc h (gzraGetcSpec h specsG VG))

end Zlib.Proof.GzreadApi
