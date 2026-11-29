import Zlib.Proof.GzreadApiGetcW4
import Zlib.Proof.GzreadApiGetcW5
import Zlib.Proof.GzreadApiRead4

/-! # `gzgetc` / `gzgetc_`: the body VC from the closed `gz_read` spec and the one invariant-gap hypothesis
`GzraSkipHaveClause` (`Zlib.Proof.GzreadApiGetcW6`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

theorem gzra_getc_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0))
    (hSH : GzraSkipHaveClause prog gEnv) :
    GzraGetcVC prog gEnv m0 os0 (gzraReadSpecs h userExt R) := by
  intro m os args _ hlen hpre
  obtain ⟨file, rest, rfl, -⟩ := hpre.2
  have hr : rest = [] := by
    simp only [gzreadTU_fn_gzgetc, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hr
  have FE := gzra_safeFacts (gz_errorCoreSpec h userExt).toSafeSpec
  have FR := gzra_safeFacts R
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig (gzraReadSpecs h userExt R).toContracts
      (prog.fnStatics gzreadTU_fn_gzgetc.name ++ prog.globalEnv) gzreadTU_fn_gzgetc.retTy _
      (fnEntryState gzreadTU_fn_gzgetc m os [file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzgetc.name = [] from h.prog_fnStatics_gzgetc, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_getc_body h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args _ hp => FE m1 os1 args hp)
      (gzra_getc_tail h hSH (gzra_getc_slow h rfl R.sym_eq R.retTy_eq R.paramTys_eq R.variadic_eq
        (fun m1 os1 args _ hp => FR m1 os1 args hp))) hpre (fun h => absurd h Bool.false_ne_true)
  · show vcStmtGen true prog zlibPointerConfig (gzraReadSpecs h userExt R).toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gzgetc.name ++ prog.globalEnv) gzreadTU_fn_gzgetc.retTy _
      (fnEntryState gzreadTU_fn_gzgetc m os [file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzgetc.name = [] from h.prog_fnStatics_gzgetc, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_getc_body h (cE := (gz_errorCoreSpec h userExt).toSafeSpec.spec.toTermSpec.toCallContract) rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩)
      (gzra_getc_tail h hSH (gzra_getc_slow h (cR := R.spec.toTermSpec.toCallContract) rfl R.sym_eq R.retTy_eq
        R.paramTys_eq R.variadic_eq (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FR m1 os1 args hp).1⟩, (FR m1 os1 args hp).2⟩)))
      hpre (fun _ => hbud)

theorem gzra_gzgetc_safeW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0))
    (hSH : GzraSkipHaveClause prog gEnv) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc_contract :=
  gzra_gzgetc_safeC h hW10 _ (gzra_getc_vc h userExt R hSH)

theorem gzra_gzgetc__safeW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0))
    (hSH : GzraSkipHaveClause prog gEnv) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc__contract :=
  gzra_gzgetc__safeC h hW10 _ (gzra_getc_vc h userExt R hSH)

end Zlib.Proof.GzreadApi
