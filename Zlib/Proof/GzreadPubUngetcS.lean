import Zlib.Proof.GzreadPubUngetc9
import Zlib.Proof.GzreadGlueSkip
import Zlib.Proof.GzreadRdSkipEof5

/-! # `gzungetc`: `H_gzungetc` from the callee specs and the segment-6 continuation (`Zlib.Proof.GzreadPubUngetcS`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

theorem gzrp_safeFacts {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (F : FrozenCallSafeSpec prog cfg ext fn Pre Post) :
    ∀ m os args, Pre m os args → F.spec.pre m os args ∧ ∀ rv m' os', F.spec.post m os args rv m' os' →
      Post m os args rv m' os' := fun m os args hp =>
  ⟨by rw [F.pre_eq]; exact hp, fun rv m' os' hpo => by
    have hpo' : F.spec.post m os args rv m' os' := hpo
    rw [F.post_eq] at hpo'; exact hpo'⟩

/-- Callees of `gzungetc`. -/
noncomputable def gzrpUngetcSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_look" => some (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi).spec
  | "gz_error" => some (gz_errorCoreSpec h userExt).toSafeSpec.spec
  | "gz_skip" => some (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D)).spec
  | _ => none

/-- `H_gzungetc` (`ContractSafe` of `gzungetc`), from the segment-6
continuation in both modes. -/
theorem gzrp_gzungetc_safe2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (H6S : GzrpUngetcTail6Hyp prog gEnv m0 os0 false (gzrpUngetcSpecs h userExt hi D).toContracts)
    (H6T : GzrpUngetcTail6Hyp prog gEnv m0 os0 true (gzrpUngetcSpecs h userExt hi D).toTermSpecs.toContracts) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract := by
  have FL := gzrp_safeFacts (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi)
  have FE := gzrp_safeFacts (gz_errorCoreSpec h userExt).toSafeSpec
  have FS := gzrp_safeFacts (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D))
  refine gzrp_gzungetc_safe h hW10 (gzrpUngetcSpecs h userExt hi D) ?_ ?_
  · refine gzrp_ungetc_tail1 h rfl (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi).sym_eq
      (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi).retTy_eq (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi).paramTys_eq
      (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi).variadic_eq
      (fun m1 os1 args _ hp => ⟨(FL m1 os1 args hp).1, fun rv m2 os2 hpo =>
        Zlib.Proof.gzr_lookCoh_of_at ((FL m1 os1 args hp).2 rv m2 os2 hpo)⟩)
      (gzrp_ungetc_tail2 h (gzrp_ungetc_tail3 h rfl (gz_errorCoreSpec h userExt).sym_eq
        (gz_errorCoreSpec h userExt).retTy_eq (gz_errorCoreSpec h userExt).paramTys_eq
        (gz_errorCoreSpec h userExt).variadic_eq (fun m1 os1 args _ hp => FE m1 os1 args hp)
        (gzrp_ungetc_tail4 h rfl (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D)).sym_eq
          (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D)).retTy_eq
          (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D)).paramTys_eq
          (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D)).variadic_eq (fun m1 os1 args _ hp => FS m1 os1 args hp)
          (gzrp_ungetc_tail5 H6S))))
  · refine gzrp_ungetc_tail1 h rfl (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi).sym_eq
      (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi).retTy_eq (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi).paramTys_eq
      (Zlib.Proof.Gzread.gzLookSpecCoh0 h userExt hi).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FL m1 os1 args hp).1⟩, fun rv m2 os2 hpo =>
        Zlib.Proof.gzr_lookCoh_of_at ((FL m1 os1 args hp).2 rv m2 os2 hpo)⟩)
      (gzrp_ungetc_tail2 h (gzrp_ungetc_tail3 h rfl (gz_errorCoreSpec h userExt).sym_eq
        (gz_errorCoreSpec h userExt).retTy_eq (gz_errorCoreSpec h userExt).paramTys_eq
        (gz_errorCoreSpec h userExt).variadic_eq
        (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩)
        (gzrp_ungetc_tail4 h rfl (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D)).sym_eq
          (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D)).retTy_eq
          (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D)).paramTys_eq
          (Zlib.Proof.GzreadRd.gzrdSkipSpecSz h userExt (Zlib.Proof.Gzread.gzFetchSpecCoh0 h userExt hi D)).variadic_eq
          (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FS m1 os1 args hp).1⟩, (FS m1 os1 args hp).2⟩)
          (gzrp_ungetc_tail5 H6T))))

end Zlib.Proof.GzreadPub
