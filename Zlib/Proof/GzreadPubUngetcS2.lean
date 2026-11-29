import Zlib.Proof.GzreadPubUngetcS
import Zlib.Proof.GzreadPubUngetc19
import Zlib.Proof.GzreadPubUngetc22

/-! # `gzungetc`: `H_gzungetc` with the tail closed except the move-to-end loop (`Zlib.Proof.GzreadPubUngetcS2`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

/-- `H_gzungetc` from the narrowed callee fact `HSS` and the move-to-end block `HCS` / `HCT` (both modes). -/
theorem gzrp_gzungetc_safe3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (HSS : GzrpSkipSizeHyp prog gEnv m0 os0)
    (HCS : GzrpUngetcCopyHyp prog gEnv m0 os0 false (gzrpUngetcSpecs h userExt hi D).toContracts)
    (HCT : GzrpUngetcCopyHyp prog gEnv m0 os0 true (gzrpUngetcSpecs h userExt hi D).toTermSpecs.toContracts) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract := by
  have FE := gzrp_safeFacts (gz_errorCoreSpec h userExt).toSafeSpec
  refine gzrp_gzungetc_safe2 h hW10 hi D HSS ?_ ?_
  · exact gzrp_ungetc_tail6 h (gzrp_ungetc_empty h)
      (gzrp_ungetc_tail7 h (gzrp_ungetc_full h rfl (gz_errorCoreSpec h userExt).sym_eq
        (gz_errorCoreSpec h userExt).retTy_eq (gz_errorCoreSpec h userExt).paramTys_eq
        (gz_errorCoreSpec h userExt).variadic_eq (fun m1 os1 args _ hp => FE m1 os1 args hp))
        (gzrp_ungetc_tail8 h HCS))
  · exact gzrp_ungetc_tail6 h (gzrp_ungetc_empty h)
      (gzrp_ungetc_tail7 h (gzrp_ungetc_full h rfl (gz_errorCoreSpec h userExt).sym_eq
        (gz_errorCoreSpec h userExt).retTy_eq (gz_errorCoreSpec h userExt).paramTys_eq
        (gz_errorCoreSpec h userExt).variadic_eq
        (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩))
        (gzrp_ungetc_tail8 h HCT))

/-- `H_gzungetc` from the callee specs and the narrowed `gz_skip` size fact `HSS` only. -/
theorem gzrp_gzungetc_safe4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (HSS : GzrpSkipSizeHyp prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract :=
  gzrp_gzungetc_safe3 h hW10 hi D HSS (gzrp_ungetc_copy h) (gzrp_ungetc_copy h)

end Zlib.Proof.GzreadPub
