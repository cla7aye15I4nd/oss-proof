import Zlib.Proof.GzreadPubGets8
import Zlib.Proof.GzreadPubUngetcS
import Zlib.Proof.GzreadDcGlue
import Zlib.Proof.GzreadRdRoom

/-! # `gzgets`: `H_gzgets` from the inflate bundle and the do-while loop (`Zlib.Proof.GzreadPubGets9`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- The closed `gz_fetch` (`gz_decomp` closed, `inflate` from the bundle). -/
noncomputable abbrev gzrpFetchF {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :=
  Zlib.Proof.GzreadDc.gzdFetchSpecF h userExt hi (fun _ _ _ _ hp he => GzStateInvBase.errRange hp.2.1 he)

/-- Callees of `gzgets`. -/
noncomputable def gzrpGetsSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_error" => some (gz_errorCoreSpec h userExt).toSafeSpec.spec
  | "gz_skip" => some (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi)).spec
  | "gz_fetch" => some (gzrpFetchF h userExt hi).spec
  | "gz_room" => some (gzrdRoomSpecS h userExt).toSafeSpec.spec
  | "memchr" => some (memchrSpec h.prog_fns_memchr fun _ _ _ _ => by
      simp [zlibExt, isStdLibcSym, stdLibcProtos]).toSafeSpec
  | "memcpy" => some (memcpySpec h.prog_fns_memcpy fun _ _ _ _ => by
      simp [zlibExt, isStdLibcSym, stdLibcProtos]).toSafeSpec
  | _ => none

/-- **`H_gzgets`** from the inflate bundle and the do-while loop `HLS` / `HLT` (both modes, for loop annotations
`LAS` / `LAT`). -/
theorem gzrp_gzgets_safeL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) (LAS LAT : LoopAnn)
    (HLS : GzrpGetsLoopHyp prog gEnv m0 os0 false (gzrpGetsSpecs h userExt hi).toContracts LAS)
    (HLT : GzrpGetsLoopHyp prog gEnv m0 os0 true (gzrpGetsSpecs h userExt hi).toTermSpecs.toContracts LAT) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract := by
  have FE := gzrp_safeFacts (gz_errorCoreSpec h userExt).toSafeSpec
  have FS := gzrp_safeFacts (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi))
  refine gzrp_gzgets_safe2 h (fun _ _ _ _ hInv => hInv.strerrorApart) (gzrpGetsSpecs h userExt hi) LAS LAT ?_ ?_
  · exact gzrp_gets_tail2 h rfl (gz_errorCoreSpec h userExt).sym_eq
      (gz_errorCoreSpec h userExt).retTy_eq (gz_errorCoreSpec h userExt).paramTys_eq
      (gz_errorCoreSpec h userExt).variadic_eq (fun m1 os1 args _ hp => FE m1 os1 args hp)
      (gzrp_gets_tail3 h rfl (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi)).sym_eq
        (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi)).retTy_eq
        (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi)).paramTys_eq
        (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi)).variadic_eq
        (fun m1 os1 args _ hp => FS m1 os1 args hp) (gzrp_gets_tail4 (gzrp_gets_tail5 HLS)))
  · exact gzrp_gets_tail2 h rfl (gz_errorCoreSpec h userExt).sym_eq
      (gz_errorCoreSpec h userExt).retTy_eq (gz_errorCoreSpec h userExt).paramTys_eq
      (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩)
      (gzrp_gets_tail3 h rfl (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi)).sym_eq
        (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi)).retTy_eq
        (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi)).paramTys_eq
        (gzrdSkipSpecSz h userExt (gzrpFetchF h userExt hi)).variadic_eq
        (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FS m1 os1 args hp).1⟩, (FS m1 os1 args hp).2⟩)
        (gzrp_gets_tail4 (gzrp_gets_tail5 HLT)))

end Zlib.Proof.GzreadPub
