import Zlib.Proof.Gzread.Rd.Loop.Loop51

/-! # `gz_read`: the spec with the overflow arm proved; the remaining hypotheses are the `GZIP` arm obligations
`GzrdDecompArmObl` in both modes (`Zlib.Proof.GzreadRdLoop52`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev GzrdDecompArmObl (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) : Prop :=
  GzrdArmObl strict prog contracts gEnv m0 os0
    (fun mR gw1 r => GzrdBigArm prog.tags mR gw1.gzBid 2 r) (gzrdDecompArm :: gzrdAcct)

noncomputable def gzrdReadSpecE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (DS : GzrdDecompArmObl false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0)
    (DT : GzrdDecompArmObl true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecD h userExt F L D
    ⟨gzrd_read_overflowArm h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun mS osS args _ hp => ⟨by
        show (gz_errorCoreSpec h userExt).spec.pre mS osS args
        rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp, fun rv m'' os'' hpo => by
        have hpo' : (gz_errorCoreSpec h userExt).spec.post mS osS args rv m'' os'' := hpo
        rw [(gz_errorCoreSpec h userExt).post_eq] at hpo'; exact hpo'⟩), DS⟩
    ⟨gzrd_read_overflowArm h (c3 := (gz_errorCoreSpec h userExt).spec.toSafeSpec.toTermSpec.toCallContract) rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun mS osS args hb hp => ⟨⟨hb rfl, by
        show (gz_errorCoreSpec h userExt).spec.pre mS osS args
        rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp⟩, fun rv m'' os'' hpo => by
        have hpo' : (gz_errorCoreSpec h userExt).spec.post mS osS args rv m'' os'' := hpo
        rw [(gz_errorCoreSpec h userExt).post_eq] at hpo'; exact hpo'⟩), DT⟩

end Zlib.Proof.GzreadRd
