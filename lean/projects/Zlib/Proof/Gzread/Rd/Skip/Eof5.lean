import Zlib.Proof.Gzread.Rd.Skip.Eof4

/-! # `gz_skip`: the `eof` arm in both modes and the fully proved coherent spec `gzrdSkipSpecFull`
(`Zlib.Proof.GzreadRdSkipEof5`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_skipEof_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0)) :
    GzrdSkipEofArmVC false prog (gzrdSkipSpecs h userExt F).toContracts gEnv m0 os0 :=
  fun _ _ _ _ _ _ _ hst0 I hgz _ _ _ _ =>
    gzrd_skip_eofArm h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun mS args hp => ⟨by
        show (gz_errorCoreSpec h userExt).spec.pre mS _ args
        rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp, fun rv m'' os'' hpo => by
        have hpo' : (gz_errorCoreSpec h userExt).spec.post mS _ args rv m'' os'' := hpo
        rw [(gz_errorCoreSpec h userExt).post_eq] at hpo'; exact hpo'⟩) hst0 I hgz

theorem gzrd_skipEof_term {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0)) :
    GzrdSkipEofArmVC true prog (gzrdSkipSpecs h userExt F).toTermSpecs.toContracts gEnv m0 os0 :=
  fun _ _ _ _ _ _ _ hst0 I hgz _ _ _ hb =>
    gzrd_skip_eofArm h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun mS args hp => ⟨⟨hb rfl, by
        show (gz_errorCoreSpec h userExt).spec.pre mS _ args
        rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp⟩, fun rv m'' os'' hpo => by
        have hpo' : (gz_errorCoreSpec h userExt).spec.post mS _ args rv m'' os'' := hpo
        rw [(gz_errorCoreSpec h userExt).post_eq] at hpo'; exact hpo'⟩) hst0 I hgz

/-- **`gz_skip` against the strengthened post** `FrozenGzSkipPostCohSz` (`size` unchanged or was `0`,
`ret = -1 → x.have' = 0`, besides `ret = 0 → skip' = 0`), for any coherent `gz_fetch` spec. -/
noncomputable def gzrdSkipSpecSz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCohSz prog gEnv m0 os0) :=
  gzrdSkipSpec h userExt F (gzrd_skipEof_safe h userExt F) (gzrd_skipEof_term h userExt F)

/-- `gz_skip` against `FrozenGzSkipPostCoh`, for any coherent `gz_fetch` spec (no further hypotheses). -/
noncomputable def gzrdSkipSpecFull {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCoh prog gEnv m0 os0) :=
  gzrdSkipCohOfSz (gzrdSkipSpecSz h userExt F)

end Zlib.Proof.GzreadRd
