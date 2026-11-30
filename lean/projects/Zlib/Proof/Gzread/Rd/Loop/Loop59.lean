import Zlib.Proof.Gzread.Rd.Loop.Loop58

/-! # `gz_read` closed: `gzrdReadSpec h userExt F L D` against `FrozenGzReadPostCoh`, from the coherent specs of
`gz_fetch`, `gz_load`, `gz_decomp` only (`Zlib.Proof.GzreadRdLoop59`)

## Hand-off (end of round 4)
All arms of the loop are proved: overflow (`gzrd_read_overflowArm`, using `gz_room` against the stronger
`GzRoomPostS` of `GzreadRdRoom`), copy (`gzrd_read_copyArm`), `eof`, `gz_fetch`, `COPY` (`gzrd_read_loadArm`,
`gzrd_load_post`), `GZIP` (`gzrd_read_decompArm`); accounting / back edge (`gzrd_read_afterArm`), exit
(`gzrd_read_exit`, `gzrd_read_ret`).  The callee environment `gzrdReadSpecs` now uses `gzrdRoomSpecS` for `gz_room`.
Still open in the bundle: `gzgetc`'s body VC, `gzread`, `gzfread` (these need a `ZlibInv` bridge for a step that
writes the caller's buffer, the read-side analogue of `gzra_invStep_of_apart` with an extra written block). -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

noncomputable def gzrdReadSpecSH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecE h userExt F L D
    (gzrd_read_decompArm h rfl D.sym_eq D.retTy_eq D.paramTys_eq D.variadic_eq
      (fun mS osS args _ hp => ⟨by
        show D.spec.pre mS osS args
        rw [D.pre_eq]; exact hp, fun rv m'' os'' hpo => by
        have hpo' : D.spec.post mS osS args rv m'' os'' := hpo
        rw [D.post_eq] at hpo'; exact hpo'⟩))
    (gzrd_read_decompArm h (cd := D.spec.toTermSpec.toCallContract) rfl D.sym_eq D.retTy_eq D.paramTys_eq
      D.variadic_eq
      (fun mS osS args hb hp => ⟨⟨hb rfl, by
        show D.spec.pre mS osS args
        rw [D.pre_eq]; exact hp⟩, fun rv m'' os'' hpo => by
        have hpo' : D.spec.post mS osS args rv m'' os'' := hpo
        rw [D.post_eq] at hpo'; exact hpo'⟩))

/-- `gz_read` closed, against the coherent post (weakening of `gzrdReadSpecSH`). -/
noncomputable def gzrdReadSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0) :=
  gzrdReadCohOfSH (gzrdReadSpecSH h userExt F L D)

end Zlib.Proof.GzreadRd
