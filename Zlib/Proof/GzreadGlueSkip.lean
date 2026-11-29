import Zlib.Proof.GzreadFetchClosed
import Zlib.Proof.GzreadRdSkipEof5

/-! # Glue check: `gz_skip` from this `gz_fetch` spec (`Zlib.Proof.GzreadGlueSkip`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

/-- `gzrdSkipSpecFull` accepts `gzFetchSpecCoh` as its `F` argument unchanged. -/
noncomputable def gzrGlueSkipSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCoh prog gEnv m0 os0) :=
  Zlib.Proof.GzreadRd.gzrdSkipSpecFull h userExt (gzFetchSpecCoh h userExt hi I2 D)

end Zlib.Proof.Gzread
