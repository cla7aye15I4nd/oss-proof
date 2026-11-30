import Zlib.Proof.Gzread.Fetch.Close3
import Zlib.Proof.Gzread.Fetch.Frame
import Zlib.Proof.Gzread.Fetch.Up

/-! # `gz_fetch`: the closed spec (`Zlib.Proof.GzreadFetchClosed`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

/-- `gz_fetch`, safe and terminating, against the coherent post. Parameters are only the callee specs
that are not yet closed: the inflate exports `hi`, `inflateInit2_` `I2`, and `gz_decomp` `D`. -/
noncomputable def gzFetchSpecCoh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (I2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzrFetchSpecCohN h userExt hi I2 D gzr_strmOutFrame gzr_decompStepUp

end Zlib.Proof.Gzread
