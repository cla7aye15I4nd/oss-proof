import Zlib.Proof.Gzread.Specs0
import Zlib.Proof.Gzread.Rd.Skip.Eof5

/-! # Glue check: `gz_skip` from this `gz_fetch` spec (`Zlib.Proof.GzreadGlueSkip`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

/-- `gzrdSkipSpecFull` accepts `gzFetchSpecCoh` as its `F` argument unchanged. -/
noncomputable def gzrGlueSkipSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCoh prog gEnv m0 os0) :=
  Zlib.Proof.GzreadRd.gzrdSkipSpecFull h userExt (gzFetchSpecCoh0 h userExt hi D)

end Zlib.Proof.Gzread
