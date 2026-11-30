import Zlib.Proof.Gzread.Fetch.Closed
import Zlib.Proof.Inflate.Init2PostW

/-! # `gz_look` / `gz_fetch` with `inflateInit2_` instantiated from the frozen inflate exports
(`Zlib.Proof.GzreadSpecs0`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

/-- The frozen `inflateInit2_` spec against `GzrInflateInit2PostW` (equivalent to `FrozenInflateInit2Post`). -/
noncomputable def gzrI2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {userWrite : BlockSet} (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflateInit2_
      (InflateInit2Pre prog gEnv m0 os0) (GzrInflateInit2PostW prog gEnv m0 os0) :=
  { hi.inflateInit2_ with
    post_eq := hi.inflateInit2_.post_eq.trans (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      funext fun _ => funext fun _ => propext ⟨FrozenInflateInit2Post.toGzrW, fun h => h.1⟩) }

/-- `gz_look`, safe and terminating, against the coherent post; callee parameter `hi` only. -/
noncomputable def gzLookSpecCoh0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) :=
  gzLookSpecCoh h userExt hi (gzrI2 hi)

/-- `gz_fetch`, safe and terminating, against the coherent post; callee parameters `hi`, `D`. -/
noncomputable def gzFetchSpecCoh0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzFetchSpecCoh h userExt hi (gzrI2 hi) D

end Zlib.Proof.Gzread
