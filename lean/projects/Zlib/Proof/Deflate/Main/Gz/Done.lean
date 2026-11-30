import Zlib.Proof.Deflate.Main.Gz.XB4

/-!
# `deflate()` gzip header states — hypothesis-free (`Zlib.Proof.DeflateMainGzDone`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

/-- `DMGzStates2E` with no hypotheses: the EXTRA loop body and tail are proved. -/
theorem dmGzStates2E_proved0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMGzStates2E h userExt B :=
  dmGzStates2E_proved h userExt B (dmGzXBody_of h userExt B) (dmGzXFin_of h userExt B)

end Zlib.Proof.DeflateMainGz
