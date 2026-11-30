import Zlib.Proof.Deflate.Api.Prime.CopyLoop

/-!
# `deflatePrime`: `ContractSafe` from the two remaining copy-block segments
(`Zlib.Proof.DeflateApiPrimeCopyBody`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- `ContractSafe` for `deflatePrime`, given one copy iteration and the post-copy reset. -/
theorem deflatePrime_safe_of_body_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hbody : PrimeCopyBodySeg h userExt) (hexit : PrimeCopyExitSeg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflatePrime_contract :=
  deflatePrime_safe_of_loop h (primeCopyLoopSeg_of h userExt hbody hexit)

end Zlib.Proof.DeflateApi
