import Zlib.Proof.GzwriteInitInFail
import Zlib.Proof.GzwriteInitOutFail
import Zlib.Proof.GzwriteInitDirect
import Zlib.Proof.GzwriteInitDirWire

/-! # `gz_init`: the spec from the `deflateInit2` obligation only (`Zlib.Proof.GzwriteInitSpec2`)

`gzInitSpec2`: the `gz_init` field of `FrozenGzwriteSpecs` (frozen `GzInitPre` / `FrozenGzInitPost`) from `h`,
`userExt`, the frozen `deflateInit2_` field and the single remaining obligation `GzInitDeflHyp`
(the `deflateInit2_` pre at the call, its failure branch and the compressed-mode success return). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

noncomputable def gzInitSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (HD : GzInitDeflHyp (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzInitSpecs h userExt D)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) (FrozenGzInitPost prog gEnv m0 os0) :=
  gzInitSpecW h userExt D (gzInitInFailSem_holds h) (gzInitOutFail_holds h userExt D)
    (gzInitDirRest_of h userExt D HD) (gzInitDirectRet_holds h)

end Zlib.Proof
