import Zlib.Proof.Gzwrite.Api.Top5
import Zlib.Proof.Gzwrite.Api.Printf3

/-! # Round-9 bundle (`Zlib.Proof.GzwriteApiTop6`)

`gzvprintf` closed (`gzwa_vprintf_vcClosed`, segments `GzwriteApiVprintf{2..15}`, `gz_vacate` against the lower
layer's `gzVacateSpecCFR`), lifted to the public-function shape (`gzwaVprintfSpecG`, `GzwriteApiPrintf`);
`gzprintf` closed (`gzwaPrintfSpecG`, `gzwa_gzprintf_safe`, `GzwriteApiPrintf{2,3}`).  Remaining: `hCW`.

Open points of the `gzclose_w` tail (`GzwaCloseWTail3HypC`, after `gz_comp(state, Z_FINISH)`): the callee
environment needs `deflateEnd` (`deflateEndSpec`, `DeflateEndLivePre`) and `close` (`closeSpec`); the effect
summary `GzwaCwEff` must be relaxed in two places before the tail can be closed: blocks allocated by the
`gz_comp` step (a `size = 0` handle runs `gz_init`) are modified and then freed, so the modified set is
`gw.ownedList ∪ {fresh}`, not `gw.ownedList`; and a failing write inside `gz_comp` may install a new `strerror`
buffer, so `os'.strerrorBlk = os.strerrorBlk` cannot be kept (the removal lemma `gzwa_zlibInv_remove_gz` then
needs the apartness argument of `gzwa_zlibInvGap`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr Zlib.Proof.Gzwrite

/-- `gzprintf_safe` from the deflate specs only. -/
theorem gzwa_gzprintf_closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract :=
  gzwa_gzprintf_safe h (gzwa_invStep gzwa_zlibInvGap)
    (gzwaPrintfSpecG h userExt (gzInitSpecCWrR h userExt hInit2) (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin)
      (gzVacateSpecCFR h userExt hInit2 D R hLFO hFin))

/-- **Round-9 bundle**: all eight public write functions but `gzclose_w` from the deflate specs; remaining `hCW`. -/
noncomputable def frozenGzwriteSpecsR9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (DP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0)) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsR7 h userExt hInit2 D R DP hLFO hFin hCW (gzwa_gzprintf_closed h userExt hInit2 D R hLFO hFin)

end Zlib.Proof.GzwriteApi
