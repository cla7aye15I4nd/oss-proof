import Zlib.Proof.Gzwrite.Api.Top6
import Zlib.Proof.Gzwrite.Api.Close.W11
import Zlib.Proof.Libz.Safety

/-! # Round-10 bundle and the `FrozenGzwriteSpecs` producer (`Zlib.Proof.GzwriteApiTop7`)

`frozenGzwriteSpecsR10`: all of `FrozenGzwriteSpecs` from the deflate-side inputs and two facts of the lower
layer's `gz_zero` / `gz_comp` posts (`GzwaZeroDropHyp`, `GzwaCompDropHyp`: blocks of the handle dropped from the
witness by the step are freed, which `gzclose_w`'s frozen post "every block of the handle gone" needs).  The
`gzclose_w` tail is closed: VC `GzwriteApiCloseW5..8`, semantics `GzwriteApiCloseW9..11`.
`gzwriteBundleProducer_ofR10`: the `BundleProducer` in the style of `gzreadBundleProducer_of` (superseded by
`GzwriteApiTop8.gzwriteBundleProducer_of`, which takes only the frozen `deflate` / `deflateParams` specs). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr Zlib.Proof.Gzwrite

/-- **`gzclose_w_safe`** from the deflate specs and the two drop facts. -/
theorem gzwa_gzclose_w_safeR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hInit2 : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (hLFO : GzwLFOHyp prog gEnv m0 os0) (hFin : GzwFinHyp prog gEnv m0 os0)
    (HZD : GzwaZeroDropHyp prog gEnv m0 os0) (HCD : GzwaCompDropHyp prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_w_contract :=
  gzwa_gzclose_w_safeC h (gzwaCloseWSpecR h userExt (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin)
    (gzCompSpecC2 h userExt hInit2 D R hLFO hFin) gzwa_zeroRest HZD HCD (gzwa_cw_sem h userExt))

/-- **Round-10 bundle.** -/
noncomputable def frozenGzwriteSpecsR10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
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
    (HZD : GzwaZeroDropHyp prog gEnv m0 os0) (HCD : GzwaCompDropHyp prog gEnv m0 os0) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsR9 h userExt hInit2 D R DP hLFO hFin
    (gzwaCloseWSpecR h userExt (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin)
      (gzCompSpecC2 h userExt hInit2 D R hLFO hFin) gzwa_zeroRest HZD HCD (gzwa_cw_sem h userExt))

/-- **The `FrozenGzwriteSpecs` producer** from the deflate-side inputs and the two drop facts. -/
noncomputable def gzwriteBundleProducer_ofR10
    (mkInit2 : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
      FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
        (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0))
    (mkD : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
      FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
        (DeflatePre prog gEnv m0 os0) (DeflatePostW prog gEnv m0 os0))
    (mkR : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
      FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
        (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (mkDP : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
      FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
        (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0))
    (mkLFO : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → GzwLFOHyp prog gEnv m0 os0)
    (mkFin : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → GzwFinHyp prog gEnv m0 os0)
    (mkZD : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → GzwaZeroDropHyp prog gEnv m0 os0)
    (mkCD : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → GzwaCompDropHyp prog gEnv m0 os0) :
    Zlib.Proof.LibzSafety.BundleProducer FrozenGzwriteSpecs :=
  fun _ _ _ _ h userExt _ =>
    frozenGzwriteSpecsR10 h userExt (mkInit2 _ _ _ _ h userExt) (mkD _ _ _ _ h userExt) (mkR _ _ _ _ h userExt)
      (mkDP _ _ _ _ h userExt) (mkLFO _ _ _ _ h) (mkFin _ _ _ _ h) (mkZD _ _ _ _ h) (mkCD _ _ _ _ h)

end Zlib.Proof.GzwriteApi
