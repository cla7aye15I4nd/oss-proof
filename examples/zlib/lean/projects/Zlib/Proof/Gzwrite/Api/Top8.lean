import Zlib.Proof.Gzwrite.Api.Top7
import Zlib.Proof.Gzwrite.LowerAll
import Zlib.Proof.Deflate.Init.Top
import Zlib.Proof.Deflate.Reset.SafeCore

/-! # Round-11 bundle and the `FrozenGzwriteSpecs` producer (`Zlib.Proof.GzwriteApiTop8`)

`frozenGzwriteSpecsR11 h userExt D DP`: all of `FrozenGzwriteSpecs` from the frozen `deflate` spec `D`
(`DeflatePre` / `FrozenDeflatePost`) and the frozen `deflateParams` spec `DP` only.  The lower layer is consumed
through its `WF` variants (`deflate` against the frozen post; `GzwLFOHyp` / `GzwFinHyp` are projections of it:
`DeflateLastFlushOut` and `DeflateEntryNotFinish`, see `gzwDeflXOfWF`); `deflateInit2_` and `deflateReset` are the
closed internal specs (`gzwDeflateInit2Closed`, `deflateResetCoreSpec`); the two drop facts of `gzclose_w` are
`gzw_zeroDrop` / `gzw_compDrop`.
`gzwriteBundleProducer_of mkD mkDP`: the `BundleProducer`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr Zlib.Proof.Gzwrite

/-- The closed internal `deflateInit2_` spec against the frozen pre / post. -/
noncomputable def gzwDeflateInit2Closed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0) :=
  deflateInit2Spec2 h userExt (deflateInit2VC2_of_tail h userExt (di2Tail_of_tail2 h userExt
    (di2Tail2_of_tail3 h userExt (di2Tail3_of_tail4 h userExt (di2Tail4_of_tail5 h userExt
      (di2Tail5_of_tail6 h userExt (di2Tail6_of h userExt (di2Fail_holds h userExt)
        (di2Tail7_of h userExt (di2Tail8_of h userExt (di2Tail9_holds h userExt))))))))))

/-- **Round-11 bundle**: `FrozenGzwriteSpecs` from the frozen `deflate` and `deflateParams` specs only. -/
noncomputable def frozenGzwriteSpecsR11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0))
    (DP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0)) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  let hInit2 := gzwDeflateInit2Closed h userExt
  let R := deflateResetCoreSpec h userExt
  let Zc := gzZeroSpecCFRWF h userExt hInit2 D R
  let Cc := gzCompSpecC2WF h userExt hInit2 D R
  let CcR := gzCompSpecC2RWF h userExt hInit2 D R
  let IR := gzInitSpecCWrR h userExt hInit2
  let hCW := gzwaCloseWSpecR h userExt Zc Cc gzwa_zeroRest gzw_zeroDrop gzw_compDrop (gzwa_cw_sem h userExt)
  let hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract :=
    gzwa_gzprintf_safe h (gzwa_invStep gzwa_zlibInvGap)
      (gzwaPrintfSpecG h userExt IR Zc (gzVacateSpecCFRWF h userExt hInit2 D R))
  frozenGzwriteSpecsR3 h userExt (gzInitSpecCWr h userExt hInit2) Zc Cc (gzwwCompF Cc) IR CcR
    (gzVacateSpecCFWF h userExt hInit2 D R) hCW gzwa_writeRest gzwa_zeroRest gzwa_zlibInvGap
    (gzwaSetpSpecC h userExt Zc CcR DP gzwa_zeroRest)
    (gzwaPutcSpecF h userExt Zc CcR (gzwwWriteSpec h userExt gzwa_zeroRest IR Zc Cc) gzwa_zeroRest gzwa_writeRest
      (gzwa_putc_fast h (gzwa_putc_store h)))
    hgzprintf

/-- **The `FrozenGzwriteSpecs` producer** from the frozen `deflate` and `deflateParams` specs only. -/
noncomputable def gzwriteBundleProducer_of
    (mkD : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
      FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
        (DeflatePre prog gEnv m0 os0) (FrozenDeflatePost prog gEnv m0 os0))
    (mkDP : ∀ prog gEnv m0 os0, InitLibzAllProps prog gEnv m0 os0 → ∀ userExt : ExtHandler,
      FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
        (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0)) :
    Zlib.Proof.LibzSafety.BundleProducer FrozenGzwriteSpecs :=
  fun _ _ _ _ h userExt _ => frozenGzwriteSpecsR11 h userExt (mkD _ _ _ _ h userExt) (mkDP _ _ _ _ h userExt)

end Zlib.Proof.GzwriteApi
