import Zlib.Proof.Gzwrite.Api.Top4
import Zlib.Proof.Gzwrite.Api.Setp7
import Zlib.Proof.Gzwrite.Api.Putc7

/-! # Round-5 bundle (`Zlib.Proof.GzwriteApiTop5`)

`gzsetparams` closed: `gzwaSetpSpecC h userExt Zc Cc DP` (the `gzwaSetpSpecs` environment with `deflateParams`
against its frozen pre / post; segments `GzwriteApiSetp{,2..7}`, `GzwriteApiLvst`, `GzwriteApiDpInv`).
`gzputc` closed: `gzwaPutcSpecF h userExt Zc Cc Wc hW3 (gzwa_putc_fast h hW3 (gzwa_putc_store h))` over
`gzwaPutcSpecs` (`gzwaSpecs` plus the corrected `gz_write`; segments `GzwriteApiPutc{,2..7}`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr Zlib.Proof.Gzwrite

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))
    (DP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0))

theorem gzwaSetpSpecs_comp : (gzwaSetpSpecs h userExt Zc Cc DP).toContracts "gz_comp" = some Cc.spec.toCallContract := by
  have h1 : gzwaSetpSpecs h userExt Zc Cc DP "gz_comp" = some Cc.spec := by
    dsimp only [gzwaSetpSpecs, gzwaSpecs]
    rw [SpecEnv.insert_ne _ _ (by rw [DP.sym_eq]; decide)]
    exact Cc.insert_lookup _
  simp [SpecEnv.toContracts, h1]

theorem gzwaSetpSpecs_dp : (gzwaSetpSpecs h userExt Zc Cc DP).toContracts "deflateParams" =
    some DP.spec.toCallContract := by
  have h1 : gzwaSetpSpecs h userExt Zc Cc DP "deflateParams" = some DP.spec := DP.insert_lookup _
  simp [SpecEnv.toContracts, h1]

/-- **`gzsetparams` body spec, closed.** -/
noncomputable def gzwaSetpSpecC (HZr : GzwaZeroRestHyp prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzsetparams
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  gzwaSetpSpec h userExt Zc Cc DP HZr
    (gzwa_setp_tail3 h Cc DP (gzwaSetpSpecs_comp h userExt Zc Cc DP) (gzwaSetpSpecs_dp h userExt Zc Cc DP)
      (gzwa_setp_dp h (gzwa_setp_dpPost h)))

end

/-- **Round-5 bundle.** -/
noncomputable def frozenGzwriteSpecsR5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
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
    (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (HZr : GzwaZeroRestHyp prog gEnv m0 os0)
    (hW10 : GzwaZlibInvGap prog gEnv m0 os0)
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsR3 h userExt (gzInitSpecCWr h userExt hInit2) (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin)
    (gzCompSpecC2 h userExt hInit2 D R hLFO hFin) (gzwwCompF (gzCompSpecC2 h userExt hInit2 D R hLFO hFin))
    (gzInitSpecCWrR h userExt hInit2) (gzCompSpecC2R h userExt hInit2 D R hLFO hFin)
    (gzVacateSpecCF h userExt hInit2 D R hLFO hFin) hCW HWr HZr hW10
    (gzwaSetpSpecC h userExt (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin) (gzCompSpecC2R h userExt hInit2 D R hLFO hFin) DP HZr)
    (gzwaPutcSpecF h userExt (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin) (gzCompSpecC2R h userExt hInit2 D R hLFO hFin)
      (gzwwWriteSpec h userExt HZr (gzInitSpecCWrR h userExt hInit2) (gzZeroSpecCFR h userExt hInit2 D R hLFO hFin)
        (gzCompSpecC2 h userExt hInit2 D R hLFO hFin)) HZr HWr (gzwa_putc_fast h (gzwa_putc_store h))) hgzprintf

/-- **Round-7 bundle**: `frozenGzwriteSpecsR5` with `hW10 := gzwa_zlibInvGap` and `HWr := gzwa_writeRest` (the
`gz_write` post re-establishes the rest point; `gz_init` / `gz_comp` rest points from the lower layer's R specs
`gzInitSpecCWrR` / `gzCompSpecC2R` / `gzZeroSpecCFR`, `gzwa_zeroRest`).  Remaining: `hCW`, `hgzprintf`. -/
noncomputable def frozenGzwriteSpecsR7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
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
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsR5 h userExt hInit2 D R DP hLFO hFin gzwa_writeRest gzwa_zeroRest gzwa_zlibInvGap hCW hgzprintf

/-- **Round-8 bundle** (the `gz_write` / `gzvprintf` fields are gone from `FrozenGzwriteSpecs`): the six public
write functions from the deflate specs only; remaining `hCW` (the `gzclose_w` field, open tail
`GzwaCloseWTail3HypC`) and `hgzprintf` (open: `gzvprintf` from `GzwaVprintfTail11HypC` on, and `gzprintf`). -/
noncomputable def frozenGzwriteSpecsR8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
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
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsR7 h userExt hInit2 D R DP hLFO hFin hCW hgzprintf

end Zlib.Proof.GzwriteApi
