import Zlib.Proof.GzwriteApiTop4
import Zlib.Proof.GzwriteApiSetp7
import Zlib.Proof.GzwriteApiPutc7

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
      (GzZeroPre prog gEnv m0 os0) (GzZeroPostC prog gEnv m0 os0))
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0))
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
noncomputable def gzwaSetpSpecC (HL : GzwaLowerRest prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzsetparams
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32I32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) :=
  gzwaSetpSpec h userExt Zc Cc DP HL.1
    (gzwa_setp_tail3 h Cc DP (gzwaSetpSpecs_comp h userExt Zc Cc DP) (gzwaSetpSpecs_dp h userExt Zc Cc DP)
      (gzwa_setp_dp h (gzwa_setp_dpPost h)) HL.2)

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
    (HPT : GzwaFrozenWriteTightHyp prog gEnv m0 os0) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (HL : GzwaLowerRest prog gEnv m0 os0)
    (hW10 : GzwaZlibInvGap prog gEnv m0 os0)
    (hVP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzvprintf
      (GzVprintfPre prog gEnv m0 os0) (FrozenGzVprintfPost prog gEnv m0 os0))
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsR3 h userExt (gzInitSpecCWr h userExt hInit2) (gzZeroSpecCF h userExt hInit2 D R hLFO hFin)
    (gzCompSpecC2 h userExt hInit2 D R hLFO hFin) (gzwwCompF (gzCompSpecC2 h userExt hInit2 D R hLFO hFin))
    (gzVacateSpecCF h userExt hInit2 D R hLFO hFin) hVP hCW HPT HWr HL hW10
    (gzwaSetpSpecC h userExt (gzZeroSpecCF h userExt hInit2 D R hLFO hFin) (gzCompSpecC2 h userExt hInit2 D R hLFO hFin) DP HL)
    (gzwaPutcSpecF h userExt (gzZeroSpecCF h userExt hInit2 D R hLFO hFin) (gzCompSpecC2 h userExt hInit2 D R hLFO hFin)
      (gzwwWriteSpec h userExt (gzInitSpecCWr h userExt hInit2) (gzZeroSpecCF h userExt hInit2 D R hLFO hFin)
        (gzCompSpecC2 h userExt hInit2 D R hLFO hFin)) HL.1 HWr (gzwa_putc_fast h (gzwa_putc_store h))) hgzprintf

/-- **Round-6 bundle**: `frozenGzwriteSpecsR5` with the invariant gap discharged by `ZlibInv`
(`gzwa_zlibInvGap`: `StreamsApartStrerror`, per-handle `GzWriteRest`); no `hW3`, no `hW10`.  Remaining:
`HPT` (frozen `gz_write` field pre lacks the rest point), `HWr` (`gz_write` ends at a rest point), `HL`
(lower-layer rest points after `gz_zero` / `gz_comp` with `size = 0`), `hVP`, `hCW`, `hgzprintf`. -/
noncomputable def frozenGzwriteSpecsR6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet}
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
    (HPT : GzwaFrozenWriteTightHyp prog gEnv m0 os0) (HWr : GzwaWriteRestHyp prog gEnv m0 os0)
    (HL : GzwaLowerRest prog gEnv m0 os0)
    (hVP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzvprintf
      (GzVprintfPre prog gEnv m0 os0) (FrozenGzVprintfPost prog gEnv m0 os0))
    (hCW : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzclose_w
      (GzCloseWPre prog gEnv m0 os0) (FrozenGzCloseWPost prog gEnv m0 os0))
    (hgzprintf : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzprintf_contract) :
    FrozenGzwriteSpecs prog gEnv m0 os0 userWrite userExt :=
  frozenGzwriteSpecsR5 h userExt hInit2 D R DP hLFO hFin HPT HWr HL gzwa_zlibInvGap hVP hCW hgzprintf

end Zlib.Proof.GzwriteApi
