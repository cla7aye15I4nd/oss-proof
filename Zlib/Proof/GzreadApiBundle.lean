import Zlib.Proof.GzreadRdLoop59
import Zlib.Proof.GzreadApiGetcC
import Zlib.Proof.GzreadApiDirect6
import Zlib.Proof.GzreadDcGlue
import Zlib.Proof.GzreadLookClosed
import Zlib.Proof.GzreadAvailSpecC
import Zlib.Proof.GzreadApiFrozenDC
import Zlib.Proof.GzreadApiFread3
import Zlib.Proof.GzreadApiRead7
import Zlib.Proof.GzreadApiGetcW6
import Zlib.Proof.InflateMainSafeClosed

/-! # The `FrozenGzreadSpecs` bundle from this layer (`Zlib.Proof.GzreadApiBundle`)

Closed and used here: `gz_room` (`gzRoomSpec`), `gz_skip_have` (`gzSkipHaveSpec`), `gz_skip` (`gzrdSkipSpecFull`),
`gz_read` (`gzrdReadSpec`), `gzdirect` (`gzra_gzdirect_safeA`), the lower layer `gz_load`
(`gzLoadSpecC` / `gzLoadSpecFrozen`), `gz_avail` (`gzAvailSpecClosedF`), `gz_look`
(`gzLookSpecCoh` / `gzLookSpecClosedF`), `gz_decomp` / `gz_fetch` against their coherent posts
(`gzdDecompSpecF` / `gzdFetchSpecF`, `inflate` from `hi`; frozen types by `gzraDecompSpecFrozen` /
`gzraFetchSpecFrozen`).
Discharged after the gz spec pass, phase 1: `hErr` (`gzraErrRange`), `hW10` (`gzraW10`).
Remaining hypotheses: `hi` (inflate exports),
(R15's clause `skip ≠ 0 → x.have = 0` is now `GzReadRest` in `ZlibInv`: `gzgetc` / `gzgetc_` read it at entry
(`GzraPreR`) and every public read function re-establishes it at exit (`GzraPostR` / `GzraPostWR`)), `gzread`'s `zstrerror()` (`hEr`, finding R16: the
readability of `errno` is not part of `LibGlobalsOk`), `gzclose_r` (`CR`, `H_gzclose_r`), and the
`ContractSafe` of `gzungetc`, `gzgets` (lower agent). `gzfread` is closed (`gzra_gzfread_safe`). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadDc

/-- `gz_read`, closed, against its coherent post (callees `gz_fetch` / `gz_load` / `gz_decomp` closed). -/
noncomputable abbrev gzraReadSpecFull {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) (hErr : GzdErrRange prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzrdReadSpecSH h userExt (gzdFetchSpecF h userExt hi hErr) (gzLoadSpecC h userExt) (gzdDecompSpecF h userExt hi hErr)

/-- The `err`-range clause of `gz_decomp` (from the `GzStateInvBase` range conjunct). -/
theorem gzraErrRange {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : GzdErrRange prog gEnv m0 os0 :=
  fun _ _ _ _ hp he => GzStateInvBase.errRange hp.2.1 he

/-- W10 (from the `StreamsApartStrerror` conjunct of `ZlibInv`). -/
theorem gzraW10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os :=
  fun _ _ _ _ hInv => hInv.strerrorApart

/-- `FrozenGzreadSpecs` from the closed lower layer and the remaining named hypotheses. -/
noncomputable def frozenGzreadSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userWrite : BlockSet) (userExt : ExtHandler)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    -- unfinished functions
    (CR : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0))
    -- R16: the `errno` cell holds an `int` at every library-valid state (`zstrerror()` in `gzread`)
    (hEr : GzraErrnoReadable prog gEnv m0 os0)
    (H_gzungetc : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract)
    (H_gzgets : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract)
    (H_gzclose_r : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_r_contract) :
    FrozenGzreadSpecs prog gEnv m0 os0 userWrite userExt where
  gzread_safe := gzra_gzread_safe h gzraW10 (gzraReadSpecFull h userExt hi gzraErrRange) hEr
  gzfread_safe := gzra_gzfread_safe h gzraW10 (gzraReadSpecFull h userExt hi gzraErrRange)
  gzgetc_safe := gzra_gzgetc_safeW h gzraW10 (gzraReadSpecFull h userExt hi gzraErrRange)
  gzgetc__safe := gzra_gzgetc__safeW h gzraW10 (gzraReadSpecFull h userExt hi gzraErrRange)
  gzungetc_safe := H_gzungetc
  gzgets_safe := H_gzgets
  gzdirect_safe := gzra_gzdirect_safeA h gzraW10 (Zlib.Proof.Gzread.gzLookSpecCoh h userExt hi (Zlib.Proof.Gzread.gzrI2 hi))
  gzclose_r_safe := H_gzclose_r
  gzclose_r := CR
  gz_load := gzLoadSpecFrozen h userExt
  gz_avail := gzAvailSpecClosedF h userExt
  gz_room := gzRoomSpec h userExt
  gz_look := Zlib.Proof.Gzread.gzLookSpecClosedF h userExt hi (Zlib.Proof.Gzread.gzrI2 hi)
  gz_decomp := gzraDecompSpecFrozen (gzdDecompSpecF h userExt hi gzraErrRange)
  gz_fetch := gzraFetchSpecFrozen (gzdFetchSpecF h userExt hi gzraErrRange)
  gz_skip_have := gzSkipHaveSpec h userExt
  gz_skip := gzrdSkipSpecFrozen (gzrdSkipSpecFull h userExt (gzdFetchSpecF h userExt hi gzraErrRange))
  gz_read := gzrdReadSpecFrozen (gzrdReadCohOfSH (gzraReadSpecFull h userExt hi gzraErrRange))

section Closed
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userWrite : BlockSet} {userExt : ExtHandler}

/-- `gz_read`, closed with only the initial-state assumption (`inflate` closed). -/
noncomputable abbrev gzraReadSpec0 (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0) :=
  gzraReadSpecFull h userExt (userWrite := fun _ => False)
    (Zlib.Proof.InflateMain.frozenInflateExportSpecs h (fun _ => False) userExt) gzraErrRange

/-- **`gzread`** from `h` and the readability of `errno` at the `zstrerror()` of its tail (R16). -/
theorem gzra_gzread_safe0 (h : InitLibzAllProps prog gEnv m0 os0) (hEr : GzraErrnoReadable prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzread_contract :=
  gzra_gzread_safe h gzraW10 (gzraReadSpec0 h userExt) hEr

theorem gzra_gzfread_safe0 (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzfread_contract :=
  gzra_gzfread_safe h gzraW10 (gzraReadSpec0 h userExt)

theorem gzra_gzgetc_safe0 (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc_contract :=
  gzra_gzgetc_safeW h gzraW10 (gzraReadSpec0 h userExt)

theorem gzra_gzgetc__safe0 (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc__contract :=
  gzra_gzgetc__safeW h gzraW10 (gzraReadSpec0 h userExt)

theorem gzra_gzdirect_safe0 (h : InitLibzAllProps prog gEnv m0 os0) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzdirect_contract :=
  gzra_gzdirect_safeA h gzraW10 (Zlib.Proof.Gzread.gzLookSpecCoh h userExt
    (Zlib.Proof.InflateMain.frozenInflateExportSpecs h (fun _ => False) userExt)
    (Zlib.Proof.Gzread.gzrI2 (Zlib.Proof.InflateMain.frozenInflateExportSpecs h (fun _ => False) userExt)))

end Closed

end Zlib.Proof.GzreadApi
