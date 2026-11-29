import Zlib.Proof.GzreadRdLoop59
import Zlib.Proof.GzreadApiGetcC
import Zlib.Proof.GzreadApiDirect6
import Zlib.Proof.GzreadDcGlue
import Zlib.Proof.GzreadLookClosed
import Zlib.Proof.GzreadAvailSpecC
import Zlib.Proof.GzreadApiFrozenDC
import Zlib.Proof.GzreadApiFread3
import Zlib.Proof.GzreadApiRead7

/-! # The `FrozenGzreadSpecs` bundle from this layer (`Zlib.Proof.GzreadApiBundle`)

Closed and used here: `gz_room` (`gzRoomSpec`), `gz_skip_have` (`gzSkipHaveSpec`), `gz_skip` (`gzrdSkipSpecFull`),
`gz_read` (`gzrdReadSpec`), `gzdirect` (`gzra_gzdirect_safeA`), the lower layer `gz_load`
(`gzLoadSpecC` / `gzLoadSpecFrozen`), `gz_avail` (`gzAvailSpecClosedF`), `gz_look`
(`gzLookSpecCoh` / `gzLookSpecClosedF`), `gz_decomp` / `gz_fetch` against their coherent posts
(`gzdDecompSpecF` / `gzdFetchSpecF`, `inflate` from `hi`; frozen types by `gzraDecompSpecFrozen` /
`gzraFetchSpecFrozen`).
Remaining hypotheses: `hi` (inflate exports), `hErr` (the `err`-range clause of `gz_decomp`), `hW10`,
`gzgetc`'s body VC (`VG`, gives `gzgetc` and `gzgetc_`; blocked by finding R15: the fast path needs
`skip ≠ 0 → x.have = 0`, not part of `GzStateInv`), `gzread`'s `zstrerror()` (`hEr`, finding R16: the
readability of `errno` is not part of `LibGlobalsOk`), `gzclose_r` (`CR`, `H_gzclose_r`), and the
`ContractSafe` of `gzungetc`, `gzgets` (lower agent). `gzfread` is closed (`gzra_gzfread_safe`). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzwriteApi Zlib.Proof.GzreadDc

/-- `gz_read`, closed, against its coherent post (callees `gz_fetch` / `gz_load` / `gz_decomp` closed). -/
noncomputable abbrev gzraReadSpecFull {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {userWrite : BlockSet}
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt) (hErr : GzdErrRange prog gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0) :=
  gzrdReadSpec h userExt (gzdFetchSpecF h userExt hi hErr) (gzLoadSpecC h userExt) (gzdDecompSpecF h userExt hi hErr)

/-- `FrozenGzreadSpecs` from the closed lower layer and the remaining named hypotheses. -/
noncomputable def frozenGzreadSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userWrite : BlockSet) (userExt : ExtHandler)
    (hi : FrozenInflateExportSpecs prog gEnv m0 os0 userWrite userExt)
    (hErr : GzdErrRange prog gEnv m0 os0)
    -- W10 (shared with the write layer): no stream cell of the view is the current `strerror` buffer
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    -- `gzgetc`: its body VC (stack slot `buf`) against `GzraPre` / `GzraPost` (`gzgetc_` follows from it)
    (specsG : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (VG : GzraGetcVC prog gEnv m0 os0 specsG)
    -- unfinished functions
    (CR : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0))
    -- R16: the `errno` cell holds an `int` at every library-valid state (`zstrerror()` in `gzread`)
    (hEr : GzraErrnoReadable prog gEnv m0 os0)
    (H_gzungetc : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract)
    (H_gzgets : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract)
    (H_gzclose_r : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_r_contract) :
    FrozenGzreadSpecs prog gEnv m0 os0 userWrite userExt where
  gzread_safe := gzra_gzread_safe h hW10 (gzraReadSpecFull h userExt hi hErr) hEr
  gzfread_safe := gzra_gzfread_safe h hW10 (gzraReadSpecFull h userExt hi hErr)
  gzgetc_safe := gzra_gzgetc_safeC h hW10 specsG VG
  gzgetc__safe := gzra_gzgetc__safeC h hW10 specsG VG
  gzungetc_safe := H_gzungetc
  gzgets_safe := H_gzgets
  gzdirect_safe := gzra_gzdirect_safeA h hW10 (Zlib.Proof.Gzread.gzLookSpecCoh h userExt hi (Zlib.Proof.Gzread.gzrI2 hi))
  gzclose_r_safe := H_gzclose_r
  gzclose_r := CR
  gz_load := gzLoadSpecFrozen h userExt
  gz_avail := gzAvailSpecClosedF h userExt
  gz_room := gzRoomSpec h userExt
  gz_look := Zlib.Proof.Gzread.gzLookSpecClosedF h userExt hi (Zlib.Proof.Gzread.gzrI2 hi)
  gz_decomp := gzraDecompSpecFrozen (gzdDecompSpecF h userExt hi hErr)
  gz_fetch := gzraFetchSpecFrozen (gzdFetchSpecF h userExt hi hErr)
  gz_skip_have := gzSkipHaveSpec h userExt
  gz_skip := gzrdSkipSpecFrozen (gzrdSkipSpecFull h userExt (gzdFetchSpecF h userExt hi hErr))
  gz_read := gzrdReadSpecFrozen (gzraReadSpecFull h userExt hi hErr)

end Zlib.Proof.GzreadApi
