import Zlib.Proof.GzreadRdLoop30
import Zlib.Proof.GzreadApiGetc_

/-! # The `FrozenGzreadSpecs` bundle from this layer (`Zlib.Proof.GzreadApiBundle`)

Proved here or below: `gz_room` (`gzRoomSpec`), `gz_skip_have` (`gzSkipHaveSpec`; coherent `gzrdSkipHaveSpecCoh`),
`gz_skip` (`gzrdSkipSpecFull`), `gzdirect` (`gzra_gzdirect_safe`, from the coherent `gz_look` and W10),
`gz_read` with its loop dispatch, `eof` arm, `gz_fetch` arm, back edge and exit (tail and post) proved
(`gzrdReadSpecA`, hypotheses `RdS`/`RdT` = `GzrdReadArms` in both modes: overflow, copy, `COPY`, `GZIP` arms), `gzgetc_` (`gzra_gzgetc__safe`, from `gzgetc`'s body VC), `gzgetc` from its body VC (`gzra_gzgetc_safeOfVC`).
Remaining named hypotheses: W10 (`hW10`), `RdS`/`RdT`, the body VC `VG` of `gzgetc`,
`gzclose_r` (`CR`, `H_gzclose_r`), and the `ContractSafe` of `gzread`, `gzfread`, `gzungetc`, `gzgets`.
Lower layer: the frozen field types of `gz_load`, `gz_avail`, `gz_look`, `gz_decomp`, `gz_fetch`, and the coherent
`gz_fetch`, `gz_load`, `gz_decomp`, `gz_look` specs consumed by this layer. -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzwriteApi

/-- `FrozenGzreadSpecs` from the lower layer and the remaining named hypotheses. -/
noncomputable def frozenGzreadSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userWrite : BlockSet) (userExt : ExtHandler)
    -- lower layer, frozen field types
    (LD : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPost prog gEnv m0 os0))
    (AV : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPost prog gEnv m0 os0))
    (LK : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (FrozenGzLookPost prog gEnv m0 os0))
    (DC : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPost prog gEnv m0 os0))
    (FT : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPost prog gEnv m0 os0))
    -- lower layer, coherent forms
    (FTc : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (LDc : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (DCc : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (LKc : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (Zlib.Proof.FrozenGzLookPostCoh prog gEnv m0 os0))
    -- W10 (shared with the write layer): no stream cell of the view is the current `strerror` buffer
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    -- `gz_read`: the rest of one loop iteration after `n = gz_room(state, n);`, both modes
    (RdS : GzrdReadArms false prog (gzrdReadSpecs h userExt FTc LDc DCc).toContracts gEnv m0 os0)
    (RdT : GzrdReadArms true prog (gzrdReadSpecs h userExt FTc LDc DCc).toTermSpecs.toContracts gEnv m0 os0)
    -- `gzgetc`: its body VC against `GzraPre` / `GzraPost` (`gzgetc_` follows from it)
    (specsG : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (VG : vcFnSafeSplit prog zlibPointerConfig specsG gzreadTU_fn_gzgetc
      (annotateCStmt {} gzreadTU_fn_gzgetc.body) (annotateCStmt {} gzreadTU_fn_gzgetc.body)
      (GzraPre prog gEnv m0 os0) (GzraPost gzraRetI32 prog gEnv m0 os0))
    -- unfinished functions of this layer
    (CR : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0))
    (H_gzread : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzread_contract)
    (H_gzfread : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzfread_contract)
    (H_gzungetc : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract)
    (H_gzgets : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract)
    (H_gzclose_r : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_r_contract) :
    FrozenGzreadSpecs prog gEnv m0 os0 userWrite userExt where
  gzread_safe := H_gzread
  gzfread_safe := H_gzfread
  gzgetc_safe := gzra_gzgetc_safeOfVC h hW10 VG
  gzgetc__safe := gzra_gzgetc__safe h hW10 specsG VG
  gzungetc_safe := H_gzungetc
  gzgets_safe := H_gzgets
  gzdirect_safe := gzra_gzdirect_safe h hW10 LKc
  gzclose_r_safe := H_gzclose_r
  gzclose_r := CR
  gz_load := LD
  gz_avail := AV
  gz_room := gzRoomSpec h userExt
  gz_look := LK
  gz_decomp := DC
  gz_fetch := FT
  gz_skip_have := gzSkipHaveSpec h userExt
  gz_skip := gzrdSkipSpecFrozen (gzrdSkipSpecFull h userExt FTc)
  gz_read := gzrdReadSpecFrozen (gzrdReadSpecA h userExt FTc LDc DCc RdS RdT)

end Zlib.Proof.GzreadApi
