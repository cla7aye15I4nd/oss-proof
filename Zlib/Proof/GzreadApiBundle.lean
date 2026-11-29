import Zlib.Proof.GzreadRdReadSpec

/-! # The `FrozenGzreadSpecs` bundle from this layer (`Zlib.Proof.GzreadApiBundle`)

Proved here or below: `gz_room` (`gzRoomSpec`), `gz_skip_have` (`gzSkipHaveSpec`; coherent form
`gzrdSkipHaveSpecCoh`), `gz_skip` (`gzrdSkipSpecFull`, coherent; frozen via `gzrdSkipSpecFrozen`).
Parameters: the lower-layer specs (`gz_load`, `gz_avail`, `gz_look`, `gz_decomp`, `gz_fetch` in their frozen field
types, and `gz_fetch` against the coherent `FrozenGzFetchPostCoh`, as `gzrFetchSpecCoh` provides it), and, as named
hypotheses, every function of this layer that is not finished yet: `gz_read` (only its loop-and-tail VC
`GzrdReadLoopObl` in both modes; declarations, `len == 0`, the `gz_skip` call and `got = err = 0` are proved), `gzclose_r` and the eight public
`ContractSafe` statements. -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd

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
    -- lower layer, coherent `gz_fetch` (consumed by `gz_skip`)
    (FTc : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    -- unfinished functions of this layer
    (LDc : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (DCc : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    -- `gz_read`: the loop and tail VC (loop annotation still to be chosen), both modes
    (invS invT : SymState → Nat → SymState → Prop) (measS measT : SymState → Nat)
    (RdLS : GzrdReadLoopObl false prog (gzrdReadSpecs h userExt FTc LDc DCc).toContracts gEnv m0 os0 invS measS)
    (RdLT : GzrdReadLoopObl true prog (gzrdReadSpecs h userExt FTc LDc DCc).toTermSpecs.toContracts gEnv m0 os0
      invT measT)
    (CR : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gzclose_r
      (GzCloseRPre prog gEnv m0 os0) (FrozenGzCloseRPost prog gEnv m0 os0))
    (H_gzread : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzread_contract)
    (H_gzfread : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzfread_contract)
    (H_gzgetc : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc_contract)
    (H_gzgetc_ : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc__contract)
    (H_gzungetc : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzungetc_contract)
    (H_gzgets : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract)
    (H_gzdirect : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzdirect_contract)
    (H_gzclose_r : ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzclose_r_contract) :
    FrozenGzreadSpecs prog gEnv m0 os0 userWrite userExt where
  gzread_safe := H_gzread
  gzfread_safe := H_gzfread
  gzgetc_safe := H_gzgetc
  gzgetc__safe := H_gzgetc_
  gzungetc_safe := H_gzungetc
  gzgets_safe := H_gzgets
  gzdirect_safe := H_gzdirect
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
  gz_read := gzrdReadSpecFrozen (gzrdReadSpecL h userExt FTc LDc DCc invS invT measS measT RdLS RdLT)

end Zlib.Proof.GzreadApi
