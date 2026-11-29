import Zlib.Proof.TreesFlushBlockFinal2

/-!
# The `trees.c` specification bundle (`Zlib.Proof.TreesBundle`)

`frozenTreesSpecs h userExt hHdrSmall : FrozenTreesSpecs prog gEnv m0 os0 userExt`, assembled from
`trInitSpec`, `trStoredBlockSpec'`, `trFlushBitsSpec'`, `trAlignSpec'`, `trFlushBlockSpec` and
`trTallySpec`. The only hypothesis beyond `InitLibzAllProps` is `TreesFlushBlock.HdrSmallObl`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees

noncomputable def frozenTreesSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : TreesFlushBlock.HdrSmallObl) : FrozenTreesSpecs prog gEnv m0 os0 userExt where
  _tr_init := TreesBuild.trInitSpec h userExt
  _tr_stored_block := TreesCore.trStoredBlockSpec' h userExt
  _tr_flush_bits := TreesCore.trFlushBitsSpec' h userExt
  _tr_align := TreesCore.trAlignSpec' h userExt
  _tr_flush_block := TreesFlushBlock.trFlushBlockSpec h userExt hHdrSmall
  _tr_tally := TreesTallyDetect.trTallySpec h userExt

end Zlib.Proof
