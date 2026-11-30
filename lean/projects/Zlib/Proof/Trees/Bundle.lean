import Zlib.Proof.Trees.FibFlush

/-!
# The `trees.c` specification bundle (`Zlib.Proof.TreesBundle`)

`frozenTreesSpecs h userExt : FrozenTreesSpecs prog gEnv m0 os0 userExt`, assembled from
`trInitSpec`, `trStoredBlockSpec'`, `trFlushBitsSpec'`, `trAlignSpec'`, `trFlushBlockSpecFib` and
`trTallySpec`. No hypothesis beyond `InitLibzAllProps`: the former `TreesFlushBlock.HdrSmallObl`
(small-buffer dynamic-header bound) is discharged by the tree facts exported by `build_tree`
(`BuildTreePost`: `HuffFib.HfFacts`, `HuffFib.HfLimModel`) and `build_bl_tree` (`BuildBlTreePost`:
`HfLimModel 7 19`), see `TreesFibFlush`.

`trFlushBlockSpecF_closed0 h userExt`: the hypothesis-free `_tr_flush_block` spec for downstream
users, with the type of `DeflateBlocksSpec.TrFlushBlockSpecF` (that abbreviation unfolds to this
`FrozenCallSpec`), replacing `trFlushBlockSpecF_closed h userExt hHdrSmall`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees

noncomputable def frozenTreesSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenTreesSpecs prog gEnv m0 os0 userExt where
  _tr_init := TreesBuild.trInitSpec h userExt
  _tr_stored_block := TreesCore.trStoredBlockSpec' h userExt
  _tr_flush_bits := TreesCore.trFlushBitsSpec' h userExt
  _tr_align := TreesCore.trAlignSpec' h userExt
  _tr_flush_block := TreesFlushBlock.trFlushBlockSpecFib h userExt
  _tr_tally := TreesTallyDetect.trTallySpec h userExt

/-- Hypothesis-free `_tr_flush_block` spec (type of `TrFlushBlockSpecF prog gEnv m0 os0 userExt`). -/
noncomputable def trFlushBlockSpecF_closed0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  TreesFlushBlock.trFlushBlockSpecFib h userExt

end Zlib.Proof
