import Zlib.Proof.Trees.Flush.Block.StoredPos3

/-!
# `_tr_flush_block`: top-level specification (`Zlib.Proof.TreesFlushBlockTopPos`)

Intermediate top level; superseded by `trFlushBlockSpec` (`Zlib.Proof.TreesFlushBlockFinal2`).
(The `TfbShapeObl` notes below are historical: it is now discharged by `tfb_blShape_of_posW`.)
Proved: stages (i)-(ii) for both levels, the `level <= 0` stored arm, the `level > 0` stored arm
(`tfb_storedPos`, `TreesFlushBlockStoredPos3`, modulo `TfbShapeObl`), and the tail (vi).

Open hypotheses of `trFlushBlockSpecPos`:
* `HdrSmallObl` (mathematical, `TreesFlushBlockFrame`).
* `TfbShapeObl` (`TreesFlushBlockStoredPos3`): FROZEN CALLEE-POST GAP. `TreesBlTree.BuildBlTreePost`
  does not re-export the shape facts its internal `build_tree(s, &s->bl_desc)` establishes
  (`TfbBlShape`: 39 `bl_tree` entries readable, `bl_desc.max_code` @2960, `heap_len ≤ 572`,
  `heap_max ≤ 573`, 16 `bl_count`, 573 `depth`). The post-flush `DeflateStateInv` needs them via
  `TfbTreeRegion`. Discharge by adding `TfbBlShape … m' st` to `BuildBlTreePost`.
* `TfbElsePosObl` (`TreesFlushBlockArmPos`): the static / dynamic arms for `level > 0`. Available
  building blocks: `tfb_armPre_pos` + `tfb_armDone_ext` (the `TfbArmDone` from the arm's
  `BitStreamHeap`), `tfb_static_value` (`static_len = symCumBits … + 7`),
  `TreesCompress.staticTrees_treeTableOk`, `TreesSend.static_compress_bounds`,
  `BitStreamHeap.vc_send_bits` (pattern: `trStoredBlockRaw_vcFn`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof

/-- **`_tr_flush_block`.** Remaining hypotheses: `HdrSmallObl`, `TfbShapeObl` (frozen
`BuildBlTreePost` gap), `TfbElsePosObl` (static / dynamic arms). -/
noncomputable def trFlushBlockSpecPos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : HdrSmallObl) (hE : TfbElsePosObl h userExt) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  trFlushBlockSpec_ofObls h userExt hHdrSmall (tfb_storedPos h userExt) hE

end Zlib.Proof.TreesFlushBlock
