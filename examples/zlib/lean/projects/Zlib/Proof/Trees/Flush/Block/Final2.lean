import Zlib.Proof.Trees.Flush.Block.DynSem

/-!
# `_tr_flush_block`: the final specification (`Zlib.Proof.TreesFlushBlockFinal2`)

HAND-OFF (round 5). `trFlushBlockSpec h userExt hHdrSmall` has exactly the type of the
`_tr_flush_block` field of `FrozenTreesSpecs`. Its only extra hypothesis is `HdrSmallObl`
(`TreesFlushBlockFrame`), a mathematical bound on the dynamic-tree header for `litBuf < 384`.

Proof map: stages (i)-(ii) (`TreesFlushBlockPro*`, `BT*`, `BL*`, `Opt*`), the `level <= 0` stored arm
(`StoredNeg`), the `level > 0` arms (stored: `StoredPos3`, static: `StaticPos`, dynamic:
`DynPos` + `DynSem` with `DynLens2`), and the tail (`Tail*`, `Windup`, `Done`).

`TreesBlTree.BuildBlTreePost` now also carries `BuildBlTreeShape … m' st` and
`256 ≤ maxL ∧ maxL < 286 ∧ maxD < 30`, which discharge the former `TfbShapeObl`.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof

/-- **`_tr_flush_block`.** The only remaining hypothesis is `HdrSmallObl`. -/
noncomputable def trFlushBlockSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hHdrSmall : HdrSmallObl) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  trFlushBlockSpecDyn h userExt hHdrSmall (tfb_dynSem h hHdrSmall)

end Zlib.Proof.TreesFlushBlock
