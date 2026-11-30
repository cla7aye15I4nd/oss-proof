import Zlib.Proof.Trees.Flush.Block.DynPos

/-!
# `_tr_flush_block`: top-level specification (`Zlib.Proof.TreesFlushBlockTopDyn`)

Intermediate top level; superseded by `trFlushBlockSpec` (`Zlib.Proof.TreesFlushBlockFinal2`), which
discharges `TfbDynSemObl` with `tfb_dynSem`.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof

/-- **`_tr_flush_block`.** Remaining hypotheses: `HdrSmallObl`, `TfbShapeObl` (frozen
`BuildBlTreePost` gap) and `TfbDynSemObl` (dynamic-arm callee preconditions). -/
noncomputable def trFlushBlockSpecDyn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : HdrSmallObl) (hSem : TfbDynSemObl h) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  trFlushBlockSpecStatic h userExt hHdrSmall (tfb_dynPos h userExt hSem)

end Zlib.Proof.TreesFlushBlock
