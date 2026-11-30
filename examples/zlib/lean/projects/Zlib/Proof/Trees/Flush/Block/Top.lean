import Zlib.Proof.Trees.Flush.Block.OptGlue

/-!
# `_tr_flush_block`: `trFlushBlockSpec` (`Zlib.Proof.TreesFlushBlockTop`)

Proved: stage (i); stage (ii) completely (`level <= 0` and `level > 0`, join `TfbJ0pos`);
the whole `level <= 0` path; the tail (vi).
Remaining explicit hypotheses: `HdrSmallObl` and `TfbArmPosObl (TfbJ0pos …)` (the three arms when
`level > 0`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof

noncomputable def trFlushBlockSpec_ofArm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : HdrSmallObl)
    (harmPos : TfbArmPosObl h userExt (TfbJ0pos prog gEnv m0 os0)) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  trFlushBlockSpec_ofTail h userExt hHdrSmall (TfbJ0pos prog gEnv m0 os0) (tfb_proPosTail h userExt) harmPos

end Zlib.Proof.TreesFlushBlock
