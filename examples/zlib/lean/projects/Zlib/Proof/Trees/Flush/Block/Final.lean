import Zlib.Proof.Trees.Flush.Block.BLCall

/-!
# `_tr_flush_block`: `trFlushBlockSpec` (`Zlib.Proof.TreesFlushBlockFinal`)

Proved: stage (i); the whole `level <= 0` path (prologue `else`, stored arm); for `level > 0` the
`data_type` statement, both `build_tree` calls and `max_blindex = build_bl_tree(s)` (their
postconditions are handed to `TfbProPosTailObl` as explicit facts); the tail (vi).

Remaining explicit hypotheses (all for `level > 0`), for a caller-chosen join `J0pos`:
* `TfbProPosTailObl J0pos` — `opt_lenb = (s->opt_len+3+7)>>3`, `static_lenb = …`, and
  `if (static_lenb <= opt_lenb || s->strategy == Z_FIXED) opt_lenb = static_lenb`;
* `TfbArmPosObl J0pos` — the three arms from `J0pos` to `TfbJ3` (stored: `tfb_armDone_bs`-style
  lemma from the `BlkMut`-modified state; static: `tfb_static_caps`; dynamic: `tfb_dynTreeNearOpt`,
  `TreesNearOpt.dynCodeLens_of_buildTree`, `tfb_dyn_caps`, `HdrSmallObl`);
plus the mathematical obligation `HdrSmallObl`.

HAND-OFF: choose `J0pos` (state after the min choice: registers `opt_lenb`/`static_lenb` as computed
by the VC from the `opt_len`/`static_len` values in `BuildBlTreePost` / `BuildTreePost`, plus all facts
of `TfbProPosTailObl`'s hypotheses), prove `TfbProPosTailObl` with `vc_steps`
(see `TreesFlushBlockPro.tfb_else_vc` for the register-assignment pattern), then `TfbArmPosObl`.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof

noncomputable def trFlushBlockSpec_ofTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : HdrSmallObl)
    (J0pos : TfbJoin) (htail : TfbProPosTailObl h userExt J0pos) (harmPos : TfbArmPosObl h userExt J0pos) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  trFlushBlockSpec_ofPos h userExt hHdrSmall J0pos
    (tfb_proPos_of_rest h userExt J0pos (tfb_proPosRest_of_tail h userExt J0pos htail)) harmPos

end Zlib.Proof.TreesFlushBlock
