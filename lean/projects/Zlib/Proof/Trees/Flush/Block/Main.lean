import Zlib.Proof.Trees.Flush.Block.StoredNeg

/-!
# `_tr_flush_block`: `trFlushBlockSpec` (`Zlib.Proof.TreesFlushBlockMain`)

Proved: stage (i), the prologue's `level <= 0` branch and condition (`tfb_hpro`), the whole
`level <= 0` path through the stored-block arm (`tfb_arm_neg`), and the tail (vi).
Remaining (explicit hypotheses): the `level > 0` prologue branch (`TfbProPosObl`) and the three arms
from its join (`TfbArmPosObl`), for a join predicate `J0pos` chosen by their prover, plus the
mathematical obligation `HdrSmallObl` for the dynamic arm.

HAND-OFF: prove `TfbProPosObl` (detect_data_type, two build_tree, build_bl_tree, opt/static_lenb;
template `TreesBlTree.buildBlTree_vcFn`), choose `J0pos`, then `TfbArmPosObl` (stored arm via
`tfb_armDone_bs`-style lemma from the BlkMut state; static via `tfb_static_caps`; dynamic via
`tfb_dynTreeNearOpt`, `dynCodeLens_of_buildTree`, `tfb_dyn_caps`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof

/-- Remaining stages (iii)-(v) for `level > 0`: the arm choice from the caller's join `J0pos`. -/
def TfbArmPosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last (s : SymState),
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (bufPtr = .null ∨ ∃ pb poff, bufPtr = .ptr pb poff) →
    J0pos m os dw bufPtr storedLen last s →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last)) s tfbIf3

theorem tfb_harm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin)
    (harmPos : TfbArmPosObl h userExt J0pos) : TfbArmObl h userExt (TfbJ0 prog J0pos) := by
  intro m os dw bufPtr storedLen last s hpre hbt hJ
  rcases hJ with ⟨rfl, hneg⟩ | hpos
  · exact tfb_arm_neg h userExt m os dw bufPtr storedLen last hpre hneg
  · exact harmPos m os dw bufPtr storedLen last s hpre hbt hpos

noncomputable def trFlushBlockSpec_ofPos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : HdrSmallObl)
    (J0pos : TfbJoin) (hproPos : TfbProPosObl h userExt J0pos) (harmPos : TfbArmPosObl h userExt J0pos) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  trFlushBlockSpec_of_stages h userExt hHdrSmall (TfbJ0 prog J0pos)
    (tfb_hpro h userExt J0pos hproPos) (tfb_harm h userExt J0pos harmPos)

end Zlib.Proof.TreesFlushBlock
