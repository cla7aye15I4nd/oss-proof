import Zlib.Proof.Trees.Flush.Block.TailGlue

/-!
# `_tr_flush_block`: top-level assembly (`Zlib.Proof.TreesFlushBlockSpec`)

`trFlushBlockSpec_of_stages` has the type of the `_tr_flush_block` field of `FrozenTreesSpecs`. It takes the
open obligation `HdrSmallObl` and, until stages (ii)-(v) are proved, the two
stage obligations `TfbProObl J0` / `TfbArmObl J0` for a caller-chosen join predicate `J0`.
Stage (i) and the whole tail (vi) are proved (`tfb_htail`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.Math.Trees Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup
  Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesSend

/-- Stage (ii) obligation: the `if (s->level > 0) … else …` prologue reaches the join `J0`. -/
def TfbProObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0 : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last,
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (J0 m os dw bufPtr storedLen last))
      { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbIf0

/-- Stages (iii)-(v) obligation: the three-arm block choice goes from `J0` to `TfbJ3`. -/
def TfbArmObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0 : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last (s : SymState),
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (bufPtr = .null ∨ ∃ pb poff, bufPtr = .ptr pb poff) →
    J0 m os dw bufPtr storedLen last s →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last)) s tfbIf3

noncomputable def trFlushBlockSpec_of_stages {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (_hHdrSmall : HdrSmallObl)
    (J0 : TfbJoin) (hpro : TfbProObl h userExt J0) (harm : TfbArmObl h userExt J0) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Trees.treesTU_fn__tr_flush_block
      (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0) :=
  trFlushBlockSpec_of_vcFn h userExt
    (trFlushBlock_vcFn_of_rest h userExt
      (tfbRest_of_stages h userExt J0 (TfbJ3 prog gEnv m0 os0) hpro harm (tfb_htail h userExt)))

end Zlib.Proof.TreesFlushBlock
