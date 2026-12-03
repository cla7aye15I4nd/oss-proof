import Brotli.Code.c.enc.«bit_cost.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/bit_cost.c`: bodies proved under an inferred footprint

`HistogramDataSizeCommand`, `HistogramDataSizeDistance`, `HistogramDataSizeLiteral`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.BitCost

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HistogramDataSizeCommand`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HistogramDataSizeCommand_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BitCost.sourceTU_fn_HistogramDataSizeCommand.params.map (·.ty)
  retTy := Brotli.BitCost.sourceTU_fn_HistogramDataSizeCommand.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BitCost.sourceTU_fn_HistogramDataSizeCommand.retTy rv⌝

theorem HistogramDataSizeCommand_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HistogramDataSizeCommand" Brotli.BitCost.sourceTU_fn_HistogramDataSizeCommand (HistogramDataSizeCommand_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HistogramDataSizeDistance`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HistogramDataSizeDistance_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BitCost.sourceTU_fn_HistogramDataSizeDistance.params.map (·.ty)
  retTy := Brotli.BitCost.sourceTU_fn_HistogramDataSizeDistance.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BitCost.sourceTU_fn_HistogramDataSizeDistance.retTy rv⌝

theorem HistogramDataSizeDistance_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HistogramDataSizeDistance" Brotli.BitCost.sourceTU_fn_HistogramDataSizeDistance (HistogramDataSizeDistance_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HistogramDataSizeLiteral`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HistogramDataSizeLiteral_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BitCost.sourceTU_fn_HistogramDataSizeLiteral.params.map (·.ty)
  retTy := Brotli.BitCost.sourceTU_fn_HistogramDataSizeLiteral.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BitCost.sourceTU_fn_HistogramDataSizeLiteral.retTy rv⌝

theorem HistogramDataSizeLiteral_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HistogramDataSizeLiteral" Brotli.BitCost.sourceTU_fn_HistogramDataSizeLiteral (HistogramDataSizeLiteral_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Brotli.Proof.Inferred.BitCost
