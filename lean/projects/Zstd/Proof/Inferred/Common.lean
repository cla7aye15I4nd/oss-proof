import Zstd.Code.lib.common.«zstd_common.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/common/zstd_common.c`: bodies proved under an inferred footprint

`ZSTD_isDeterministicBuild`, `ZSTD_versionNumber`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.Common

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_isDeterministicBuild`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_isDeterministicBuild_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.Common.commonTU_fn_ZSTD_isDeterministicBuild.params.map (·.ty)
  retTy := Zstd.Common.commonTU_fn_ZSTD_isDeterministicBuild.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Common.commonTU_fn_ZSTD_isDeterministicBuild.retTy rv⌝

theorem ZSTD_isDeterministicBuild_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_isDeterministicBuild" Zstd.Common.commonTU_fn_ZSTD_isDeterministicBuild (ZSTD_isDeterministicBuild_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_versionNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_versionNumber_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.Common.commonTU_fn_ZSTD_versionNumber.params.map (·.ty)
  retTy := Zstd.Common.commonTU_fn_ZSTD_versionNumber.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Common.commonTU_fn_ZSTD_versionNumber.retTy rv⌝

theorem ZSTD_versionNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_versionNumber" Zstd.Common.commonTU_fn_ZSTD_versionNumber (ZSTD_versionNumber_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Zstd.Proof.Inferred.Common
