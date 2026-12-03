import Zstd.Code.lib.compress.«fse_compress.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/compress/fse_compress.c`: bodies proved under an inferred footprint

`FSE_NCountWriteBound`, `FSE_compressBound`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.FseCompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_NCountWriteBound`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_NCountWriteBound_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.FseCompress.sourceTU_fn_FSE_NCountWriteBound.params.map (·.ty)
  retTy := Zstd.FseCompress.sourceTU_fn_FSE_NCountWriteBound.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.FseCompress.sourceTU_fn_FSE_NCountWriteBound.retTy rv⌝

theorem FSE_NCountWriteBound_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "FSE_NCountWriteBound" Zstd.FseCompress.sourceTU_fn_FSE_NCountWriteBound (FSE_NCountWriteBound_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_compressBound`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_compressBound_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.FseCompress.sourceTU_fn_FSE_compressBound.params.map (·.ty)
  retTy := Zstd.FseCompress.sourceTU_fn_FSE_compressBound.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.FseCompress.sourceTU_fn_FSE_compressBound.retTy rv⌝

theorem FSE_compressBound_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "FSE_compressBound" Zstd.FseCompress.sourceTU_fn_FSE_compressBound (FSE_compressBound_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Zstd.Proof.Inferred.FseCompress
