import Ngtcp2.Code.lib.«ngtcp2_idtr.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_idtr.c`: bodies proved under an inferred footprint

`id_from_stream_id`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred.Idtr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `id_from_stream_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def id_from_stream_id_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Idtr.sourceTU_fn_id_from_stream_id.params.map (·.ty)
  retTy := Ngtcp2.Idtr.sourceTU_fn_id_from_stream_id.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Idtr.sourceTU_fn_id_from_stream_id.retTy rv⌝

theorem id_from_stream_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "id_from_stream_id" Ngtcp2.Idtr.sourceTU_fn_id_from_stream_id (id_from_stream_id_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Ngtcp2.Proof.Inferred.Idtr
