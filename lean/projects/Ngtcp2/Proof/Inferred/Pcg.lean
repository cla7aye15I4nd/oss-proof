import Ngtcp2.Code.lib.«ngtcp2_pcg.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_pcg.c`: bodies proved under an inferred footprint

`pcg_oneseq_64_step_r`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred.Pcg

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pcg_oneseq_64_step_r`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def pcg_oneseq_64_step_r_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Pcg.sourceTU_fn_pcg_oneseq_64_step_r.params.map (·.ty)
  retTy := Ngtcp2.Pcg.sourceTU_fn_pcg_oneseq_64_step_r.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Pcg.sourceTU_fn_pcg_oneseq_64_step_r.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem pcg_oneseq_64_step_r_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_pcg32") "state" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "pcg_oneseq_64_step_r" Ngtcp2.Pcg.sourceTU_fn_pcg_oneseq_64_step_r (pcg_oneseq_64_step_r_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Ngtcp2.Proof.Inferred.Pcg
