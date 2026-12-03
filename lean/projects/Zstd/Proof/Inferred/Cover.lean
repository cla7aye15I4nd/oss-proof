import Zstd.Code.lib.dictBuilder.«cover.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/dictBuilder/cover.c`: bodies proved under an inferred footprint

`COVER_best_start`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.Cover

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `COVER_best_start`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def COVER_best_start_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.Cover.sourceTU_fn_COVER_best_start.params.map (·.ty)
  retTy := Zstd.Cover.sourceTU_fn_COVER_best_start.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.Cover.sourceTU_fn_COVER_best_start.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64))

theorem COVER_best_start_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "COVER_best_s") "mutex" = some (0, (.typedef "ZSTD_pthread_mutex_t" (.int .i32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "COVER_best_s") "liveJobs" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "COVER_best_start" Zstd.Cover.sourceTU_fn_COVER_best_start (COVER_best_start_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred.Cover
