import Krb5.Code.src.util.support.«threads.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/util/support/threads.c`: bodies proved under an inferred footprint

`loaded_test_aux`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.UtilSupportThreads

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `loaded_test_aux`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def loaded_test_aux_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Threads.sourceTU_fn_loaded_test_aux.params.map (·.ty)
  retTy := Krb5.UtilSupport.Threads.sourceTU_fn_loaded_test_aux.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsToRW tags b0 0 (.typedef "volatile" (.int .i32)) (.int .i32 g)
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.Threads.sourceTU_fn_loaded_test_aux.retTy rv⌝ ∗
    PointsToAny tags b0 0 (.typedef "volatile" (.int .i32))

theorem loaded_test_aux_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "loaded_test_aux" ++ prog.globalEnv).lookup "flag_pthread_loaded" = some (b0, (.typedef "volatile" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "loaded_test_aux" Krb5.UtilSupport.Threads.sourceTU_fn_loaded_test_aux (loaded_test_aux_inferred_spec prog.tags b0) := by
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

end Krb5.Proof.Inferred.UtilSupportThreads
