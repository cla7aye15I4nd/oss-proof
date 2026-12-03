import Libunistring.Code.lib.«thread-optim.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/thread-optim.c`: bodies proved under an inferred footprint

`libunistring_gl_set_multithreaded`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred.LibThreadOptim

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_gl_set_multithreaded`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def libunistring_gl_set_multithreaded_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Libunistring.Lib.ThreadOptim.sourceTU_fn_libunistring_gl_set_multithreaded.params.map (·.ty)
  retTy := Libunistring.Lib.ThreadOptim.sourceTU_fn_libunistring_gl_set_multithreaded.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝ ∗
    PointsToAny tags b1 0 (.int .i32)
  post := fun _ _ rv =>
    ⌜PCMRetCanon Libunistring.Lib.ThreadOptim.sourceTU_fn_libunistring_gl_set_multithreaded.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.int .i32)

theorem libunistring_gl_set_multithreaded_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "libunistring_gl_set_multithreaded" ++ prog.globalEnv).lookup "mt_override" = some (b1, (.int .i32))) :
    PCMBodyValid prog cfg ext n "libunistring_gl_set_multithreaded" Libunistring.Lib.ThreadOptim.sourceTU_fn_libunistring_gl_set_multithreaded (libunistring_gl_set_multithreaded_inferred_spec prog.tags b1) := by
  pcm_enter_ext
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  pcm_run

end

end Libunistring.Proof.Inferred.LibThreadOptim
