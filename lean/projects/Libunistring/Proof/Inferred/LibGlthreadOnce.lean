import Libunistring.Code.lib.glthread.«once.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/glthread/once.c`: bodies proved under an inferred footprint

`libunistring_glthread_once_singlethreaded`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred.LibGlthreadOnce

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_glthread_once_singlethreaded`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def libunistring_glthread_once_singlethreaded_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Libunistring.LibGlthread.Once.sourceTU_fn_libunistring_glthread_once_singlethreaded.params.map (·.ty)
  retTy := Libunistring.LibGlthread.Once.sourceTU_fn_libunistring_glthread_once_singlethreaded.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.int .i8) (.int .i8 g.2.2.2.1) ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.int .i8)) (.int .i8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Libunistring.LibGlthread.Once.sourceTU_fn_libunistring_glthread_once_singlethreaded.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i8) ∗
    PointsTo tags b1 0 g.2.2.1 (.const_ (.int .i8)) (.int .i8 g.2.2.2.2)

theorem libunistring_glthread_once_singlethreaded_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "libunistring_glthread_once_singlethreaded" ++ prog.globalEnv).lookup "fresh_once" = some (b1, (.const_ (.typedef "pthread_once_t" (.int .i32))))) :
    PCMBodyValid prog cfg ext n "libunistring_glthread_once_singlethreaded" Libunistring.LibGlthread.Once.sourceTU_fn_libunistring_glthread_once_singlethreaded (libunistring_glthread_once_singlethreaded_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Libunistring.Proof.Inferred.LibGlthreadOnce
