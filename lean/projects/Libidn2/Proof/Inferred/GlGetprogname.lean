import Libidn2.Code.gl.«getprogname.c»
import SepLogic.PCM.AutoSegment

/-!
# `gl/getprogname.c`: bodies proved under an inferred footprint

`getprogname`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libidn2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libidn2.Proof.Inferred.GlGetprogname

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `getprogname`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def getprogname_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := Libidn2.Gl.Getprogname.sourceTU_fn_getprogname.params.map (·.ty)
  retTy := Libidn2.Gl.Getprogname.sourceTU_fn_getprogname.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.int .i8)) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Libidn2.Gl.Getprogname.sourceTU_fn_getprogname.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.int .i8)) g.2

theorem getprogname_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "getprogname" ++ prog.globalEnv).lookup "program_invocation_short_name" = some (b0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "getprogname" Libidn2.Gl.Getprogname.sourceTU_fn_getprogname (getprogname_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

end Libidn2.Proof.Inferred.GlGetprogname
