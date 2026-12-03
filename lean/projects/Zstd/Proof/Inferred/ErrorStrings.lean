import Zstd.Code.lib.common.«error_private.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/common/error_private.c`: bodies proved under an inferred footprint

`ERR_getErrorString`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.ErrorStrings

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ERR_getErrorString`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ERR_getErrorString_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Zstd.ErrorStrings.errorTU_fn_ERR_getErrorString.params.map (·.ty)
  retTy := Zstd.ErrorStrings.errorTU_fn_ERR_getErrorString.retTy
  ghost := BitVec 32 × Frac × Val
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    PointsTo tags b1 0 g.2.1 (.const_ (.ptr (.const_ (.int .i8)))) g.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ErrorStrings.errorTU_fn_ERR_getErrorString.retTy rv⌝

theorem ERR_getErrorString_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ERR_getErrorString" ++ prog.globalEnv).lookup "notErrorCode" = some (b1, (.const_ (.ptr (.const_ (.int .i8)))))) :
    PCMBodyValid prog cfg ext n "ERR_getErrorString" Zstd.ErrorStrings.errorTU_fn_ERR_getErrorString (ERR_getErrorString_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, v0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

end Zstd.Proof.Inferred.ErrorStrings
