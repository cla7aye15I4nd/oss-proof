import Curl.Code.lib.«formdata.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/formdata.c`: bodies proved under an inferred footprint

`forminfo_add`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibFormdata

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `forminfo_add`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def forminfo_add_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Formdata.sourceTU_fn_forminfo_add.params.map (·.ty)
  retTy := Curl.Lib.Formdata.sourceTU_fn_forminfo_add.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 152 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.ptr (.structTy "FormInfo")) ∗
    PointsToRW tags g.1 (g.2.1 + 152) (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 112) (.ptr (.structTy "FormInfo")) g.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Formdata.sourceTU_fn_forminfo_add.retTy rv⌝

theorem forminfo_add_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "FormInfo") "flags" = some (152, (.int .u8)))
    (hfl1 : fieldLayout? prog.tags (.structTy "FormInfo") "more" = some (112, (.ptr (.structTy "FormInfo")))) :
    PCMBodyValid prog cfg ext n "forminfo_add" Curl.Lib.Formdata.sourceTU_fn_forminfo_add (forminfo_add_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred.LibFormdata
