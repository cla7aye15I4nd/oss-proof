import Curl.Code.lib.«select.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/select.c`: bodies proved under an inferred footprint

`Curl_pollfds_reset`, `Curl_pollset_reset`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibSelect

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pollfds_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_pollfds_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Select.sourceTU_fn_Curl_pollfds_reset.params.map (·.ty)
  retTy := Curl.Lib.Select.sourceTU_fn_Curl_pollfds_reset.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .u32)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Select.sourceTU_fn_Curl_pollfds_reset.retTy rv⌝

theorem Curl_pollfds_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "curl_pollfds") "n" = some (8, (.int .u32))) :
    PCMBodyValid prog cfg ext n "Curl_pollfds_reset" Curl.Lib.Select.sourceTU_fn_Curl_pollfds_reset (Curl_pollfds_reset_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_pollset_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def Curl_pollset_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.Lib.Select.sourceTU_fn_Curl_pollset_reset.params.map (·.ty)
  retTy := Curl.Lib.Select.sourceTU_fn_Curl_pollset_reset.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 16) (.int .u32)
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Select.sourceTU_fn_Curl_pollset_reset.retTy rv⌝

theorem Curl_pollset_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "easy_pollset") "n" = some (16, (.int .u32))) :
    PCMBodyValid prog cfg ext n "Curl_pollset_reset" Curl.Lib.Select.sourceTU_fn_Curl_pollset_reset (Curl_pollset_reset_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibSelect
