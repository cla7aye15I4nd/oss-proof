import OpenSSL.Code.providers.«prov_running.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/prov_running.c`: bodies proved under an inferred footprint

`ossl_prov_is_running`, `ossl_set_error_state`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersProvRunning

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_is_running`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_prov_is_running_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Providers.ProvRunning.sourceTU_fn_ossl_prov_is_running.params.map (·.ty)
  retTy := OpenSSL.Providers.ProvRunning.sourceTU_fn_ossl_prov_is_running.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Providers.ProvRunning.sourceTU_fn_ossl_prov_is_running.retTy rv⌝

theorem ossl_prov_is_running_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_prov_is_running" OpenSSL.Providers.ProvRunning.sourceTU_fn_ossl_prov_is_running (ossl_prov_is_running_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_set_error_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_set_error_state_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Providers.ProvRunning.sourceTU_fn_ossl_set_error_state.params.map (·.ty)
  retTy := OpenSSL.Providers.ProvRunning.sourceTU_fn_ossl_set_error_state.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Providers.ProvRunning.sourceTU_fn_ossl_set_error_state.retTy rv⌝

theorem ossl_set_error_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_set_error_state" OpenSSL.Providers.ProvRunning.sourceTU_fn_ossl_set_error_state (ossl_set_error_state_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersProvRunning
