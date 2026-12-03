import OpenSSL.Code.providers.«baseprov.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/baseprov.c`: bodies proved under an inferred footprint

`OSSL_FUNC_core_get_params`, `base_gettable_params`, `base_query`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersBaseprov

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_FUNC_core_get_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_FUNC_core_get_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Providers.Baseprov.sourceTU_fn_OSSL_FUNC_core_get_params.params.map (·.ty)
  retTy := OpenSSL.Providers.Baseprov.sourceTU_fn_OSSL_FUNC_core_get_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Providers.Baseprov.sourceTU_fn_OSSL_FUNC_core_get_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.fnPtr .void [] false) g.2.2.2

theorem OSSL_FUNC_core_get_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_dispatch_st") "function" = some (8, (.fnPtr .void [] false))) :
    PCMBodyValid prog cfg ext n "OSSL_FUNC_core_get_params" OpenSSL.Providers.Baseprov.sourceTU_fn_OSSL_FUNC_core_get_params (OSSL_FUNC_core_get_params_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `base_gettable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def base_gettable_params_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Providers.Baseprov.sourceTU_fn_base_gettable_params.params.map (·.ty)
  retTy := OpenSSL.Providers.Baseprov.sourceTU_fn_base_gettable_params.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Providers.Baseprov.sourceTU_fn_base_gettable_params.retTy rv⌝

theorem base_gettable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "base_gettable_params" ++ prog.globalEnv).lookup "base_param_types" = some (b1, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 5)))) :
    PCMBodyValid prog cfg ext n "base_gettable_params" OpenSSL.Providers.Baseprov.sourceTU_fn_base_gettable_params (base_gettable_params_inferred_spec prog.tags b1) := by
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

/-- `base_query`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def base_query_inferred_spec (tags : TypeEnv) (_b3 : BlockId) (_b4 : BlockId) (_b5 : BlockId) (_b6 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Providers.Baseprov.sourceTU_fn_base_query.params.map (·.ty)
  retTy := OpenSSL.Providers.Baseprov.sourceTU_fn_base_query.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Providers.Baseprov.sourceTU_fn_base_query.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2 + 0) (.int .i32)

theorem base_query_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b3 : BlockId} {b4 : BlockId} {b5 : BlockId} {b6 : BlockId}
    (hgv3 : (prog.fnStatics "base_query" ++ prog.globalEnv).lookup "base_encoder" = some (b3, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 242))))
    (hgv4 : (prog.fnStatics "base_query" ++ prog.globalEnv).lookup "base_decoder" = some (b4, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 77))))
    (hgv5 : (prog.fnStatics "base_query" ++ prog.globalEnv).lookup "base_store" = some (b5, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 2))))
    (hgv6 : (prog.fnStatics "base_query" ++ prog.globalEnv).lookup "base_rands" = some (b6, (.array (.const_ (.typedef "OSSL_ALGORITHM" (.structTy "ossl_algorithm_st"))) (some 2)))) :
    PCMBodyValid prog cfg ext n "base_query" OpenSSL.Providers.Baseprov.sourceTU_fn_base_query (base_query_inferred_spec prog.tags b3 b4 b5 b6) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersBaseprov
