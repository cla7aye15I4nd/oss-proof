import OpenSSL.Code.providers.«nullprov.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/nullprov.c`: bodies proved under an inferred footprint

`null_gettable_params`, `null_query`, `ossl_null_provider_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersNullprov

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `null_gettable_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def null_gettable_params_inferred_spec (_tags : TypeEnv) (_b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Providers.Nullprov.sourceTU_fn_null_gettable_params.params.map (·.ty)
  retTy := OpenSSL.Providers.Nullprov.sourceTU_fn_null_gettable_params.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Providers.Nullprov.sourceTU_fn_null_gettable_params.retTy rv⌝

theorem null_gettable_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "null_gettable_params" ++ prog.globalEnv).lookup "null_param_types" = some (b1, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 5)))) :
    PCMBodyValid prog cfg ext n "null_gettable_params" OpenSSL.Providers.Nullprov.sourceTU_fn_null_gettable_params (null_gettable_params_inferred_spec prog.tags b1) := by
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

/-- `null_query`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def null_query_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Providers.Nullprov.sourceTU_fn_null_query.params.map (·.ty)
  retTy := OpenSSL.Providers.Nullprov.sourceTU_fn_null_query.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2 + 0) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Providers.Nullprov.sourceTU_fn_null_query.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2 + 0) (.int .i32)

theorem null_query_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "null_query" OpenSSL.Providers.Nullprov.sourceTU_fn_null_query (null_query_inferred_spec prog.tags) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_null_provider_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_null_provider_init_inferred_spec (tags : TypeEnv) (_b4 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.Providers.Nullprov.sourceTU_fn_ossl_null_provider_init.params.map (·.ty)
  retTy := OpenSSL.Providers.Nullprov.sourceTU_fn_ossl_null_provider_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "OSSL_DISPATCH" (.structTy "ossl_dispatch_st")))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2 + 0) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.Providers.Nullprov.sourceTU_fn_ossl_null_provider_init.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "OSSL_DISPATCH" (.structTy "ossl_dispatch_st")))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2 + 0) (.ptr .void)

theorem ossl_null_provider_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId}
    (hgv4 : (prog.fnStatics "ossl_null_provider_init" ++ prog.globalEnv).lookup "null_dispatch_table" = some (b4, (.array (.const_ (.typedef "OSSL_DISPATCH" (.structTy "ossl_dispatch_st"))) (some 4)))) :
    PCMBodyValid prog cfg ext n "ossl_null_provider_init" OpenSSL.Providers.Nullprov.sourceTU_fn_ossl_null_provider_init (ossl_null_provider_init_inferred_spec prog.tags b4) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersNullprov
