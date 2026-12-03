import OpenSSL.Code.providers.implementations.kdfs.«pbkdf2.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/implementations/kdfs/pbkdf2.c`: bodies proved under an inferred footprint

`kdf_pbkdf2_gettable_ctx_params`, `kdf_pbkdf2_settable_ctx_params`,
`pbkdf2_lower_bound_check_passed`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersImplementationsKdfsPbkdf2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kdf_pbkdf2_gettable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kdf_pbkdf2_gettable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_kdf_pbkdf2_gettable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_kdf_pbkdf2_gettable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_kdf_pbkdf2_gettable_ctx_params.retTy rv⌝

theorem kdf_pbkdf2_gettable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "kdf_pbkdf2_gettable_ctx_params" ++ prog.globalEnv).lookup "pbkdf2_get_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 2)))) :
    PCMBodyValid prog cfg ext n "kdf_pbkdf2_gettable_ctx_params" OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_kdf_pbkdf2_gettable_ctx_params (kdf_pbkdf2_gettable_ctx_params_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kdf_pbkdf2_settable_ctx_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kdf_pbkdf2_settable_ctx_params_inferred_spec (_tags : TypeEnv) (_b2 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_kdf_pbkdf2_settable_ctx_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_kdf_pbkdf2_settable_ctx_params.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_kdf_pbkdf2_settable_ctx_params.retTy rv⌝

theorem kdf_pbkdf2_settable_ctx_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "kdf_pbkdf2_settable_ctx_params" ++ prog.globalEnv).lookup "pbkdf2_set_ctx_params_list" = some (b2, (.array (.const_ (.typedef "OSSL_PARAM" (.structTy "ossl_param_st"))) (some 7)))) :
    PCMBodyValid prog cfg ext n "kdf_pbkdf2_settable_ctx_params" OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_kdf_pbkdf2_settable_ctx_params (kdf_pbkdf2_settable_ctx_params_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pbkdf2_lower_bound_check_passed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pbkdf2_lower_bound_check_passed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_pbkdf2_lower_bound_check_passed.params.map (·.ty)
  retTy := OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_pbkdf2_lower_bound_check_passed.retTy
  ghost := BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .u64 g.2.1, .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2 : Int))] ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2 + 0) (.ptr (.const_ (.int .i8)))
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_pbkdf2_lower_bound_check_passed.retTy rv⌝

theorem pbkdf2_lower_bound_check_passed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "pbkdf2_lower_bound_check_passed" OpenSSL.ProvidersImplementationsKdfs.Pbkdf2.sourceTU_fn_pbkdf2_lower_bound_check_passed (pbkdf2_lower_bound_check_passed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, _x2, _x3, b4, o4, b5, o5⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha4
  subst _ha5
  pcm_run

end

end OpenSSL.Proof.Inferred.ProvidersImplementationsKdfsPbkdf2
