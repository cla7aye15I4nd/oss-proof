import OpenSSL.Code.providers.common.«provider_ctx.c»
import SepLogic.PCM.AutoSegment

/-!
# `providers/common/provider_ctx.c`: bodies proved under an inferred footprint

`ossl_prov_ctx_get0_core_bio_method`, `ossl_prov_ctx_get0_core_get_params`,
`ossl_prov_ctx_get0_handle`, `ossl_prov_ctx_get0_libctx`, `ossl_prov_ctx_set0_core_bio_method`,
`ossl_prov_ctx_set0_core_get_params`, `ossl_prov_ctx_set0_handle`, `ossl_prov_ctx_set0_libctx`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_ctx_get0_core_bio_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_ctx_get0_core_bio_method_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_core_bio_method.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_core_bio_method.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "BIO_METHOD" (.structTy "bio_method_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_core_bio_method.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "BIO_METHOD" (.structTy "bio_method_st"))) g.2.2.2

theorem ossl_prov_ctx_get0_core_bio_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ctx_st") "corebiometh" = some (16, (.ptr (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_ctx_get0_core_bio_method" OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_core_bio_method (ossl_prov_ctx_get0_core_bio_method_inferred_spec prog.tags) := by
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

/-- `ossl_prov_ctx_get0_core_get_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_ctx_get0_core_get_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_core_get_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_core_get_params.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "OSSL_FUNC_core_get_params_fn *" (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))), (.ptr (.typedef "OSSL_PARAM" (.structTy "ossl_param_st")))] false)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_core_get_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "OSSL_FUNC_core_get_params_fn *" (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))), (.ptr (.typedef "OSSL_PARAM" (.structTy "ossl_param_st")))] false)) g.2.2.2

theorem ossl_prov_ctx_get0_core_get_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ctx_st") "core_get_params" = some (24, (.typedef "OSSL_FUNC_core_get_params_fn *" (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))), (.ptr (.typedef "OSSL_PARAM" (.structTy "ossl_param_st")))] false)))) :
    PCMBodyValid prog cfg ext n "ossl_prov_ctx_get0_core_get_params" OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_core_get_params (ossl_prov_ctx_get0_core_get_params_inferred_spec prog.tags) := by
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

/-- `ossl_prov_ctx_get0_handle`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_ctx_get0_handle_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_handle.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_handle.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_handle.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))) g.2.2.2

theorem ossl_prov_ctx_get0_handle_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ctx_st") "handle" = some (0, (.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_ctx_get0_handle" OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_handle (ossl_prov_ctx_get0_handle_inferred_spec prog.tags) := by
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

/-- `ossl_prov_ctx_get0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_ctx_get0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_libctx.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem ossl_prov_ctx_get0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ctx_st") "libctx" = some (8, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_ctx_get0_libctx" OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_get0_libctx (ossl_prov_ctx_get0_libctx_inferred_spec prog.tags) := by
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

/-- `ossl_prov_ctx_set0_core_bio_method`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_ctx_set0_core_bio_method_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_core_bio_method.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_core_bio_method.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "BIO_METHOD" (.structTy "bio_method_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_core_bio_method.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.typedef "BIO_METHOD" (.structTy "bio_method_st")))

theorem ossl_prov_ctx_set0_core_bio_method_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ctx_st") "corebiometh" = some (16, (.ptr (.typedef "BIO_METHOD" (.structTy "bio_method_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_ctx_set0_core_bio_method" OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_core_bio_method (ossl_prov_ctx_set0_core_bio_method_inferred_spec prog.tags) := by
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

/-- `ossl_prov_ctx_set0_core_get_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_ctx_set0_core_get_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_core_get_params.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_core_get_params.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "OSSL_FUNC_core_get_params_fn *" (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))), (.ptr (.typedef "OSSL_PARAM" (.structTy "ossl_param_st")))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_core_get_params.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "OSSL_FUNC_core_get_params_fn *" (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))), (.ptr (.typedef "OSSL_PARAM" (.structTy "ossl_param_st")))] false))

theorem ossl_prov_ctx_set0_core_get_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ctx_st") "core_get_params" = some (24, (.typedef "OSSL_FUNC_core_get_params_fn *" (.fnPtr (.int .i32) [(.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))), (.ptr (.typedef "OSSL_PARAM" (.structTy "ossl_param_st")))] false)))) :
    PCMBodyValid prog cfg ext n "ossl_prov_ctx_set0_core_get_params" OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_core_get_params (ossl_prov_ctx_set0_core_get_params_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_prov_ctx_set0_handle`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_ctx_set0_handle_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_handle.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_handle.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_handle.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st"))))

theorem ossl_prov_ctx_set0_handle_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ctx_st") "handle" = some (0, (.ptr (.const_ (.typedef "OSSL_CORE_HANDLE" (.structTy "ossl_core_handle_st")))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_ctx_set0_handle" OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_handle (ossl_prov_ctx_set0_handle_inferred_spec prog.tags) := by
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

/-- `ossl_prov_ctx_set0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_prov_ctx_set0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_libctx.params.map (·.ty)
  retTy := OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_libctx.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_libctx.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))

theorem ossl_prov_ctx_set0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "prov_ctx_st") "libctx" = some (8, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_prov_ctx_set0_libctx" OpenSSL.ProvidersCommon.ProviderCtx.sourceTU_fn_ossl_prov_ctx_set0_libctx (ossl_prov_ctx_set0_libctx_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.ProvidersCommonProviderCtx
