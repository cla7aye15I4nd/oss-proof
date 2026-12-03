import Curl.Code.lib.vtls.«openssl.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/vtls/openssl.c`: bodies proved under an inferred footprint

`ERR_GET_LIB`, `ERR_GET_REASON`, `SSL_ERROR_to_str`, `ossl_bio_cf_destroy`,
`ossl_cert_status_request`, `ossl_check_X509_INFO_freefunc_type`, `ossl_check_X509_INFO_sk_type`,
`ossl_check_X509_freefunc_type`, `ossl_check_X509_sk_type`,
`ossl_check_const_GENERAL_NAME_sk_type`, `ossl_check_const_X509_EXTENSION_sk_type`,
`ossl_check_const_X509_INFO_sk_type`, `ossl_check_const_X509_sk_type`, `ossl_close_all`,
`ossl_data_pending`, `ssl_msg_type`, `tls_rt_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibVtlsOpenssl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ERR_GET_LIB`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ERR_GET_LIB_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ERR_GET_LIB.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ERR_GET_LIB.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ERR_GET_LIB.retTy rv⌝

theorem ERR_GET_LIB_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ERR_GET_LIB" Curl.LibVtls.Openssl.sourceTU_fn_ERR_GET_LIB (ERR_GET_LIB_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ERR_GET_REASON`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ERR_GET_REASON_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ERR_GET_REASON.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ERR_GET_REASON.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ERR_GET_REASON.retTy rv⌝

theorem ERR_GET_REASON_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ERR_GET_REASON" Curl.LibVtls.Openssl.sourceTU_fn_ERR_GET_REASON (ERR_GET_REASON_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SSL_ERROR_to_str`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def SSL_ERROR_to_str_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_SSL_ERROR_to_str.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_SSL_ERROR_to_str.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_SSL_ERROR_to_str.retTy rv⌝

theorem SSL_ERROR_to_str_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "SSL_ERROR_to_str" Curl.LibVtls.Openssl.sourceTU_fn_SSL_ERROR_to_str (SSL_ERROR_to_str_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_bio_cf_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_bio_cf_destroy_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_bio_cf_destroy.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_bio_cf_destroy.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_bio_cf_destroy.retTy rv⌝

theorem ossl_bio_cf_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_bio_cf_destroy" Curl.LibVtls.Openssl.sourceTU_fn_ossl_bio_cf_destroy (ossl_bio_cf_destroy_inferred_spec prog.tags) := by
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

/-- `ossl_cert_status_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_cert_status_request_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_cert_status_request.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_cert_status_request.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_cert_status_request.retTy rv⌝

theorem ossl_cert_status_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_cert_status_request" Curl.LibVtls.Openssl.sourceTU_fn_ossl_cert_status_request (ossl_cert_status_request_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_INFO_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_check_X509_INFO_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_INFO_freefunc_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_INFO_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_INFO_freefunc_type.retTy rv⌝

theorem ossl_check_X509_INFO_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_INFO_freefunc_type" Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_INFO_freefunc_type (ossl_check_X509_INFO_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_INFO_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_check_X509_INFO_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_INFO_sk_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_INFO_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_INFO_sk_type.retTy rv⌝

theorem ossl_check_X509_INFO_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_INFO_sk_type" Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_INFO_sk_type (ossl_check_X509_INFO_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_check_X509_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_freefunc_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_freefunc_type.retTy rv⌝

theorem ossl_check_X509_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_freefunc_type" Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_freefunc_type (ossl_check_X509_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_check_X509_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_sk_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_sk_type.retTy rv⌝

theorem ossl_check_X509_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_sk_type" Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_X509_sk_type (ossl_check_X509_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_GENERAL_NAME_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_check_const_GENERAL_NAME_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type.retTy rv⌝

theorem ossl_check_const_GENERAL_NAME_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_GENERAL_NAME_sk_type" Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type (ossl_check_const_GENERAL_NAME_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_X509_EXTENSION_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_check_const_X509_EXTENSION_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_EXTENSION_sk_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_EXTENSION_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_EXTENSION_sk_type.retTy rv⌝

theorem ossl_check_const_X509_EXTENSION_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_EXTENSION_sk_type" Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_EXTENSION_sk_type (ossl_check_const_X509_EXTENSION_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_X509_INFO_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_check_const_X509_INFO_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_INFO_sk_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_INFO_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_INFO_sk_type.retTy rv⌝

theorem ossl_check_const_X509_INFO_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_INFO_sk_type" Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_INFO_sk_type (ossl_check_const_X509_INFO_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_X509_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_check_const_X509_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_sk_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_sk_type.retTy rv⌝

theorem ossl_check_const_X509_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_sk_type" Curl.LibVtls.Openssl.sourceTU_fn_ossl_check_const_X509_sk_type (ossl_check_const_X509_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_close_all`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ossl_close_all_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_close_all.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_close_all.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_close_all.retTy rv⌝

theorem ossl_close_all_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_close_all" Curl.LibVtls.Openssl.sourceTU_fn_ossl_close_all (ossl_close_all_inferred_spec prog.tags) := by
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

/-- `ossl_data_pending`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition says that the result is canonical and hands the footprint
back: a cell that is only read as it was, any other cell without its value. -/
def ossl_data_pending_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ossl_data_pending.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ossl_data_pending.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 200 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 200) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ossl_data_pending.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 200) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2)

theorem ossl_data_pending_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfilter") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ssl_connect_data") "input_pending" = some (200, (.bitField (.typedef "curl_bit" (.int .u32)) 1 2))) :
    PCMBodyValid prog cfg ext n "ossl_data_pending" Curl.LibVtls.Openssl.sourceTU_fn_ossl_data_pending (ossl_data_pending_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ssl_msg_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def ssl_msg_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_ssl_msg_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_ssl_msg_type.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_ssl_msg_type.retTy rv⌝

theorem ssl_msg_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ssl_msg_type" Curl.LibVtls.Openssl.sourceTU_fn_ssl_msg_type (ssl_msg_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tls_rt_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def tls_rt_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibVtls.Openssl.sourceTU_fn_tls_rt_type.params.map (·.ty)
  retTy := Curl.LibVtls.Openssl.sourceTU_fn_tls_rt_type.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVtls.Openssl.sourceTU_fn_tls_rt_type.retTy rv⌝

theorem tls_rt_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "tls_rt_type" Curl.LibVtls.Openssl.sourceTU_fn_tls_rt_type (tls_rt_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibVtlsOpenssl
