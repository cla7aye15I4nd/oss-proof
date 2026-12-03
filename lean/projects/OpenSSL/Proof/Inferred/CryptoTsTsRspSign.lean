import OpenSSL.Code.crypto.ts.«ts_rsp_sign.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ts/ts_rsp_sign.c`: bodies proved under an inferred footprint

`TS_RESP_CTX_add_flags`, `TS_RESP_CTX_get_request`, `TS_RESP_CTX_get_tst_info`,
`TS_RESP_CTX_set_clock_precision_digits`, `TS_RESP_CTX_set_ess_cert_id_digest`,
`TS_RESP_CTX_set_extension_cb`, `TS_RESP_CTX_set_serial_cb`, `TS_RESP_CTX_set_signer_digest`,
`TS_RESP_CTX_set_time_cb`, `ts_RESP_CTX_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoTsTsRspSign

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `TS_RESP_CTX_add_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_CTX_add_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_add_flags.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_add_flags.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 92 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 92) (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_add_flags.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 92) (.int .u32)

theorem TS_RESP_CTX_add_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "flags" = some (92, (.int .u32))) :
    PCMBodyValid prog cfg ext n "TS_RESP_CTX_add_flags" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_add_flags (TS_RESP_CTX_add_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `TS_RESP_CTX_get_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_CTX_get_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_get_request.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_get_request.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 144 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.ptr (.typedef "TS_REQ" (.structTy "TS_req_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_get_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.ptr (.typedef "TS_REQ" (.structTy "TS_req_st"))) g.2.2.2

theorem TS_RESP_CTX_get_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "request" = some (144, (.ptr (.typedef "TS_REQ" (.structTy "TS_req_st"))))) :
    PCMBodyValid prog cfg ext n "TS_RESP_CTX_get_request" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_get_request (TS_RESP_CTX_get_request_inferred_spec prog.tags) := by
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

/-- `TS_RESP_CTX_get_tst_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_CTX_get_tst_info_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_get_tst_info.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_get_tst_info.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.typedef "TS_TST_INFO" (.structTy "TS_tst_info_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_get_tst_info.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.typedef "TS_TST_INFO" (.structTy "TS_tst_info_st"))) g.2.2.2

theorem TS_RESP_CTX_get_tst_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "tst_info" = some (160, (.ptr (.typedef "TS_TST_INFO" (.structTy "TS_tst_info_st"))))) :
    PCMBodyValid prog cfg ext n "TS_RESP_CTX_get_tst_info" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_get_tst_info (TS_RESP_CTX_get_tst_info_inferred_spec prog.tags) := by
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

/-- `TS_RESP_CTX_set_clock_precision_digits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_CTX_set_clock_precision_digits_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_clock_precision_digits.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_clock_precision_digits.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_clock_precision_digits.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.int .u32)

theorem TS_RESP_CTX_set_clock_precision_digits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "clock_precision_digits" = some (88, (.int .u32))) :
    PCMBodyValid prog cfg ext n "TS_RESP_CTX_set_clock_precision_digits" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_clock_precision_digits (TS_RESP_CTX_set_clock_precision_digits_inferred_spec prog.tags) := by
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

/-- `TS_RESP_CTX_set_ess_cert_id_digest`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_CTX_set_ess_cert_id_digest_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_ess_cert_id_digest.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_ess_cert_id_digest.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_ess_cert_id_digest.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))

theorem TS_RESP_CTX_set_ess_cert_id_digest_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "ess_cert_id_digest" = some (24, (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))))) :
    PCMBodyValid prog cfg ext n "TS_RESP_CTX_set_ess_cert_id_digest" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_ess_cert_id_digest (TS_RESP_CTX_set_ess_cert_id_digest_inferred_spec prog.tags) := by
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

/-- `TS_RESP_CTX_set_extension_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_CTX_set_extension_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_extension_cb.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_extension_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 136 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.typedef "TS_extension_cb" (.fnPtr (.int .i32) [(.ptr (.structTy "TS_resp_ctx")), (.ptr (.typedef "X509_EXTENSION" (.structTy "X509_extension_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_extension_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.typedef "TS_extension_cb" (.fnPtr (.int .i32) [(.ptr (.structTy "TS_resp_ctx")), (.ptr (.typedef "X509_EXTENSION" (.structTy "X509_extension_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 136) (.ptr .void)

theorem TS_RESP_CTX_set_extension_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "extension_cb" = some (128, (.typedef "TS_extension_cb" (.fnPtr (.int .i32) [(.ptr (.structTy "TS_resp_ctx")), (.ptr (.typedef "X509_EXTENSION" (.structTy "X509_extension_st"))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "extension_cb_data" = some (136, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "TS_RESP_CTX_set_extension_cb" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_extension_cb (TS_RESP_CTX_set_extension_cb_inferred_spec prog.tags) := by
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

/-- `TS_RESP_CTX_set_serial_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_CTX_set_serial_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_serial_cb.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_serial_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 104 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "TS_serial_cb" (.fnPtr (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) [(.ptr (.structTy "TS_resp_ctx")), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_serial_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 96) (.typedef "TS_serial_cb" (.fnPtr (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) [(.ptr (.structTy "TS_resp_ctx")), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 104) (.ptr .void)

theorem TS_RESP_CTX_set_serial_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "serial_cb" = some (96, (.typedef "TS_serial_cb" (.fnPtr (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) [(.ptr (.structTy "TS_resp_ctx")), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "serial_cb_data" = some (104, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "TS_RESP_CTX_set_serial_cb" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_serial_cb (TS_RESP_CTX_set_serial_cb_inferred_spec prog.tags) := by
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

/-- `TS_RESP_CTX_set_signer_digest`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_CTX_set_signer_digest_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_signer_digest.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_signer_digest.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_signer_digest.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st"))))

theorem TS_RESP_CTX_set_signer_digest_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "signer_md" = some (16, (.ptr (.const_ (.typedef "EVP_MD" (.structTy "evp_md_st")))))) :
    PCMBodyValid prog cfg ext n "TS_RESP_CTX_set_signer_digest" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_signer_digest (TS_RESP_CTX_set_signer_digest_inferred_spec prog.tags) := by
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

/-- `TS_RESP_CTX_set_time_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_CTX_set_time_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_time_cb.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_time_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 120 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "TS_time_cb" (.fnPtr (.int .i32) [(.ptr (.structTy "TS_resp_ctx")), (.ptr .void), (.ptr (.int .i64)), (.ptr (.int .i64))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_time_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 112) (.typedef "TS_time_cb" (.fnPtr (.int .i32) [(.ptr (.structTy "TS_resp_ctx")), (.ptr .void), (.ptr (.int .i64)), (.ptr (.int .i64))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 120) (.ptr .void)

theorem TS_RESP_CTX_set_time_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "time_cb" = some (112, (.typedef "TS_time_cb" (.fnPtr (.int .i32) [(.ptr (.structTy "TS_resp_ctx")), (.ptr .void), (.ptr (.int .i64)), (.ptr (.int .i64))] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "time_cb_data" = some (120, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "TS_RESP_CTX_set_time_cb" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_TS_RESP_CTX_set_time_cb (TS_RESP_CTX_set_time_cb_inferred_spec prog.tags) := by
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

/-- `ts_RESP_CTX_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ts_RESP_CTX_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_ts_RESP_CTX_init.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_ts_RESP_CTX_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 160 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 144) (.ptr (.typedef "TS_REQ" (.structTy "TS_req_st"))) ∗
    PointsToAny tags g.1 (g.2 + 152) (.ptr (.typedef "TS_RESP" (.structTy "TS_resp_st"))) ∗
    PointsToAny tags g.1 (g.2 + 160) (.ptr (.typedef "TS_TST_INFO" (.structTy "TS_tst_info_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_ts_RESP_CTX_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 144) (.ptr (.typedef "TS_REQ" (.structTy "TS_req_st"))) ∗
    PointsToAny tags g.1 (g.2 + 152) (.ptr (.typedef "TS_RESP" (.structTy "TS_resp_st"))) ∗
    PointsToAny tags g.1 (g.2 + 160) (.ptr (.typedef "TS_TST_INFO" (.structTy "TS_tst_info_st")))

theorem ts_RESP_CTX_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "request" = some (144, (.ptr (.typedef "TS_REQ" (.structTy "TS_req_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "response" = some (152, (.ptr (.typedef "TS_RESP" (.structTy "TS_resp_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "TS_resp_ctx") "tst_info" = some (160, (.ptr (.typedef "TS_TST_INFO" (.structTy "TS_tst_info_st"))))) :
    PCMBodyValid prog cfg ext n "ts_RESP_CTX_init" OpenSSL.CryptoTs.TsRspSign.sourceTU_fn_ts_RESP_CTX_init (ts_RESP_CTX_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoTsTsRspSign
