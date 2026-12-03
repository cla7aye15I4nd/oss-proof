import OpenSSL.Code.crypto.ts.«ts_rsp_utils.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ts/ts_rsp_utils.c`: bodies proved under an inferred footprint

`TS_ACCURACY_get_micros`, `TS_ACCURACY_get_millis`, `TS_ACCURACY_get_seconds`,
`TS_RESP_get_status_info`, `TS_RESP_get_token`, `TS_RESP_get_tst_info`,
`TS_STATUS_INFO_get0_failure_info`, `TS_STATUS_INFO_get0_status`, `TS_STATUS_INFO_get0_text`,
`TS_TST_INFO_get_accuracy`, `TS_TST_INFO_get_exts`, `TS_TST_INFO_get_msg_imprint`,
`TS_TST_INFO_get_nonce`, `TS_TST_INFO_get_ordering`, `TS_TST_INFO_get_policy_id`,
`TS_TST_INFO_get_serial`, `TS_TST_INFO_get_time`, `TS_TST_INFO_get_tsa`,
`TS_TST_INFO_set_ordering`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoTsTsRspUtils

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `TS_ACCURACY_get_micros`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_ACCURACY_get_micros_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_micros.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_micros.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_micros.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_ACCURACY_get_micros_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_accuracy_st") "micros" = some (16, (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_ACCURACY_get_micros" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_micros (TS_ACCURACY_get_micros_inferred_spec prog.tags) := by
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

/-- `TS_ACCURACY_get_millis`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_ACCURACY_get_millis_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_millis.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_millis.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_millis.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_ACCURACY_get_millis_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_accuracy_st") "millis" = some (8, (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_ACCURACY_get_millis" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_millis (TS_ACCURACY_get_millis_inferred_spec prog.tags) := by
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

/-- `TS_ACCURACY_get_seconds`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_ACCURACY_get_seconds_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_seconds.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_seconds.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_seconds.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_ACCURACY_get_seconds_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_accuracy_st") "seconds" = some (0, (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_ACCURACY_get_seconds" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_ACCURACY_get_seconds (TS_ACCURACY_get_seconds_inferred_spec prog.tags) := by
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

/-- `TS_RESP_get_status_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_get_status_info_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_status_info.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_status_info.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "TS_STATUS_INFO" (.structTy "TS_status_info_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_status_info.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "TS_STATUS_INFO" (.structTy "TS_status_info_st"))) g.2.2.2

theorem TS_RESP_get_status_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_st") "status_info" = some (0, (.ptr (.typedef "TS_STATUS_INFO" (.structTy "TS_status_info_st"))))) :
    PCMBodyValid prog cfg ext n "TS_RESP_get_status_info" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_status_info (TS_RESP_get_status_info_inferred_spec prog.tags) := by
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

/-- `TS_RESP_get_token`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_get_token_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_token.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_token.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "PKCS7" (.structTy "pkcs7_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_token.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "PKCS7" (.structTy "pkcs7_st"))) g.2.2.2

theorem TS_RESP_get_token_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_st") "token" = some (8, (.ptr (.typedef "PKCS7" (.structTy "pkcs7_st"))))) :
    PCMBodyValid prog cfg ext n "TS_RESP_get_token" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_token (TS_RESP_get_token_inferred_spec prog.tags) := by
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

/-- `TS_RESP_get_tst_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_RESP_get_tst_info_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_tst_info.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_tst_info.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "TS_TST_INFO" (.structTy "TS_tst_info_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_tst_info.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "TS_TST_INFO" (.structTy "TS_tst_info_st"))) g.2.2.2

theorem TS_RESP_get_tst_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_resp_st") "tst_info" = some (16, (.ptr (.typedef "TS_TST_INFO" (.structTy "TS_tst_info_st"))))) :
    PCMBodyValid prog cfg ext n "TS_RESP_get_tst_info" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_RESP_get_tst_info (TS_RESP_get_tst_info_inferred_spec prog.tags) := by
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

/-- `TS_STATUS_INFO_get0_failure_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_STATUS_INFO_get0_failure_info_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_failure_info.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_failure_info.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_failure_info.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_STATUS_INFO_get0_failure_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_status_info_st") "failure_info" = some (16, (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_STATUS_INFO_get0_failure_info" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_failure_info (TS_STATUS_INFO_get0_failure_info_inferred_spec prog.tags) := by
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

/-- `TS_STATUS_INFO_get0_status`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_STATUS_INFO_get0_status_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_status.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_status.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_status.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_STATUS_INFO_get0_status_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_status_info_st") "status" = some (0, (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_STATUS_INFO_get0_status" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_status (TS_STATUS_INFO_get0_status_inferred_spec prog.tags) := by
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

/-- `TS_STATUS_INFO_get0_text`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_STATUS_INFO_get0_text_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_text.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_text.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "stack_st_ASN1_UTF8STRING")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_text.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "stack_st_ASN1_UTF8STRING")) g.2.2.2

theorem TS_STATUS_INFO_get0_text_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_status_info_st") "text" = some (8, (.ptr (.structTy "stack_st_ASN1_UTF8STRING")))) :
    PCMBodyValid prog cfg ext n "TS_STATUS_INFO_get0_text" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_STATUS_INFO_get0_text (TS_STATUS_INFO_get0_text_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_get_accuracy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_get_accuracy_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_accuracy.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_accuracy.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "TS_ACCURACY" (.structTy "TS_accuracy_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_accuracy.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "TS_ACCURACY" (.structTy "TS_accuracy_st"))) g.2.2.2

theorem TS_TST_INFO_get_accuracy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "accuracy" = some (40, (.ptr (.typedef "TS_ACCURACY" (.structTy "TS_accuracy_st"))))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_get_accuracy" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_accuracy (TS_TST_INFO_get_accuracy_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_get_exts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_get_exts_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_exts.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_exts.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_exts.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2

theorem TS_TST_INFO_get_exts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "extensions" = some (72, (.ptr (.structTy "stack_st_X509_EXTENSION")))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_get_exts" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_exts (TS_TST_INFO_get_exts_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_get_msg_imprint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_get_msg_imprint_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_msg_imprint.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_msg_imprint.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "TS_MSG_IMPRINT" (.structTy "TS_msg_imprint_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_msg_imprint.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "TS_MSG_IMPRINT" (.structTy "TS_msg_imprint_st"))) g.2.2.2

theorem TS_TST_INFO_get_msg_imprint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "msg_imprint" = some (16, (.ptr (.typedef "TS_MSG_IMPRINT" (.structTy "TS_msg_imprint_st"))))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_get_msg_imprint" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_msg_imprint (TS_TST_INFO_get_msg_imprint_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_get_nonce`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_get_nonce_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_nonce.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_nonce.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_nonce.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_TST_INFO_get_nonce_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "nonce" = some (56, (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_get_nonce" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_nonce (TS_TST_INFO_get_nonce_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_get_ordering`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_get_ordering_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_ordering.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_ordering.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.typedef "ASN1_BOOLEAN" (.int .i32)) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_ordering.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.typedef "ASN1_BOOLEAN" (.int .i32)) (.int .i32 g.2.2.2)

theorem TS_TST_INFO_get_ordering_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "ordering" = some (48, (.typedef "ASN1_BOOLEAN" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_get_ordering" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_ordering (TS_TST_INFO_get_ordering_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_get_policy_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_get_policy_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_policy_id.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_policy_id.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_policy_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2

theorem TS_TST_INFO_get_policy_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "policy_id" = some (8, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_get_policy_id" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_policy_id (TS_TST_INFO_get_policy_id_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_get_serial`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_get_serial_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_serial.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_serial.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_serial.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_TST_INFO_get_serial_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "serial" = some (24, (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_get_serial" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_serial (TS_TST_INFO_get_serial_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_get_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_get_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_time.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_time.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_time.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_TST_INFO_get_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "time" = some (32, (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_get_time" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_time (TS_TST_INFO_get_time_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_get_tsa`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_get_tsa_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_tsa.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_tsa.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_tsa.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))) g.2.2.2

theorem TS_TST_INFO_get_tsa_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "tsa" = some (64, (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_get_tsa" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_get_tsa (TS_TST_INFO_get_tsa_inferred_spec prog.tags) := by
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

/-- `TS_TST_INFO_set_ordering`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_TST_INFO_set_ordering_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_set_ordering.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_set_ordering.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "ASN1_BOOLEAN" (.int .i32))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_set_ordering.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "ASN1_BOOLEAN" (.int .i32))

theorem TS_TST_INFO_set_ordering_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_tst_info_st") "ordering" = some (48, (.typedef "ASN1_BOOLEAN" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "TS_TST_INFO_set_ordering" OpenSSL.CryptoTs.TsRspUtils.sourceTU_fn_TS_TST_INFO_set_ordering (TS_TST_INFO_set_ordering_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoTsTsRspUtils
