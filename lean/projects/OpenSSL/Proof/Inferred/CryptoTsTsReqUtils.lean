import OpenSSL.Code.crypto.ts.«ts_req_utils.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ts/ts_req_utils.c`: bodies proved under an inferred footprint

`TS_MSG_IMPRINT_get_algo`, `TS_MSG_IMPRINT_get_msg`, `TS_REQ_get_cert_req`, `TS_REQ_get_exts`,
`TS_REQ_get_msg_imprint`, `TS_REQ_get_nonce`, `TS_REQ_get_policy_id`, `TS_REQ_set_cert_req`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoTsTsReqUtils

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `TS_MSG_IMPRINT_get_algo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_MSG_IMPRINT_get_algo_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_MSG_IMPRINT_get_algo.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_MSG_IMPRINT_get_algo.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_MSG_IMPRINT_get_algo.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2

theorem TS_MSG_IMPRINT_get_algo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_msg_imprint_st") "hash_algo" = some (0, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))) :
    PCMBodyValid prog cfg ext n "TS_MSG_IMPRINT_get_algo" OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_MSG_IMPRINT_get_algo (TS_MSG_IMPRINT_get_algo_inferred_spec prog.tags) := by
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

/-- `TS_MSG_IMPRINT_get_msg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_MSG_IMPRINT_get_msg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_MSG_IMPRINT_get_msg.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_MSG_IMPRINT_get_msg.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_MSG_IMPRINT_get_msg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_MSG_IMPRINT_get_msg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_msg_imprint_st") "hashed_msg" = some (8, (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_MSG_IMPRINT_get_msg" OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_MSG_IMPRINT_get_msg (TS_MSG_IMPRINT_get_msg_inferred_spec prog.tags) := by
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

/-- `TS_REQ_get_cert_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_REQ_get_cert_req_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_cert_req.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_cert_req.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "ASN1_BOOLEAN" (.int .i32)) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_cert_req.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "ASN1_BOOLEAN" (.int .i32)) (.int .i32 g.2.2.2)

theorem TS_REQ_get_cert_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_req_st") "cert_req" = some (32, (.typedef "ASN1_BOOLEAN" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "TS_REQ_get_cert_req" OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_cert_req (TS_REQ_get_cert_req_inferred_spec prog.tags) := by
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

/-- `TS_REQ_get_exts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_REQ_get_exts_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_exts.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_exts.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_exts.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2

theorem TS_REQ_get_exts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_req_st") "extensions" = some (40, (.ptr (.structTy "stack_st_X509_EXTENSION")))) :
    PCMBodyValid prog cfg ext n "TS_REQ_get_exts" OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_exts (TS_REQ_get_exts_inferred_spec prog.tags) := by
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

/-- `TS_REQ_get_msg_imprint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_REQ_get_msg_imprint_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_msg_imprint.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_msg_imprint.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "TS_MSG_IMPRINT" (.structTy "TS_msg_imprint_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_msg_imprint.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "TS_MSG_IMPRINT" (.structTy "TS_msg_imprint_st"))) g.2.2.2

theorem TS_REQ_get_msg_imprint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_req_st") "msg_imprint" = some (8, (.ptr (.typedef "TS_MSG_IMPRINT" (.structTy "TS_msg_imprint_st"))))) :
    PCMBodyValid prog cfg ext n "TS_REQ_get_msg_imprint" OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_msg_imprint (TS_REQ_get_msg_imprint_inferred_spec prog.tags) := by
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

/-- `TS_REQ_get_nonce`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_REQ_get_nonce_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_nonce.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_nonce.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_nonce.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2

theorem TS_REQ_get_nonce_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_req_st") "nonce" = some (24, (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "TS_REQ_get_nonce" OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_nonce (TS_REQ_get_nonce_inferred_spec prog.tags) := by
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

/-- `TS_REQ_get_policy_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_REQ_get_policy_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_policy_id.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_policy_id.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_policy_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2

theorem TS_REQ_get_policy_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_req_st") "policy_id" = some (16, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))))) :
    PCMBodyValid prog cfg ext n "TS_REQ_get_policy_id" OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_get_policy_id (TS_REQ_get_policy_id_inferred_spec prog.tags) := by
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

/-- `TS_REQ_set_cert_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def TS_REQ_set_cert_req_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_set_cert_req.params.map (·.ty)
  retTy := OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_set_cert_req.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "ASN1_BOOLEAN" (.int .i32))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_set_cert_req.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "ASN1_BOOLEAN" (.int .i32))

theorem TS_REQ_set_cert_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "TS_req_st") "cert_req" = some (32, (.typedef "ASN1_BOOLEAN" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "TS_REQ_set_cert_req" OpenSSL.CryptoTs.TsReqUtils.sourceTU_fn_TS_REQ_set_cert_req (TS_REQ_set_cert_req_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoTsTsReqUtils
