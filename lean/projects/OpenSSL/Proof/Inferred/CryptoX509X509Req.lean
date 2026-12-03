import OpenSSL.Code.crypto.x509.«x509_req.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_req.c`: bodies proved under an inferred footprint

`X509_REQ_get0_signature`, `X509_REQ_get_X509_PUBKEY`, `X509_REQ_get_extension_nids`,
`X509_REQ_get_subject_name`, `X509_REQ_set_extension_nids`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509Req

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_REQ_get0_signature`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_REQ_get0_signature_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get0_signature.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get0_signature.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get0_signature.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))

theorem X509_REQ_get0_signature_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_req_st") "signature" = some (72, (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_req_st") "sig_alg" = some (56, (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))) :
    PCMBodyValid prog cfg ext n "X509_REQ_get0_signature" OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get0_signature (X509_REQ_get0_signature_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_REQ_get_X509_PUBKEY`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_REQ_get_X509_PUBKEY_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_X509_PUBKEY.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_X509_PUBKEY.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_X509_PUBKEY.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))) g.2.2.2

theorem X509_REQ_get_X509_PUBKEY_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_req_st") "req_info" = some (0, (.typedef "X509_REQ_INFO" (.structTy "X509_req_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_req_info_st") "pubkey" = some (40, (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))))) :
    PCMBodyValid prog cfg ext n "X509_REQ_get_X509_PUBKEY" OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_X509_PUBKEY (X509_REQ_get_X509_PUBKEY_inferred_spec prog.tags) := by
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

/-- `X509_REQ_get_extension_nids`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_REQ_get_extension_nids_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_extension_nids.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_extension_nids.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.int .i32)) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_extension_nids.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.int .i32)) g.2

theorem X509_REQ_get_extension_nids_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_REQ_get_extension_nids" ++ prog.globalEnv).lookup "ext_nids" = some (b0, (.ptr (.int .i32)))) :
    PCMBodyValid prog cfg ext n "X509_REQ_get_extension_nids" OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_extension_nids (X509_REQ_get_extension_nids_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_REQ_get_subject_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_REQ_get_subject_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_subject_name.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_subject_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_subject_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2

theorem X509_REQ_get_subject_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_req_st") "req_info" = some (0, (.typedef "X509_REQ_INFO" (.structTy "X509_req_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_req_info_st") "subject" = some (32, (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))))) :
    PCMBodyValid prog cfg ext n "X509_REQ_get_subject_name" OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_get_subject_name (X509_REQ_get_subject_name_inferred_spec prog.tags) := by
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

/-- `X509_REQ_set_extension_nids`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_REQ_set_extension_nids_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_set_extension_nids.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_set_extension_nids.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags b1 0 (.ptr (.int .i32))
  post := fun _ _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_set_extension_nids.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.ptr (.int .i32))

theorem X509_REQ_set_extension_nids_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "X509_REQ_set_extension_nids" ++ prog.globalEnv).lookup "ext_nids" = some (b1, (.ptr (.int .i32)))) :
    PCMBodyValid prog cfg ext n "X509_REQ_set_extension_nids" OpenSSL.CryptoX509.X509Req.sourceTU_fn_X509_REQ_set_extension_nids (X509_REQ_set_extension_nids_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509Req
