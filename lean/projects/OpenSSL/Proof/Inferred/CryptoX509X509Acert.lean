import OpenSSL.Code.crypto.x509.«x509_acert.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/x509_acert.c`: bodies proved under an inferred footprint

`OSSL_ISSUER_SERIAL_get0_issuerUID`, `OSSL_ISSUER_SERIAL_get0_serial`, `X509_ACERT_INFO_it`,
`X509_ACERT_ISSUER_V2FORM_it`, `X509_ACERT_ISSUER_it`, `X509_ACERT_get0_extensions`,
`X509_ACERT_get0_holder_baseCertId`, `X509_ACERT_get0_holder_digest`,
`X509_ACERT_get0_holder_entityName`, `X509_ACERT_get0_info_sigalg`, `X509_ACERT_get0_issuerUID`,
`X509_ACERT_get0_notAfter`, `X509_ACERT_get0_notBefore`, `X509_ACERT_get0_serialNumber`,
`X509_ACERT_get0_signature`, `X509_ACERT_it`, `X509_HOLDER_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509X509Acert

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_ISSUER_SERIAL_get0_issuerUID`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_ISSUER_SERIAL_get0_issuerUID_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_OSSL_ISSUER_SERIAL_get0_issuerUID.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_OSSL_ISSUER_SERIAL_get0_issuerUID.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_OSSL_ISSUER_SERIAL_get0_issuerUID.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem OSSL_ISSUER_SERIAL_get0_issuerUID_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_issuer_serial_st") "issuerUID" = some (32, (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_ISSUER_SERIAL_get0_issuerUID" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_OSSL_ISSUER_SERIAL_get0_issuerUID (OSSL_ISSUER_SERIAL_get0_issuerUID_inferred_spec prog.tags) := by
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

/-- `OSSL_ISSUER_SERIAL_get0_serial`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_ISSUER_SERIAL_get0_serial_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_OSSL_ISSUER_SERIAL_get0_serial.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_OSSL_ISSUER_SERIAL_get0_serial.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_OSSL_ISSUER_SERIAL_get0_serial.retTy rv⌝

theorem OSSL_ISSUER_SERIAL_get0_serial_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_issuer_serial_st") "serial" = some (8, (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))) :
    PCMBodyValid prog cfg ext n "OSSL_ISSUER_SERIAL_get0_serial" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_OSSL_ISSUER_SERIAL_get0_serial (OSSL_ISSUER_SERIAL_get0_serial_inferred_spec prog.tags) := by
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

/-- `X509_ACERT_INFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_ACERT_INFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_INFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_INFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_INFO_it.retTy rv⌝

theorem X509_ACERT_INFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_ACERT_INFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_INFO_it" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_INFO_it (X509_ACERT_INFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_ISSUER_V2FORM_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_ACERT_ISSUER_V2FORM_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_ISSUER_V2FORM_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_ISSUER_V2FORM_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_ISSUER_V2FORM_it.retTy rv⌝

theorem X509_ACERT_ISSUER_V2FORM_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_ACERT_ISSUER_V2FORM_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_ISSUER_V2FORM_it" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_ISSUER_V2FORM_it (X509_ACERT_ISSUER_V2FORM_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_ISSUER_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_ACERT_ISSUER_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_ISSUER_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_ISSUER_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_ISSUER_it.retTy rv⌝

theorem X509_ACERT_ISSUER_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_ACERT_ISSUER_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_ISSUER_it" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_ISSUER_it (X509_ACERT_ISSUER_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_extensions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_extensions_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_extensions.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_extensions.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.1 (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_extensions.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.1 (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION"))) g.2.2.2.2.2

theorem X509_ACERT_get0_extensions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "acinfo" = some (0, (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_info_st") "extensions" = some (136, (.ptr (.typedef "X509_EXTENSIONS" (.structTy "stack_st_X509_EXTENSION"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_extensions" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_extensions (X509_ACERT_get0_extensions_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_holder_baseCertId`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_holder_baseCertId_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_baseCertId.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_baseCertId.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "OSSL_ISSUER_SERIAL" (.structTy "ossl_issuer_serial_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_baseCertId.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "OSSL_ISSUER_SERIAL" (.structTy "ossl_issuer_serial_st"))) g.2.2.2.2.2

theorem X509_ACERT_get0_holder_baseCertId_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "acinfo" = some (0, (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_info_st") "holder" = some (24, (.typedef "X509_HOLDER" (.structTy "X509_holder_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_holder_st") "baseCertificateID" = some (0, (.ptr (.typedef "OSSL_ISSUER_SERIAL" (.structTy "ossl_issuer_serial_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_holder_baseCertId" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_baseCertId (X509_ACERT_get0_holder_baseCertId_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_holder_digest`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_holder_digest_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_digest.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_digest.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.typedef "OSSL_OBJECT_DIGEST_INFO" (.structTy "ossl_object_digest_info_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_digest.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.typedef "OSSL_OBJECT_DIGEST_INFO" (.structTy "ossl_object_digest_info_st"))) g.2.2.2.2.2

theorem X509_ACERT_get0_holder_digest_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "acinfo" = some (0, (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_info_st") "holder" = some (24, (.typedef "X509_HOLDER" (.structTy "X509_holder_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_holder_st") "objectDigestInfo" = some (16, (.ptr (.typedef "OSSL_OBJECT_DIGEST_INFO" (.structTy "ossl_object_digest_info_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_holder_digest" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_digest (X509_ACERT_get0_holder_digest_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_holder_entityName`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_holder_entityName_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_entityName.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_entityName.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.structTy "stack_st_GENERAL_NAME")) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_entityName.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.structTy "stack_st_GENERAL_NAME")) g.2.2.2.2.2

theorem X509_ACERT_get0_holder_entityName_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "acinfo" = some (0, (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_info_st") "holder" = some (24, (.typedef "X509_HOLDER" (.structTy "X509_holder_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_holder_st") "entityName" = some (8, (.ptr (.structTy "stack_st_GENERAL_NAME")))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_holder_entityName" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_holder_entityName (X509_ACERT_get0_holder_entityName_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_info_sigalg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_info_sigalg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_info_sigalg.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_info_sigalg.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_info_sigalg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)))

theorem X509_ACERT_get0_info_sigalg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "acinfo" = some (0, (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_info_st") "signature" = some (64, (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_info_sigalg" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_info_sigalg (X509_ACERT_get0_info_sigalg_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_issuerUID`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_issuerUID_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_issuerUID.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_issuerUID.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 128) g.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_issuerUID.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 128) g.2.2.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2

theorem X509_ACERT_get0_issuerUID_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "acinfo" = some (0, (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_info_st") "issuerUID" = some (128, (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_issuerUID" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_issuerUID (X509_ACERT_get0_issuerUID_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_notAfter`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_notAfter_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_notAfter.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_notAfter.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_notAfter.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2.2.2

theorem X509_ACERT_get0_notAfter_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "acinfo" = some (0, (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_info_st") "validityPeriod" = some (104, (.typedef "X509_VAL" (.structTy "X509_val_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_val_st") "notAfter" = some (8, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_notAfter" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_notAfter (X509_ACERT_get0_notAfter_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_notBefore`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_notBefore_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_notBefore.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_notBefore.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 104 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 104) g.2.2.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_notBefore.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 104) g.2.2.2.2.1 (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))) g.2.2.2.2.2

theorem X509_ACERT_get0_notBefore_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "acinfo" = some (0, (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_info_st") "validityPeriod" = some (104, (.typedef "X509_VAL" (.structTy "X509_val_st"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "X509_val_st") "notBefore" = some (0, (.ptr (.typedef "ASN1_TIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_notBefore" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_notBefore (X509_ACERT_get0_notBefore_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_serialNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_serialNumber_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_serialNumber.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_serialNumber.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_serialNumber.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2 (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)))

theorem X509_ACERT_get0_serialNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "acinfo" = some (0, (.ptr (.typedef "X509_ACERT_INFO" (.structTy "X509_acert_info_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_info_st") "serialNumber" = some (80, (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_serialNumber" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_serialNumber (X509_ACERT_get0_serialNumber_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ACERT_get0_signature`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ACERT_get0_signature_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_signature.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_signature.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.ptr (.const_ (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_signature.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2 + 0) (.ptr (.const_ (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))

theorem X509_ACERT_get0_signature_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_acert_st") "signature" = some (24, (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_acert_st") "sig_alg" = some (8, (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_get0_signature" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_get0_signature (X509_ACERT_get0_signature_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2⟩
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

/-- `X509_ACERT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_ACERT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_it.retTy rv⌝

theorem X509_ACERT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_ACERT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ACERT_it" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_ACERT_it (X509_ACERT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_HOLDER_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_HOLDER_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_HOLDER_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_HOLDER_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_HOLDER_it.retTy rv⌝

theorem X509_HOLDER_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_HOLDER_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_HOLDER_it" OpenSSL.CryptoX509.X509Acert.sourceTU_fn_X509_HOLDER_it (X509_HOLDER_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509X509Acert
