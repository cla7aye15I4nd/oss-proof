import OpenSSL.Code.crypto.cms.«cms_sd.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/cms/cms_sd.c`: bodies proved under an inferred footprint

`CMS_SignerInfo_get0_algs`, `CMS_SignerInfo_get0_md_ctx`, `CMS_SignerInfo_get0_pkey_ctx`,
`CMS_SignerInfo_get0_signature`, `CMS_SignerInfo_get0_signer_cert`,
`ossl_check_CMS_SignerInfo_sk_type`, `ossl_check_CMS_SignerInfo_type`,
`ossl_check_X509_ALGOR_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCmsCmsSd

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_SignerInfo_get0_algs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CMS_SignerInfo_get0_algs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_algs.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_algs.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509" (.structTy "x509_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_algs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509" (.structTy "x509_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))

theorem CMS_SignerInfo_get0_algs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "CMS_SignerInfo_st") "pkey" = some (64, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "CMS_SignerInfo_st") "signer" = some (56, (.ptr (.typedef "X509" (.structTy "x509_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "CMS_SignerInfo_st") "digestAlgorithm" = some (16, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "CMS_SignerInfo_st") "signatureAlgorithm" = some (32, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_SignerInfo_get0_algs" OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_algs (CMS_SignerInfo_get0_algs_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v4, v6, v2, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_SignerInfo_get0_md_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CMS_SignerInfo_get0_md_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_md_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_md_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_md_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))) g.2.2.2

theorem CMS_SignerInfo_get0_md_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "CMS_SignerInfo_st") "mctx" = some (72, (.ptr (.typedef "EVP_MD_CTX" (.structTy "evp_md_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_SignerInfo_get0_md_ctx" OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_md_ctx (CMS_SignerInfo_get0_md_ctx_inferred_spec prog.tags) := by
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

/-- `CMS_SignerInfo_get0_pkey_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CMS_SignerInfo_get0_pkey_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_pkey_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_pkey_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_pkey_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st"))) g.2.2.2

theorem CMS_SignerInfo_get0_pkey_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "CMS_SignerInfo_st") "pctx" = some (80, (.ptr (.typedef "EVP_PKEY_CTX" (.structTy "evp_pkey_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_SignerInfo_get0_pkey_ctx" OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_pkey_ctx (CMS_SignerInfo_get0_pkey_ctx_inferred_spec prog.tags) := by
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

/-- `CMS_SignerInfo_get0_signature`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CMS_SignerInfo_get0_signature_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_signature.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_signature.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_signature.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem CMS_SignerInfo_get0_signature_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "CMS_SignerInfo_st") "signature" = some (40, (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_SignerInfo_get0_signature" OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_signature (CMS_SignerInfo_get0_signature_inferred_spec prog.tags) := by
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

/-- `CMS_SignerInfo_get0_signer_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CMS_SignerInfo_get0_signer_cert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_signer_cert.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_signer_cert.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_signer_cert.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr (.typedef "X509" (.structTy "x509_st"))) g.2.2.2

theorem CMS_SignerInfo_get0_signer_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "CMS_SignerInfo_st") "signer" = some (56, (.ptr (.typedef "X509" (.structTy "x509_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_SignerInfo_get0_signer_cert" OpenSSL.CryptoCms.CmsSd.sourceTU_fn_CMS_SignerInfo_get0_signer_cert (CMS_SignerInfo_get0_signer_cert_inferred_spec prog.tags) := by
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

/-- `ossl_check_CMS_SignerInfo_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CMS_SignerInfo_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_CMS_SignerInfo_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_CMS_SignerInfo_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_CMS_SignerInfo_sk_type.retTy rv⌝

theorem ossl_check_CMS_SignerInfo_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CMS_SignerInfo_sk_type" OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_CMS_SignerInfo_sk_type (ossl_check_CMS_SignerInfo_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_CMS_SignerInfo_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CMS_SignerInfo_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_CMS_SignerInfo_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_CMS_SignerInfo_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_CMS_SignerInfo_type.retTy rv⌝

theorem ossl_check_CMS_SignerInfo_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CMS_SignerInfo_type" OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_CMS_SignerInfo_type (ossl_check_CMS_SignerInfo_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_ALGOR_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_ALGOR_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_X509_ALGOR_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_X509_ALGOR_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_X509_ALGOR_type.retTy rv⌝

theorem ossl_check_X509_ALGOR_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_ALGOR_type" OpenSSL.CryptoCms.CmsSd.sourceTU_fn_ossl_check_X509_ALGOR_type (ossl_check_X509_ALGOR_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCmsCmsSd
