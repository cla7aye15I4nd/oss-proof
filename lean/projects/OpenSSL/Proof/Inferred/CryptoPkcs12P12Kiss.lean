import OpenSSL.Code.crypto.pkcs12.«p12_kiss.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/pkcs12/p12_kiss.c`: bodies proved under an inferred footprint

`PKCS12_PARSE_CTX_set_ca`, `PKCS12_PARSE_CTX_set_cert`, `PKCS12_PARSE_CTX_set_pkey`,
`PKCS12_PARSE_CTX_set_skeys`, `ossl_check_EVP_SKEY_sk_type`, `ossl_check_EVP_SKEY_type`,
`ossl_check_X509_type`, `ossl_check_const_EVP_SKEY_sk_type`,
`ossl_check_const_PKCS12_SAFEBAG_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoPkcs12P12Kiss

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS12_PARSE_CTX_set_ca`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PKCS12_PARSE_CTX_set_ca_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_ca.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_ca.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.ptr (.structTy "stack_st_X509")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_ca.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.ptr (.structTy "stack_st_X509")))

theorem PKCS12_PARSE_CTX_set_ca_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pkcs12_parse_ctx_st") "ca" = some (16, (.ptr (.ptr (.structTy "stack_st_X509"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_PARSE_CTX_set_ca" OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_ca (PKCS12_PARSE_CTX_set_ca_inferred_spec prog.tags) := by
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

/-- `PKCS12_PARSE_CTX_set_cert`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PKCS12_PARSE_CTX_set_cert_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_cert.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_cert.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.ptr (.typedef "X509" (.structTy "x509_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_cert.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.ptr (.typedef "X509" (.structTy "x509_st"))))

theorem PKCS12_PARSE_CTX_set_cert_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pkcs12_parse_ctx_st") "cert" = some (8, (.ptr (.ptr (.typedef "X509" (.structTy "x509_st")))))) :
    PCMBodyValid prog cfg ext n "PKCS12_PARSE_CTX_set_cert" OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_cert (PKCS12_PARSE_CTX_set_cert_inferred_spec prog.tags) := by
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

/-- `PKCS12_PARSE_CTX_set_pkey`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PKCS12_PARSE_CTX_set_pkey_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_pkey.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_pkey.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_pkey.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))))

theorem PKCS12_PARSE_CTX_set_pkey_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pkcs12_parse_ctx_st") "pkey" = some (0, (.ptr (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))))) :
    PCMBodyValid prog cfg ext n "PKCS12_PARSE_CTX_set_pkey" OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_pkey (PKCS12_PARSE_CTX_set_pkey_inferred_spec prog.tags) := by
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

/-- `PKCS12_PARSE_CTX_set_skeys`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PKCS12_PARSE_CTX_set_skeys_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_skeys.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_skeys.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.ptr (.structTy "stack_st_EVP_SKEY")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_skeys.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.ptr (.structTy "stack_st_EVP_SKEY")))

theorem PKCS12_PARSE_CTX_set_skeys_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pkcs12_parse_ctx_st") "skeys" = some (24, (.ptr (.ptr (.structTy "stack_st_EVP_SKEY"))))) :
    PCMBodyValid prog cfg ext n "PKCS12_PARSE_CTX_set_skeys" OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_PKCS12_PARSE_CTX_set_skeys (PKCS12_PARSE_CTX_set_skeys_inferred_spec prog.tags) := by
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

/-- `ossl_check_EVP_SKEY_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_EVP_SKEY_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_EVP_SKEY_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_EVP_SKEY_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_EVP_SKEY_sk_type.retTy rv⌝

theorem ossl_check_EVP_SKEY_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_EVP_SKEY_sk_type" OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_EVP_SKEY_sk_type (ossl_check_EVP_SKEY_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_EVP_SKEY_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_EVP_SKEY_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_EVP_SKEY_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_EVP_SKEY_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_EVP_SKEY_type.retTy rv⌝

theorem ossl_check_EVP_SKEY_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_EVP_SKEY_type" OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_EVP_SKEY_type (ossl_check_EVP_SKEY_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_X509_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_X509_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_X509_type.retTy rv⌝

theorem ossl_check_X509_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_type" OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_X509_type (ossl_check_X509_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_EVP_SKEY_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_EVP_SKEY_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_const_EVP_SKEY_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_const_EVP_SKEY_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_const_EVP_SKEY_sk_type.retTy rv⌝

theorem ossl_check_const_EVP_SKEY_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_EVP_SKEY_sk_type" OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_const_EVP_SKEY_sk_type (ossl_check_const_EVP_SKEY_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_PKCS12_SAFEBAG_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_PKCS12_SAFEBAG_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_const_PKCS12_SAFEBAG_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_const_PKCS12_SAFEBAG_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_const_PKCS12_SAFEBAG_sk_type.retTy rv⌝

theorem ossl_check_const_PKCS12_SAFEBAG_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_PKCS12_SAFEBAG_sk_type" OpenSSL.CryptoPkcs12.P12Kiss.sourceTU_fn_ossl_check_const_PKCS12_SAFEBAG_sk_type (ossl_check_const_PKCS12_SAFEBAG_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoPkcs12P12Kiss
