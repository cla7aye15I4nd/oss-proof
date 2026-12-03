import OpenSSL.Code.crypto.pkcs7.«pk7_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/pkcs7/pk7_lib.c`: bodies proved under an inferred footprint

`PKCS7_RECIP_INFO_get0_alg`, `PKCS7_SIGNER_INFO_get0_algs`,
`ossl_check_PKCS7_RECIP_INFO_sk_type`, `ossl_check_PKCS7_RECIP_INFO_type`,
`ossl_check_PKCS7_SIGNER_INFO_sk_type`, `ossl_check_PKCS7_SIGNER_INFO_type`,
`ossl_pkcs7_ctx_get0_libctx`, `ossl_pkcs7_ctx_get0_propq`, `ossl_pkcs7_get0_ctx`,
`ossl_pkcs7_set0_libctx`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoPkcs7Pk7Lib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_RECIP_INFO_get0_alg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PKCS7_RECIP_INFO_get0_alg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_PKCS7_RECIP_INFO_get0_alg.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_PKCS7_RECIP_INFO_get0_alg.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_PKCS7_RECIP_INFO_get0_alg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))

theorem PKCS7_RECIP_INFO_get0_alg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pkcs7_recip_info_st") "key_enc_algor" = some (16, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_RECIP_INFO_get0_alg" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_PKCS7_RECIP_INFO_get0_alg (PKCS7_RECIP_INFO_get0_alg_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `PKCS7_SIGNER_INFO_get0_algs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PKCS7_SIGNER_INFO_get0_algs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_PKCS7_SIGNER_INFO_get0_algs.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_PKCS7_SIGNER_INFO_get0_algs.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_PKCS7_SIGNER_INFO_get0_algs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) g.2.2.2.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))

theorem PKCS7_SIGNER_INFO_get0_algs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pkcs7_signer_info_st") "pkey" = some (56, (.ptr (.typedef "EVP_PKEY" (.structTy "evp_pkey_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "pkcs7_signer_info_st") "digest_alg" = some (16, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "pkcs7_signer_info_st") "digest_enc_alg" = some (32, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_SIGNER_INFO_get0_algs" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_PKCS7_SIGNER_INFO_get0_algs (PKCS7_SIGNER_INFO_get0_algs_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v2, v4, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_PKCS7_RECIP_INFO_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_PKCS7_RECIP_INFO_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_RECIP_INFO_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_RECIP_INFO_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_RECIP_INFO_sk_type.retTy rv⌝

theorem ossl_check_PKCS7_RECIP_INFO_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_PKCS7_RECIP_INFO_sk_type" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_RECIP_INFO_sk_type (ossl_check_PKCS7_RECIP_INFO_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_PKCS7_RECIP_INFO_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_PKCS7_RECIP_INFO_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_RECIP_INFO_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_RECIP_INFO_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_RECIP_INFO_type.retTy rv⌝

theorem ossl_check_PKCS7_RECIP_INFO_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_PKCS7_RECIP_INFO_type" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_RECIP_INFO_type (ossl_check_PKCS7_RECIP_INFO_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_PKCS7_SIGNER_INFO_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_PKCS7_SIGNER_INFO_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_SIGNER_INFO_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_SIGNER_INFO_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_SIGNER_INFO_sk_type.retTy rv⌝

theorem ossl_check_PKCS7_SIGNER_INFO_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_PKCS7_SIGNER_INFO_sk_type" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_SIGNER_INFO_sk_type (ossl_check_PKCS7_SIGNER_INFO_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_PKCS7_SIGNER_INFO_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_PKCS7_SIGNER_INFO_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_SIGNER_INFO_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_SIGNER_INFO_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_SIGNER_INFO_type.retTy rv⌝

theorem ossl_check_PKCS7_SIGNER_INFO_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_PKCS7_SIGNER_INFO_type" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_check_PKCS7_SIGNER_INFO_type (ossl_check_PKCS7_SIGNER_INFO_type_inferred_spec prog.tags) := by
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

/-- `ossl_pkcs7_ctx_get0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_pkcs7_ctx_get0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_ctx_get0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_ctx_get0_libctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_ctx_get0_libctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))) g.2.2.2

theorem ossl_pkcs7_ctx_get0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "PKCS7_CTX_st") "libctx" = some (0, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_pkcs7_ctx_get0_libctx" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_ctx_get0_libctx (ossl_pkcs7_ctx_get0_libctx_inferred_spec prog.tags) := by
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

/-- `ossl_pkcs7_ctx_get0_propq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_pkcs7_ctx_get0_propq_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_ctx_get0_propq.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_ctx_get0_propq.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_ctx_get0_propq.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem ossl_pkcs7_ctx_get0_propq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "PKCS7_CTX_st") "propq" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "ossl_pkcs7_ctx_get0_propq" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_ctx_get0_propq (ossl_pkcs7_ctx_get0_propq_inferred_spec prog.tags) := by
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

/-- `ossl_pkcs7_get0_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_pkcs7_get0_ctx_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_get0_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_get0_ctx.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_get0_ctx.retTy rv⌝

theorem ossl_pkcs7_get0_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pkcs7_st") "ctx" = some (40, (.typedef "PKCS7_CTX" (.structTy "PKCS7_CTX_st")))) :
    PCMBodyValid prog cfg ext n "ossl_pkcs7_get0_ctx" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_get0_ctx (ossl_pkcs7_get0_ctx_inferred_spec prog.tags) := by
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

/-- `ossl_pkcs7_set0_libctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_pkcs7_set0_libctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_set0_libctx.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_set0_libctx.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_set0_libctx.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st")))

theorem ossl_pkcs7_set0_libctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pkcs7_st") "ctx" = some (40, (.typedef "PKCS7_CTX" (.structTy "PKCS7_CTX_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "PKCS7_CTX_st") "libctx" = some (0, (.ptr (.typedef "OSSL_LIB_CTX" (.structTy "ossl_lib_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_pkcs7_set0_libctx" OpenSSL.CryptoPkcs7.Pk7Lib.sourceTU_fn_ossl_pkcs7_set0_libctx (ossl_pkcs7_set0_libctx_inferred_spec prog.tags) := by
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

end OpenSSL.Proof.Inferred.CryptoPkcs7Pk7Lib
