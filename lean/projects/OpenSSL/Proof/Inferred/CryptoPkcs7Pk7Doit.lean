import OpenSSL.Code.crypto.pkcs7.«pk7_doit.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/pkcs7/pk7_doit.c`: bodies proved under an inferred footprint

`ossl_check_X509_ATTRIBUTE_copyfunc_type`, `ossl_check_X509_ATTRIBUTE_type`,
`ossl_check_const_PKCS7_RECIP_INFO_sk_type`, `ossl_check_const_PKCS7_SIGNER_INFO_sk_type`,
`ossl_check_const_X509_ATTRIBUTE_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoPkcs7Pk7Doit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_ATTRIBUTE_copyfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_ATTRIBUTE_copyfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_X509_ATTRIBUTE_copyfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_X509_ATTRIBUTE_copyfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_X509_ATTRIBUTE_copyfunc_type.retTy rv⌝

theorem ossl_check_X509_ATTRIBUTE_copyfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_ATTRIBUTE_copyfunc_type" OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_X509_ATTRIBUTE_copyfunc_type (ossl_check_X509_ATTRIBUTE_copyfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_ATTRIBUTE_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_ATTRIBUTE_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_X509_ATTRIBUTE_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_X509_ATTRIBUTE_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_X509_ATTRIBUTE_type.retTy rv⌝

theorem ossl_check_X509_ATTRIBUTE_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_ATTRIBUTE_type" OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_X509_ATTRIBUTE_type (ossl_check_X509_ATTRIBUTE_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_PKCS7_RECIP_INFO_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_PKCS7_RECIP_INFO_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_PKCS7_RECIP_INFO_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_PKCS7_RECIP_INFO_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_PKCS7_RECIP_INFO_sk_type.retTy rv⌝

theorem ossl_check_const_PKCS7_RECIP_INFO_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_PKCS7_RECIP_INFO_sk_type" OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_PKCS7_RECIP_INFO_sk_type (ossl_check_const_PKCS7_RECIP_INFO_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_PKCS7_SIGNER_INFO_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_PKCS7_SIGNER_INFO_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_PKCS7_SIGNER_INFO_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_PKCS7_SIGNER_INFO_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_PKCS7_SIGNER_INFO_sk_type.retTy rv⌝

theorem ossl_check_const_PKCS7_SIGNER_INFO_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_PKCS7_SIGNER_INFO_sk_type" OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_PKCS7_SIGNER_INFO_sk_type (ossl_check_const_PKCS7_SIGNER_INFO_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_X509_ATTRIBUTE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_X509_ATTRIBUTE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_X509_ATTRIBUTE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_X509_ATTRIBUTE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_X509_ATTRIBUTE_sk_type.retTy rv⌝

theorem ossl_check_const_X509_ATTRIBUTE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_ATTRIBUTE_sk_type" OpenSSL.CryptoPkcs7.Pk7Doit.sourceTU_fn_ossl_check_const_X509_ATTRIBUTE_sk_type (ossl_check_const_X509_ATTRIBUTE_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoPkcs7Pk7Doit
