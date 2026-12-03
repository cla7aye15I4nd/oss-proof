import OpenSSL.Code.crypto.cms.«cms_kari.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/cms/cms_kari.c`: bodies proved under an inferred footprint

`CMS_RecipientInfo_kari_get0_ctx`, `ossl_check_CMS_RecipientEncryptedKey_sk_type`,
`ossl_check_CMS_RecipientEncryptedKey_type`, `ossl_check_const_CMS_RecipientEncryptedKey_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCmsCmsKari

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_RecipientInfo_kari_get0_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CMS_RecipientInfo_kari_get0_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsKari.sourceTU_fn_CMS_RecipientInfo_kari_get0_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsKari.sourceTU_fn_CMS_RecipientInfo_kari_get0_ctx.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "CMS_KeyAgreeRecipientInfo" (.structTy "CMS_KeyAgreeRecipientInfo_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCms.CmsKari.sourceTU_fn_CMS_RecipientInfo_kari_get0_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "CMS_KeyAgreeRecipientInfo" (.structTy "CMS_KeyAgreeRecipientInfo_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))) g.2.2.2.2.2.2

theorem CMS_RecipientInfo_kari_get0_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "CMS_RecipientInfo_st") "type" = some (16, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "CMS_RecipientInfo_st") "d" = some (8, (.anonUnion [("ktri", (.ptr (.typedef "CMS_KeyTransRecipientInfo" (.structTy "CMS_KeyTransRecipientInfo_st")))), ("kari", (.ptr (.typedef "CMS_KeyAgreeRecipientInfo" (.structTy "CMS_KeyAgreeRecipientInfo_st")))), ("kekri", (.ptr (.typedef "CMS_KEKRecipientInfo" (.structTy "CMS_KEKRecipientInfo_st")))), ("pwri", (.ptr (.typedef "CMS_PasswordRecipientInfo" (.structTy "CMS_PasswordRecipientInfo_st")))), ("ori", (.ptr (.typedef "CMS_OtherRecipientInfo" (.structTy "CMS_OtherRecipientInfo_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.structTy "CMS_KeyAgreeRecipientInfo_st") "ctx" = some (48, (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_RecipientInfo_kari_get0_ctx" OpenSSL.CryptoCms.CmsKari.sourceTU_fn_CMS_RecipientInfo_kari_get0_ctx (CMS_RecipientInfo_kari_get0_ctx_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_CMS_RecipientEncryptedKey_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CMS_RecipientEncryptedKey_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_CMS_RecipientEncryptedKey_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_CMS_RecipientEncryptedKey_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_CMS_RecipientEncryptedKey_sk_type.retTy rv⌝

theorem ossl_check_CMS_RecipientEncryptedKey_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CMS_RecipientEncryptedKey_sk_type" OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_CMS_RecipientEncryptedKey_sk_type (ossl_check_CMS_RecipientEncryptedKey_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_CMS_RecipientEncryptedKey_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_CMS_RecipientEncryptedKey_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_CMS_RecipientEncryptedKey_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_CMS_RecipientEncryptedKey_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_CMS_RecipientEncryptedKey_type.retTy rv⌝

theorem ossl_check_CMS_RecipientEncryptedKey_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_CMS_RecipientEncryptedKey_type" OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_CMS_RecipientEncryptedKey_type (ossl_check_CMS_RecipientEncryptedKey_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_CMS_RecipientEncryptedKey_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_CMS_RecipientEncryptedKey_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_const_CMS_RecipientEncryptedKey_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_const_CMS_RecipientEncryptedKey_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_const_CMS_RecipientEncryptedKey_sk_type.retTy rv⌝

theorem ossl_check_const_CMS_RecipientEncryptedKey_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_CMS_RecipientEncryptedKey_sk_type" OpenSSL.CryptoCms.CmsKari.sourceTU_fn_ossl_check_const_CMS_RecipientEncryptedKey_sk_type (ossl_check_const_CMS_RecipientEncryptedKey_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCmsCmsKari
