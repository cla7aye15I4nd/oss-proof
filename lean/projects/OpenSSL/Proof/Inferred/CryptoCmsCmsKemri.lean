import OpenSSL.Code.crypto.cms.«cms_kemri.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/cms/cms_kemri.c`: bodies proved under an inferred footprint

`CMS_RecipientInfo_kemri_get0_ctx`, `CMS_RecipientInfo_kemri_get0_kdf_alg`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCmsCmsKemri

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_RecipientInfo_kemri_get0_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CMS_RecipientInfo_kemri_get0_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsKemri.sourceTU_fn_CMS_RecipientInfo_kemri_get0_ctx.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsKemri.sourceTU_fn_CMS_RecipientInfo_kemri_get0_ctx.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "CMS_OtherRecipientInfo" (.structTy "CMS_OtherRecipientInfo_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))) g.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCms.CmsKemri.sourceTU_fn_CMS_RecipientInfo_kemri_get0_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "CMS_OtherRecipientInfo" (.structTy "CMS_OtherRecipientInfo_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 80) g.2.2.2.2.2.2.1 (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))) g.2.2.2.2.2.2.2.2

theorem CMS_RecipientInfo_kemri_get0_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "CMS_RecipientInfo_st") "type" = some (16, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "CMS_RecipientInfo_st") "d" = some (8, (.anonUnion [("ktri", (.ptr (.typedef "CMS_KeyTransRecipientInfo" (.structTy "CMS_KeyTransRecipientInfo_st")))), ("kari", (.ptr (.typedef "CMS_KeyAgreeRecipientInfo" (.structTy "CMS_KeyAgreeRecipientInfo_st")))), ("kekri", (.ptr (.typedef "CMS_KEKRecipientInfo" (.structTy "CMS_KEKRecipientInfo_st")))), ("pwri", (.ptr (.typedef "CMS_PasswordRecipientInfo" (.structTy "CMS_PasswordRecipientInfo_st")))), ("ori", (.ptr (.typedef "CMS_OtherRecipientInfo" (.structTy "CMS_OtherRecipientInfo_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.structTy "CMS_OtherRecipientInfo_st") "d" = some (8, (.anonUnion [("kemri", (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st")))), ("other", (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))))])))
    (hfl3 : fieldLayout? prog.tags (.anonUnion [("kemri", (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st")))), ("other", (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))))]) "kemri" = some (0, (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "CMS_KEMRecipientInfo_st") "ctx" = some (80, (.ptr (.typedef "EVP_CIPHER_CTX" (.structTy "evp_cipher_ctx_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_RecipientInfo_kemri_get0_ctx" OpenSSL.CryptoCms.CmsKemri.sourceTU_fn_CMS_RecipientInfo_kemri_get0_ctx (CMS_RecipientInfo_kemri_get0_ctx_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_RecipientInfo_kemri_get0_kdf_alg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CMS_RecipientInfo_kemri_get0_kdf_alg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsKemri.sourceTU_fn_CMS_RecipientInfo_kemri_get0_kdf_alg.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsKemri.sourceTU_fn_CMS_RecipientInfo_kemri_get0_kdf_alg.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "CMS_OtherRecipientInfo" (.structTy "CMS_OtherRecipientInfo_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCms.CmsKemri.sourceTU_fn_CMS_RecipientInfo_kemri_get0_kdf_alg.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "CMS_OtherRecipientInfo" (.structTy "CMS_OtherRecipientInfo_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.2

theorem CMS_RecipientInfo_kemri_get0_kdf_alg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "CMS_RecipientInfo_st") "type" = some (16, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "CMS_RecipientInfo_st") "d" = some (8, (.anonUnion [("ktri", (.ptr (.typedef "CMS_KeyTransRecipientInfo" (.structTy "CMS_KeyTransRecipientInfo_st")))), ("kari", (.ptr (.typedef "CMS_KeyAgreeRecipientInfo" (.structTy "CMS_KeyAgreeRecipientInfo_st")))), ("kekri", (.ptr (.typedef "CMS_KEKRecipientInfo" (.structTy "CMS_KEKRecipientInfo_st")))), ("pwri", (.ptr (.typedef "CMS_PasswordRecipientInfo" (.structTy "CMS_PasswordRecipientInfo_st")))), ("ori", (.ptr (.typedef "CMS_OtherRecipientInfo" (.structTy "CMS_OtherRecipientInfo_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.structTy "CMS_OtherRecipientInfo_st") "d" = some (8, (.anonUnion [("kemri", (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st")))), ("other", (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))))])))
    (hfl3 : fieldLayout? prog.tags (.anonUnion [("kemri", (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st")))), ("other", (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))))]) "kemri" = some (0, (.ptr (.typedef "CMS_KEMRecipientInfo" (.structTy "CMS_KEMRecipientInfo_st")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "CMS_KEMRecipientInfo_st") "kdf" = some (32, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_RecipientInfo_kemri_get0_kdf_alg" OpenSSL.CryptoCms.CmsKemri.sourceTU_fn_CMS_RecipientInfo_kemri_get0_kdf_alg (CMS_RecipientInfo_kemri_get0_kdf_alg_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCmsCmsKemri
