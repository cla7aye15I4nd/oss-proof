import OpenSSL.Code.crypto.x509.«v3_admis.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_admis.c`: bodies proved under an inferred footprint

`ADMISSIONS_get0_admissionAuthority`, `ADMISSIONS_get0_namingAuthority`,
`ADMISSIONS_get0_professionInfos`, `ADMISSIONS_it`, `ADMISSION_SYNTAX_get0_admissionAuthority`,
`ADMISSION_SYNTAX_get0_contentsOfAdmissions`, `ADMISSION_SYNTAX_it`,
`NAMING_AUTHORITY_get0_authorityId`, `NAMING_AUTHORITY_get0_authorityText`,
`NAMING_AUTHORITY_get0_authorityURL`, `NAMING_AUTHORITY_it`,
`PROFESSION_INFO_get0_addProfessionInfo`, `PROFESSION_INFO_get0_namingAuthority`,
`PROFESSION_INFO_get0_professionItems`, `PROFESSION_INFO_get0_professionOIDs`,
`PROFESSION_INFO_get0_registrationNumber`, `PROFESSION_INFO_it`,
`ossl_check_ADMISSIONS_freefunc_type`, `ossl_check_ADMISSIONS_sk_type`,
`ossl_check_ASN1_STRING_freefunc_type`, `ossl_check_ASN1_STRING_sk_type`,
`ossl_check_PROFESSION_INFO_freefunc_type`, `ossl_check_PROFESSION_INFO_sk_type`,
`ossl_check_const_ADMISSIONS_sk_type`, `ossl_check_const_ASN1_STRING_sk_type`,
`ossl_check_const_PROFESSION_INFO_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509V3Admis

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ADMISSIONS_get0_admissionAuthority`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ADMISSIONS_get0_admissionAuthority_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_admissionAuthority.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_admissionAuthority.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_admissionAuthority.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))) g.2.2.2

theorem ADMISSIONS_get0_admissionAuthority_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Admissions_st") "admissionAuthority" = some (0, (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))))) :
    PCMBodyValid prog cfg ext n "ADMISSIONS_get0_admissionAuthority" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_admissionAuthority (ADMISSIONS_get0_admissionAuthority_inferred_spec prog.tags) := by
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

/-- `ADMISSIONS_get0_namingAuthority`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ADMISSIONS_get0_namingAuthority_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_namingAuthority.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_namingAuthority.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "NAMING_AUTHORITY" (.structTy "NamingAuthority_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_namingAuthority.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "NAMING_AUTHORITY" (.structTy "NamingAuthority_st"))) g.2.2.2

theorem ADMISSIONS_get0_namingAuthority_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Admissions_st") "namingAuthority" = some (8, (.ptr (.typedef "NAMING_AUTHORITY" (.structTy "NamingAuthority_st"))))) :
    PCMBodyValid prog cfg ext n "ADMISSIONS_get0_namingAuthority" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_namingAuthority (ADMISSIONS_get0_namingAuthority_inferred_spec prog.tags) := by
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

/-- `ADMISSIONS_get0_professionInfos`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ADMISSIONS_get0_professionInfos_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_professionInfos.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_professionInfos.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_PROFESSION_INFO")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_professionInfos.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_PROFESSION_INFO")) g.2.2.2

theorem ADMISSIONS_get0_professionInfos_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "Admissions_st") "professionInfos" = some (16, (.ptr (.structTy "stack_st_PROFESSION_INFO")))) :
    PCMBodyValid prog cfg ext n "ADMISSIONS_get0_professionInfos" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_get0_professionInfos (ADMISSIONS_get0_professionInfos_inferred_spec prog.tags) := by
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

/-- `ADMISSIONS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ADMISSIONS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_it.retTy rv⌝

theorem ADMISSIONS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ADMISSIONS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ADMISSIONS_it" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSIONS_it (ADMISSIONS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ADMISSION_SYNTAX_get0_admissionAuthority`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ADMISSION_SYNTAX_get0_admissionAuthority_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_get0_admissionAuthority.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_get0_admissionAuthority.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_get0_admissionAuthority.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))) g.2.2.2

theorem ADMISSION_SYNTAX_get0_admissionAuthority_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "AdmissionSyntax_st") "admissionAuthority" = some (0, (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))))) :
    PCMBodyValid prog cfg ext n "ADMISSION_SYNTAX_get0_admissionAuthority" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_get0_admissionAuthority (ADMISSION_SYNTAX_get0_admissionAuthority_inferred_spec prog.tags) := by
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

/-- `ADMISSION_SYNTAX_get0_contentsOfAdmissions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ADMISSION_SYNTAX_get0_contentsOfAdmissions_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_get0_contentsOfAdmissions.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_get0_contentsOfAdmissions.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "stack_st_ADMISSIONS")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_get0_contentsOfAdmissions.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "stack_st_ADMISSIONS")) g.2.2.2

theorem ADMISSION_SYNTAX_get0_contentsOfAdmissions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "AdmissionSyntax_st") "contentsOfAdmissions" = some (8, (.ptr (.structTy "stack_st_ADMISSIONS")))) :
    PCMBodyValid prog cfg ext n "ADMISSION_SYNTAX_get0_contentsOfAdmissions" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_get0_contentsOfAdmissions (ADMISSION_SYNTAX_get0_contentsOfAdmissions_inferred_spec prog.tags) := by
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

/-- `ADMISSION_SYNTAX_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ADMISSION_SYNTAX_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_it.retTy rv⌝

theorem ADMISSION_SYNTAX_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ADMISSION_SYNTAX_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ADMISSION_SYNTAX_it" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ADMISSION_SYNTAX_it (ADMISSION_SYNTAX_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `NAMING_AUTHORITY_get0_authorityId`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def NAMING_AUTHORITY_get0_authorityId_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityId.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityId.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityId.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2

theorem NAMING_AUTHORITY_get0_authorityId_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "NamingAuthority_st") "namingAuthorityId" = some (0, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))))) :
    PCMBodyValid prog cfg ext n "NAMING_AUTHORITY_get0_authorityId" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityId (NAMING_AUTHORITY_get0_authorityId_inferred_spec prog.tags) := by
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

/-- `NAMING_AUTHORITY_get0_authorityText`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def NAMING_AUTHORITY_get0_authorityText_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityText.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityText.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityText.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem NAMING_AUTHORITY_get0_authorityText_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "NamingAuthority_st") "namingAuthorityText" = some (16, (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "NAMING_AUTHORITY_get0_authorityText" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityText (NAMING_AUTHORITY_get0_authorityText_inferred_spec prog.tags) := by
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

/-- `NAMING_AUTHORITY_get0_authorityURL`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def NAMING_AUTHORITY_get0_authorityURL_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityURL.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityURL.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityURL.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem NAMING_AUTHORITY_get0_authorityURL_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "NamingAuthority_st") "namingAuthorityUrl" = some (8, (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "NAMING_AUTHORITY_get0_authorityURL" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_get0_authorityURL (NAMING_AUTHORITY_get0_authorityURL_inferred_spec prog.tags) := by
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

/-- `NAMING_AUTHORITY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def NAMING_AUTHORITY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_it.retTy rv⌝

theorem NAMING_AUTHORITY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "NAMING_AUTHORITY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "NAMING_AUTHORITY_it" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_NAMING_AUTHORITY_it (NAMING_AUTHORITY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PROFESSION_INFO_get0_addProfessionInfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PROFESSION_INFO_get0_addProfessionInfo_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_addProfessionInfo.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_addProfessionInfo.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_addProfessionInfo.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem PROFESSION_INFO_get0_addProfessionInfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ProfessionInfo_st") "addProfessionInfo" = some (32, (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "PROFESSION_INFO_get0_addProfessionInfo" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_addProfessionInfo (PROFESSION_INFO_get0_addProfessionInfo_inferred_spec prog.tags) := by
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

/-- `PROFESSION_INFO_get0_namingAuthority`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PROFESSION_INFO_get0_namingAuthority_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_namingAuthority.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_namingAuthority.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "NAMING_AUTHORITY" (.structTy "NamingAuthority_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_namingAuthority.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "NAMING_AUTHORITY" (.structTy "NamingAuthority_st"))) g.2.2.2

theorem PROFESSION_INFO_get0_namingAuthority_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ProfessionInfo_st") "namingAuthority" = some (0, (.ptr (.typedef "NAMING_AUTHORITY" (.structTy "NamingAuthority_st"))))) :
    PCMBodyValid prog cfg ext n "PROFESSION_INFO_get0_namingAuthority" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_namingAuthority (PROFESSION_INFO_get0_namingAuthority_inferred_spec prog.tags) := by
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

/-- `PROFESSION_INFO_get0_professionItems`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PROFESSION_INFO_get0_professionItems_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_professionItems.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_professionItems.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "stack_st_ASN1_STRING")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_professionItems.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.structTy "stack_st_ASN1_STRING")) g.2.2.2

theorem PROFESSION_INFO_get0_professionItems_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ProfessionInfo_st") "professionItems" = some (8, (.ptr (.structTy "stack_st_ASN1_STRING")))) :
    PCMBodyValid prog cfg ext n "PROFESSION_INFO_get0_professionItems" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_professionItems (PROFESSION_INFO_get0_professionItems_inferred_spec prog.tags) := by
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

/-- `PROFESSION_INFO_get0_professionOIDs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PROFESSION_INFO_get0_professionOIDs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_professionOIDs.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_professionOIDs.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_ASN1_OBJECT")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_professionOIDs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.structTy "stack_st_ASN1_OBJECT")) g.2.2.2

theorem PROFESSION_INFO_get0_professionOIDs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ProfessionInfo_st") "professionOIDs" = some (16, (.ptr (.structTy "stack_st_ASN1_OBJECT")))) :
    PCMBodyValid prog cfg ext n "PROFESSION_INFO_get0_professionOIDs" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_professionOIDs (PROFESSION_INFO_get0_professionOIDs_inferred_spec prog.tags) := by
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

/-- `PROFESSION_INFO_get0_registrationNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PROFESSION_INFO_get0_registrationNumber_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_registrationNumber.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_registrationNumber.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_PRINTABLESTRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_registrationNumber.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_PRINTABLESTRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem PROFESSION_INFO_get0_registrationNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ProfessionInfo_st") "registrationNumber" = some (24, (.ptr (.typedef "ASN1_PRINTABLESTRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "PROFESSION_INFO_get0_registrationNumber" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_get0_registrationNumber (PROFESSION_INFO_get0_registrationNumber_inferred_spec prog.tags) := by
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

/-- `PROFESSION_INFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PROFESSION_INFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_it.retTy rv⌝

theorem PROFESSION_INFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PROFESSION_INFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PROFESSION_INFO_it" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_PROFESSION_INFO_it (PROFESSION_INFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ADMISSIONS_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ADMISSIONS_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ADMISSIONS_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ADMISSIONS_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ADMISSIONS_freefunc_type.retTy rv⌝

theorem ossl_check_ADMISSIONS_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ADMISSIONS_freefunc_type" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ADMISSIONS_freefunc_type (ossl_check_ADMISSIONS_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ADMISSIONS_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ADMISSIONS_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ADMISSIONS_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ADMISSIONS_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ADMISSIONS_sk_type.retTy rv⌝

theorem ossl_check_ADMISSIONS_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ADMISSIONS_sk_type" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ADMISSIONS_sk_type (ossl_check_ADMISSIONS_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_ASN1_STRING_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_STRING_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ASN1_STRING_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ASN1_STRING_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ASN1_STRING_freefunc_type.retTy rv⌝

theorem ossl_check_ASN1_STRING_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_STRING_freefunc_type" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ASN1_STRING_freefunc_type (ossl_check_ASN1_STRING_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ASN1_STRING_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_STRING_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ASN1_STRING_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ASN1_STRING_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ASN1_STRING_sk_type.retTy rv⌝

theorem ossl_check_ASN1_STRING_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_STRING_sk_type" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_ASN1_STRING_sk_type (ossl_check_ASN1_STRING_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_PROFESSION_INFO_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_PROFESSION_INFO_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_PROFESSION_INFO_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_PROFESSION_INFO_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_PROFESSION_INFO_freefunc_type.retTy rv⌝

theorem ossl_check_PROFESSION_INFO_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_PROFESSION_INFO_freefunc_type" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_PROFESSION_INFO_freefunc_type (ossl_check_PROFESSION_INFO_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_PROFESSION_INFO_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_PROFESSION_INFO_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_PROFESSION_INFO_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_PROFESSION_INFO_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_PROFESSION_INFO_sk_type.retTy rv⌝

theorem ossl_check_PROFESSION_INFO_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_PROFESSION_INFO_sk_type" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_PROFESSION_INFO_sk_type (ossl_check_PROFESSION_INFO_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_ADMISSIONS_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_ADMISSIONS_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_ADMISSIONS_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_ADMISSIONS_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_ADMISSIONS_sk_type.retTy rv⌝

theorem ossl_check_const_ADMISSIONS_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_ADMISSIONS_sk_type" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_ADMISSIONS_sk_type (ossl_check_const_ADMISSIONS_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_ASN1_STRING_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_ASN1_STRING_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_ASN1_STRING_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_ASN1_STRING_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_ASN1_STRING_sk_type.retTy rv⌝

theorem ossl_check_const_ASN1_STRING_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_ASN1_STRING_sk_type" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_ASN1_STRING_sk_type (ossl_check_const_ASN1_STRING_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_PROFESSION_INFO_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_PROFESSION_INFO_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_PROFESSION_INFO_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_PROFESSION_INFO_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_PROFESSION_INFO_sk_type.retTy rv⌝

theorem ossl_check_const_PROFESSION_INFO_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_PROFESSION_INFO_sk_type" OpenSSL.CryptoX509.V3Admis.sourceTU_fn_ossl_check_const_PROFESSION_INFO_sk_type (ossl_check_const_PROFESSION_INFO_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509V3Admis
