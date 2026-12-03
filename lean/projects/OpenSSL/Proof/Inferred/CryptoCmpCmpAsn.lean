import OpenSSL.Code.crypto.cmp.«cmp_asn.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/cmp/cmp_asn.c`: bodies proved under an inferred footprint

`OSSL_CMP_ATAVS_it`, `OSSL_CMP_ATAV_get0_type`, `OSSL_CMP_CAKEYUPDANNCONTENT_it`,
`OSSL_CMP_CERTCONFIRMCONTENT_it`, `OSSL_CMP_CERTIFIEDKEYPAIR_it`, `OSSL_CMP_CERTORENCCERT_it`,
`OSSL_CMP_CERTREPMESSAGE_it`, `OSSL_CMP_CERTREQTEMPLATE_it`, `OSSL_CMP_CERTRESPONSE_it`,
`OSSL_CMP_CERTSTATUS_it`, `OSSL_CMP_CHALLENGE_it`, `OSSL_CMP_CRLANNCONTENT_it`,
`OSSL_CMP_CRLSOURCE_it`, `OSSL_CMP_CRLSTATUS_it`, `OSSL_CMP_ERRORMSGCONTENT_it`,
`OSSL_CMP_GENMSGCONTENT_it`, `OSSL_CMP_GENREPCONTENT_it`, `OSSL_CMP_ITAV_adb`,
`OSSL_CMP_ITAV_get0_type`, `OSSL_CMP_ITAV_it`, `OSSL_CMP_KEYRECREPCONTENT_it`,
`OSSL_CMP_MSGS_it`, `OSSL_CMP_MSG_it`, `OSSL_CMP_PKIBODY_it`, `OSSL_CMP_PKIHEADER_it`,
`OSSL_CMP_PKISI_it`, `OSSL_CMP_PKISTATUS_it`, `OSSL_CMP_POLLREPCONTENT_it`,
`OSSL_CMP_POLLREP_it`, `OSSL_CMP_POLLREQCONTENT_it`, `OSSL_CMP_POLLREQ_it`,
`OSSL_CMP_POPODECKEYCHALLCONTENT_it`, `OSSL_CMP_POPODECKEYRESPCONTENT_it`,
`OSSL_CMP_PROTECTEDPART_it`, `OSSL_CMP_REVANNCONTENT_it`, `OSSL_CMP_REVDETAILS_it`,
`OSSL_CMP_REVREPCONTENT_it`, `OSSL_CMP_REVREQCONTENT_it`, `OSSL_CMP_ROOTCAKEYUPDATE_it`,
`ossl_check_ASN1_OBJECT_freefunc_type`, `ossl_check_ASN1_OBJECT_sk_type`,
`ossl_check_ASN1_UTF8STRING_freefunc_type`, `ossl_check_ASN1_UTF8STRING_sk_type`,
`ossl_check_DIST_POINT_freefunc_type`, `ossl_check_DIST_POINT_sk_type`,
`ossl_check_GENERAL_NAME_compfunc_type`, `ossl_check_GENERAL_NAME_copyfunc_type`,
`ossl_check_GENERAL_NAME_freefunc_type`, `ossl_check_GENERAL_NAME_sk_type`,
`ossl_check_GENERAL_NAME_type`, `ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type`,
`ossl_check_OSSL_CMP_CRLSTATUS_sk_type`, `ossl_check_OSSL_CMP_ITAV_sk_type`,
`ossl_check_OSSL_CMP_ITAV_type`, `ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type`,
`ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type`,
`ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type`,
`ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type`, `ossl_check_X509_ALGOR_freefunc_type`,
`ossl_check_X509_ALGOR_sk_type`, `ossl_check_X509_CRL_compfunc_type`,
`ossl_check_X509_CRL_freefunc_type`, `ossl_check_X509_CRL_sk_type`, `ossl_check_X509_CRL_type`,
`ossl_check_X509_copyfunc_type`, `ossl_check_X509_freefunc_type`, `ossl_check_X509_sk_type`,
`ossl_check_const_DIST_POINT_sk_type`, `ossl_check_const_GENERAL_NAME_sk_type`,
`ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type`, `ossl_check_const_X509_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCmpCmpAsn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_ATAVS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_ATAVS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ATAVS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ATAVS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ATAVS_it.retTy rv⌝

theorem OSSL_CMP_ATAVS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_ATAVS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_ATAVS_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ATAVS_it (OSSL_CMP_ATAVS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_ATAV_get0_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_CMP_ATAV_get0_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ATAV_get0_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ATAV_get0_type.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ATAV_get0_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2

theorem OSSL_CMP_ATAV_get0_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_crmf_attributetypeandvalue_st") "type" = some (0, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_ATAV_get0_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ATAV_get0_type (OSSL_CMP_ATAV_get0_type_inferred_spec prog.tags) := by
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

/-- `OSSL_CMP_CAKEYUPDANNCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CAKEYUPDANNCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CAKEYUPDANNCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CAKEYUPDANNCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CAKEYUPDANNCONTENT_it.retTy rv⌝

theorem OSSL_CMP_CAKEYUPDANNCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CAKEYUPDANNCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CAKEYUPDANNCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CAKEYUPDANNCONTENT_it (OSSL_CMP_CAKEYUPDANNCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CERTCONFIRMCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CERTCONFIRMCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTCONFIRMCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTCONFIRMCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTCONFIRMCONTENT_it.retTy rv⌝

theorem OSSL_CMP_CERTCONFIRMCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CERTCONFIRMCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CERTCONFIRMCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTCONFIRMCONTENT_it (OSSL_CMP_CERTCONFIRMCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CERTIFIEDKEYPAIR_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CERTIFIEDKEYPAIR_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTIFIEDKEYPAIR_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTIFIEDKEYPAIR_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTIFIEDKEYPAIR_it.retTy rv⌝

theorem OSSL_CMP_CERTIFIEDKEYPAIR_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CERTIFIEDKEYPAIR_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CERTIFIEDKEYPAIR_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTIFIEDKEYPAIR_it (OSSL_CMP_CERTIFIEDKEYPAIR_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CERTORENCCERT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CERTORENCCERT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTORENCCERT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTORENCCERT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTORENCCERT_it.retTy rv⌝

theorem OSSL_CMP_CERTORENCCERT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CERTORENCCERT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CERTORENCCERT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTORENCCERT_it (OSSL_CMP_CERTORENCCERT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CERTREPMESSAGE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CERTREPMESSAGE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTREPMESSAGE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTREPMESSAGE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTREPMESSAGE_it.retTy rv⌝

theorem OSSL_CMP_CERTREPMESSAGE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CERTREPMESSAGE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CERTREPMESSAGE_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTREPMESSAGE_it (OSSL_CMP_CERTREPMESSAGE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CERTREQTEMPLATE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CERTREQTEMPLATE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTREQTEMPLATE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTREQTEMPLATE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTREQTEMPLATE_it.retTy rv⌝

theorem OSSL_CMP_CERTREQTEMPLATE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CERTREQTEMPLATE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CERTREQTEMPLATE_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTREQTEMPLATE_it (OSSL_CMP_CERTREQTEMPLATE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CERTRESPONSE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CERTRESPONSE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTRESPONSE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTRESPONSE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTRESPONSE_it.retTy rv⌝

theorem OSSL_CMP_CERTRESPONSE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CERTRESPONSE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CERTRESPONSE_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTRESPONSE_it (OSSL_CMP_CERTRESPONSE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CERTSTATUS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CERTSTATUS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTSTATUS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTSTATUS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTSTATUS_it.retTy rv⌝

theorem OSSL_CMP_CERTSTATUS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CERTSTATUS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CERTSTATUS_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CERTSTATUS_it (OSSL_CMP_CERTSTATUS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CHALLENGE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CHALLENGE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CHALLENGE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CHALLENGE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CHALLENGE_it.retTy rv⌝

theorem OSSL_CMP_CHALLENGE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CHALLENGE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CHALLENGE_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CHALLENGE_it (OSSL_CMP_CHALLENGE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CRLANNCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CRLANNCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLANNCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLANNCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLANNCONTENT_it.retTy rv⌝

theorem OSSL_CMP_CRLANNCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CRLANNCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CRLANNCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLANNCONTENT_it (OSSL_CMP_CRLANNCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CRLSOURCE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CRLSOURCE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLSOURCE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLSOURCE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLSOURCE_it.retTy rv⌝

theorem OSSL_CMP_CRLSOURCE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CRLSOURCE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CRLSOURCE_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLSOURCE_it (OSSL_CMP_CRLSOURCE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_CRLSTATUS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_CRLSTATUS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLSTATUS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLSTATUS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLSTATUS_it.retTy rv⌝

theorem OSSL_CMP_CRLSTATUS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_CRLSTATUS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_CRLSTATUS_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_CRLSTATUS_it (OSSL_CMP_CRLSTATUS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_ERRORMSGCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_ERRORMSGCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ERRORMSGCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ERRORMSGCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ERRORMSGCONTENT_it.retTy rv⌝

theorem OSSL_CMP_ERRORMSGCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_ERRORMSGCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_ERRORMSGCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ERRORMSGCONTENT_it (OSSL_CMP_ERRORMSGCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_GENMSGCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_GENMSGCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_GENMSGCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_GENMSGCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_GENMSGCONTENT_it.retTy rv⌝

theorem OSSL_CMP_GENMSGCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_GENMSGCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_GENMSGCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_GENMSGCONTENT_it (OSSL_CMP_GENMSGCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_GENREPCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_GENREPCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_GENREPCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_GENREPCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_GENREPCONTENT_it.retTy rv⌝

theorem OSSL_CMP_GENREPCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_GENREPCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_GENREPCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_GENREPCONTENT_it (OSSL_CMP_GENREPCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_ITAV_adb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_ITAV_adb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_adb.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_adb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_adb.retTy rv⌝

theorem OSSL_CMP_ITAV_adb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_ITAV_adb" ++ prog.globalEnv).lookup "internal_adb" = some (b0, (.const_ (.typedef "ASN1_ADB" (.structTy "ASN1_ADB_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_ITAV_adb" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_adb (OSSL_CMP_ITAV_adb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_ITAV_get0_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_CMP_ITAV_get0_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_get0_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_get0_type.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_get0_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2

theorem OSSL_CMP_ITAV_get0_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_cmp_itav_st") "infoType" = some (0, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_ITAV_get0_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_get0_type (OSSL_CMP_ITAV_get0_type_inferred_spec prog.tags) := by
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

/-- `OSSL_CMP_ITAV_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_ITAV_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_it.retTy rv⌝

theorem OSSL_CMP_ITAV_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_ITAV_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_ITAV_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ITAV_it (OSSL_CMP_ITAV_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_KEYRECREPCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_KEYRECREPCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_KEYRECREPCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_KEYRECREPCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_KEYRECREPCONTENT_it.retTy rv⌝

theorem OSSL_CMP_KEYRECREPCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_KEYRECREPCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_KEYRECREPCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_KEYRECREPCONTENT_it (OSSL_CMP_KEYRECREPCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_MSGS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_MSGS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_MSGS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_MSGS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_MSGS_it.retTy rv⌝

theorem OSSL_CMP_MSGS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_MSGS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_MSGS_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_MSGS_it (OSSL_CMP_MSGS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_MSG_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_MSG_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_MSG_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_MSG_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_MSG_it.retTy rv⌝

theorem OSSL_CMP_MSG_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_MSG_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_MSG_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_MSG_it (OSSL_CMP_MSG_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_PKIBODY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_PKIBODY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKIBODY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKIBODY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKIBODY_it.retTy rv⌝

theorem OSSL_CMP_PKIBODY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_PKIBODY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_PKIBODY_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKIBODY_it (OSSL_CMP_PKIBODY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_PKIHEADER_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_PKIHEADER_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKIHEADER_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKIHEADER_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKIHEADER_it.retTy rv⌝

theorem OSSL_CMP_PKIHEADER_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_PKIHEADER_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_PKIHEADER_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKIHEADER_it (OSSL_CMP_PKIHEADER_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_PKISI_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_PKISI_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKISI_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKISI_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKISI_it.retTy rv⌝

theorem OSSL_CMP_PKISI_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_PKISI_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_PKISI_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKISI_it (OSSL_CMP_PKISI_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_PKISTATUS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_PKISTATUS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKISTATUS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKISTATUS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKISTATUS_it.retTy rv⌝

theorem OSSL_CMP_PKISTATUS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_PKISTATUS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_PKISTATUS_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PKISTATUS_it (OSSL_CMP_PKISTATUS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_POLLREPCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_POLLREPCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREPCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREPCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREPCONTENT_it.retTy rv⌝

theorem OSSL_CMP_POLLREPCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_POLLREPCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_POLLREPCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREPCONTENT_it (OSSL_CMP_POLLREPCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_POLLREP_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_POLLREP_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREP_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREP_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREP_it.retTy rv⌝

theorem OSSL_CMP_POLLREP_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_POLLREP_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_POLLREP_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREP_it (OSSL_CMP_POLLREP_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_POLLREQCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_POLLREQCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREQCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREQCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREQCONTENT_it.retTy rv⌝

theorem OSSL_CMP_POLLREQCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_POLLREQCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_POLLREQCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREQCONTENT_it (OSSL_CMP_POLLREQCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_POLLREQ_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_POLLREQ_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREQ_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREQ_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREQ_it.retTy rv⌝

theorem OSSL_CMP_POLLREQ_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_POLLREQ_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_POLLREQ_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POLLREQ_it (OSSL_CMP_POLLREQ_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_POPODECKEYCHALLCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_POPODECKEYCHALLCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POPODECKEYCHALLCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POPODECKEYCHALLCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POPODECKEYCHALLCONTENT_it.retTy rv⌝

theorem OSSL_CMP_POPODECKEYCHALLCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_POPODECKEYCHALLCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_POPODECKEYCHALLCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POPODECKEYCHALLCONTENT_it (OSSL_CMP_POPODECKEYCHALLCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_POPODECKEYRESPCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_POPODECKEYRESPCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POPODECKEYRESPCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POPODECKEYRESPCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POPODECKEYRESPCONTENT_it.retTy rv⌝

theorem OSSL_CMP_POPODECKEYRESPCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_POPODECKEYRESPCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_POPODECKEYRESPCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_POPODECKEYRESPCONTENT_it (OSSL_CMP_POPODECKEYRESPCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_PROTECTEDPART_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_PROTECTEDPART_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PROTECTEDPART_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PROTECTEDPART_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PROTECTEDPART_it.retTy rv⌝

theorem OSSL_CMP_PROTECTEDPART_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_PROTECTEDPART_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_PROTECTEDPART_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_PROTECTEDPART_it (OSSL_CMP_PROTECTEDPART_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_REVANNCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_REVANNCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVANNCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVANNCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVANNCONTENT_it.retTy rv⌝

theorem OSSL_CMP_REVANNCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_REVANNCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_REVANNCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVANNCONTENT_it (OSSL_CMP_REVANNCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_REVDETAILS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_REVDETAILS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVDETAILS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVDETAILS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVDETAILS_it.retTy rv⌝

theorem OSSL_CMP_REVDETAILS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_REVDETAILS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_REVDETAILS_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVDETAILS_it (OSSL_CMP_REVDETAILS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_REVREPCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_REVREPCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVREPCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVREPCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVREPCONTENT_it.retTy rv⌝

theorem OSSL_CMP_REVREPCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_REVREPCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_REVREPCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVREPCONTENT_it (OSSL_CMP_REVREPCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_REVREQCONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_REVREQCONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVREQCONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVREQCONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVREQCONTENT_it.retTy rv⌝

theorem OSSL_CMP_REVREQCONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_REVREQCONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_REVREQCONTENT_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_REVREQCONTENT_it (OSSL_CMP_REVREQCONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CMP_ROOTCAKEYUPDATE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CMP_ROOTCAKEYUPDATE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ROOTCAKEYUPDATE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ROOTCAKEYUPDATE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ROOTCAKEYUPDATE_it.retTy rv⌝

theorem OSSL_CMP_ROOTCAKEYUPDATE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CMP_ROOTCAKEYUPDATE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CMP_ROOTCAKEYUPDATE_it" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_OSSL_CMP_ROOTCAKEYUPDATE_it (OSSL_CMP_ROOTCAKEYUPDATE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ASN1_OBJECT_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_OBJECT_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_OBJECT_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_OBJECT_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_OBJECT_freefunc_type.retTy rv⌝

theorem ossl_check_ASN1_OBJECT_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_OBJECT_freefunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_OBJECT_freefunc_type (ossl_check_ASN1_OBJECT_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ASN1_OBJECT_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_OBJECT_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_OBJECT_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_OBJECT_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_OBJECT_sk_type.retTy rv⌝

theorem ossl_check_ASN1_OBJECT_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_OBJECT_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_OBJECT_sk_type (ossl_check_ASN1_OBJECT_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_ASN1_UTF8STRING_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_UTF8STRING_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_UTF8STRING_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_UTF8STRING_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_UTF8STRING_freefunc_type.retTy rv⌝

theorem ossl_check_ASN1_UTF8STRING_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_UTF8STRING_freefunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_UTF8STRING_freefunc_type (ossl_check_ASN1_UTF8STRING_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ASN1_UTF8STRING_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ASN1_UTF8STRING_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_UTF8STRING_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_UTF8STRING_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_UTF8STRING_sk_type.retTy rv⌝

theorem ossl_check_ASN1_UTF8STRING_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ASN1_UTF8STRING_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_ASN1_UTF8STRING_sk_type (ossl_check_ASN1_UTF8STRING_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_DIST_POINT_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_DIST_POINT_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_DIST_POINT_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_DIST_POINT_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_DIST_POINT_freefunc_type.retTy rv⌝

theorem ossl_check_DIST_POINT_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_DIST_POINT_freefunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_DIST_POINT_freefunc_type (ossl_check_DIST_POINT_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_DIST_POINT_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_DIST_POINT_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_DIST_POINT_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_DIST_POINT_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_DIST_POINT_sk_type.retTy rv⌝

theorem ossl_check_DIST_POINT_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_DIST_POINT_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_DIST_POINT_sk_type (ossl_check_DIST_POINT_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_GENERAL_NAME_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_GENERAL_NAME_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_compfunc_type.retTy rv⌝

theorem ossl_check_GENERAL_NAME_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_GENERAL_NAME_compfunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_compfunc_type (ossl_check_GENERAL_NAME_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_GENERAL_NAME_copyfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_GENERAL_NAME_copyfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_copyfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_copyfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_copyfunc_type.retTy rv⌝

theorem ossl_check_GENERAL_NAME_copyfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_GENERAL_NAME_copyfunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_copyfunc_type (ossl_check_GENERAL_NAME_copyfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_GENERAL_NAME_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_GENERAL_NAME_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_freefunc_type.retTy rv⌝

theorem ossl_check_GENERAL_NAME_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_GENERAL_NAME_freefunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_freefunc_type (ossl_check_GENERAL_NAME_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_GENERAL_NAME_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_GENERAL_NAME_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_sk_type.retTy rv⌝

theorem ossl_check_GENERAL_NAME_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_GENERAL_NAME_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_sk_type (ossl_check_GENERAL_NAME_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_GENERAL_NAME_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_GENERAL_NAME_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_type.retTy rv⌝

theorem ossl_check_GENERAL_NAME_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_GENERAL_NAME_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_GENERAL_NAME_type (ossl_check_GENERAL_NAME_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type (ossl_check_OSSL_CMP_CRLSTATUS_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OSSL_CMP_CRLSTATUS_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_CRLSTATUS_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_CRLSTATUS_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_CRLSTATUS_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_CRLSTATUS_sk_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_CRLSTATUS_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_CRLSTATUS_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_CRLSTATUS_sk_type (ossl_check_OSSL_CMP_CRLSTATUS_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CMP_ITAV_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_ITAV_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_ITAV_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_ITAV_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_ITAV_sk_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_ITAV_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_ITAV_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_ITAV_sk_type (ossl_check_OSSL_CMP_ITAV_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CMP_ITAV_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CMP_ITAV_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_ITAV_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_ITAV_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_ITAV_type.retTy rv⌝

theorem ossl_check_OSSL_CMP_ITAV_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CMP_ITAV_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CMP_ITAV_type (ossl_check_OSSL_CMP_ITAV_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type.retTy rv⌝

theorem ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type (ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type.retTy rv⌝

theorem ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type (ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type.retTy rv⌝

theorem ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type (ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type.retTy rv⌝

theorem ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type (ossl_check_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_ALGOR_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_ALGOR_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_ALGOR_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_ALGOR_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_ALGOR_freefunc_type.retTy rv⌝

theorem ossl_check_X509_ALGOR_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_ALGOR_freefunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_ALGOR_freefunc_type (ossl_check_X509_ALGOR_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_ALGOR_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_ALGOR_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_ALGOR_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_ALGOR_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_ALGOR_sk_type.retTy rv⌝

theorem ossl_check_X509_ALGOR_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_ALGOR_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_ALGOR_sk_type (ossl_check_X509_ALGOR_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_CRL_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_CRL_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_compfunc_type.retTy rv⌝

theorem ossl_check_X509_CRL_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_CRL_compfunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_compfunc_type (ossl_check_X509_CRL_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_CRL_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_CRL_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_freefunc_type.retTy rv⌝

theorem ossl_check_X509_CRL_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_CRL_freefunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_freefunc_type (ossl_check_X509_CRL_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_CRL_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_CRL_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_sk_type.retTy rv⌝

theorem ossl_check_X509_CRL_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_CRL_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_sk_type (ossl_check_X509_CRL_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_CRL_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_CRL_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_type.retTy rv⌝

theorem ossl_check_X509_CRL_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_CRL_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_CRL_type (ossl_check_X509_CRL_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_X509_copyfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_copyfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_copyfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_copyfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_copyfunc_type.retTy rv⌝

theorem ossl_check_X509_copyfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_copyfunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_copyfunc_type (ossl_check_X509_copyfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_freefunc_type.retTy rv⌝

theorem ossl_check_X509_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_freefunc_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_freefunc_type (ossl_check_X509_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_sk_type.retTy rv⌝

theorem ossl_check_X509_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_X509_sk_type (ossl_check_X509_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_DIST_POINT_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_DIST_POINT_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_DIST_POINT_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_DIST_POINT_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_DIST_POINT_sk_type.retTy rv⌝

theorem ossl_check_const_DIST_POINT_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_DIST_POINT_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_DIST_POINT_sk_type (ossl_check_const_DIST_POINT_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_GENERAL_NAME_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_GENERAL_NAME_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type.retTy rv⌝

theorem ossl_check_const_GENERAL_NAME_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_GENERAL_NAME_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_GENERAL_NAME_sk_type (ossl_check_const_GENERAL_NAME_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type.retTy rv⌝

theorem ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type (ossl_check_const_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_X509_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_X509_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_X509_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_X509_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_X509_sk_type.retTy rv⌝

theorem ossl_check_const_X509_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_X509_sk_type" OpenSSL.CryptoCmp.CmpAsn.sourceTU_fn_ossl_check_const_X509_sk_type (ossl_check_const_X509_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCmpCmpAsn
