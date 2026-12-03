import OpenSSL.Code.crypto.x509.«v3_genn.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_genn.c`: bodies proved under an inferred footprint

`EDIPARTYNAME_it`, `GENERAL_NAMES_it`, `GENERAL_NAME_get0_otherName`, `GENERAL_NAME_it`,
`OTHERNAME_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509V3Genn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `EDIPARTYNAME_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def EDIPARTYNAME_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_EDIPARTYNAME_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_EDIPARTYNAME_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Genn.sourceTU_fn_EDIPARTYNAME_it.retTy rv⌝

theorem EDIPARTYNAME_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "EDIPARTYNAME_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "EDIPARTYNAME_it" OpenSSL.CryptoX509.V3Genn.sourceTU_fn_EDIPARTYNAME_it (EDIPARTYNAME_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `GENERAL_NAMES_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def GENERAL_NAMES_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAMES_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAMES_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAMES_it.retTy rv⌝

theorem GENERAL_NAMES_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "GENERAL_NAMES_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "GENERAL_NAMES_it" OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAMES_it (GENERAL_NAMES_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `GENERAL_NAME_get0_otherName`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def GENERAL_NAME_get0_otherName_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAME_get0_otherName.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAME_get0_otherName.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "OTHERNAME" (.structTy "otherName_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))) g.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAME_get0_otherName.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "OTHERNAME" (.structTy "otherName_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))) g.2.2.2.2.2.2.2.2.2.2.2

theorem GENERAL_NAME_get0_otherName_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "GENERAL_NAME_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "GENERAL_NAME_st") "d" = some (8, (.anonUnion [("ptr", (.ptr (.int .i8))), ("otherName", (.ptr (.typedef "OTHERNAME" (.structTy "otherName_st")))), ("rfc822Name", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("dNSName", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("x400Address", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("directoryName", (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st")))), ("ediPartyName", (.ptr (.typedef "EDIPARTYNAME" (.structTy "EDIPartyName_st")))), ("uniformResourceIdentifier", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("iPAddress", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("registeredID", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("ip", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("dirn", (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st")))), ("ia5", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("rid", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("other", (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("ptr", (.ptr (.int .i8))), ("otherName", (.ptr (.typedef "OTHERNAME" (.structTy "otherName_st")))), ("rfc822Name", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("dNSName", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("x400Address", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("directoryName", (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st")))), ("ediPartyName", (.ptr (.typedef "EDIPARTYNAME" (.structTy "EDIPartyName_st")))), ("uniformResourceIdentifier", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("iPAddress", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("registeredID", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("ip", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("dirn", (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st")))), ("ia5", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("rid", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("other", (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))))]) "otherName" = some (0, (.ptr (.typedef "OTHERNAME" (.structTy "otherName_st")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "otherName_st") "type_id" = some (0, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "otherName_st") "value" = some (8, (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))))) :
    PCMBodyValid prog cfg ext n "GENERAL_NAME_get0_otherName" OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAME_get0_otherName (GENERAL_NAME_get0_otherName_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, v2, v4⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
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

/-- `GENERAL_NAME_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def GENERAL_NAME_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAME_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAME_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAME_it.retTy rv⌝

theorem GENERAL_NAME_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "GENERAL_NAME_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "GENERAL_NAME_it" OpenSSL.CryptoX509.V3Genn.sourceTU_fn_GENERAL_NAME_it (GENERAL_NAME_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OTHERNAME_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OTHERNAME_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_OTHERNAME_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Genn.sourceTU_fn_OTHERNAME_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Genn.sourceTU_fn_OTHERNAME_it.retTy rv⌝

theorem OTHERNAME_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OTHERNAME_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OTHERNAME_it" OpenSSL.CryptoX509.V3Genn.sourceTU_fn_OTHERNAME_it (OTHERNAME_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509V3Genn
