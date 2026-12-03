import OpenSSL.Code.crypto.asn1.«x_algor.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/x_algor.c`: bodies proved under an inferred footprint

`X509_ALGORS_it`, `X509_ALGOR_get0`, `X509_ALGOR_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1XAlgor

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ALGORS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_ALGORS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGORS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGORS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGORS_it.retTy rv⌝

theorem X509_ALGORS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_ALGORS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ALGORS_it" OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGORS_it (X509_ALGORS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_ALGOR_get0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_ALGOR_get0_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGOR_get0.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGOR_get0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ .void)) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGOR_get0.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ .void)) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem X509_ALGOR_get0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_algor_st") "algorithm" = some (0, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_algor_st") "parameter" = some (8, (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "asn1_type_st") "type" = some (0, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "asn1_type_st") "value" = some (8, (.anonUnion [("ptr", (.ptr (.int .i8))), ("boolean", (.typedef "ASN1_BOOLEAN" (.int .i32))), ("asn1_string", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("object", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("integer", (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), ("enumerated", (.ptr (.typedef "ASN1_ENUMERATED" (.structTy "asn1_string_st")))), ("bit_string", (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))), ("octet_string", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("printablestring", (.ptr (.typedef "ASN1_PRINTABLESTRING" (.structTy "asn1_string_st")))), ("t61string", (.ptr (.typedef "ASN1_T61STRING" (.structTy "asn1_string_st")))), ("ia5string", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("generalstring", (.ptr (.typedef "ASN1_GENERALSTRING" (.structTy "asn1_string_st")))), ("bmpstring", (.ptr (.typedef "ASN1_BMPSTRING" (.structTy "asn1_string_st")))), ("universalstring", (.ptr (.typedef "ASN1_UNIVERSALSTRING" (.structTy "asn1_string_st")))), ("utctime", (.ptr (.typedef "ASN1_UTCTIME" (.structTy "asn1_string_st")))), ("generalizedtime", (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st")))), ("visiblestring", (.ptr (.typedef "ASN1_VISIBLESTRING" (.structTy "asn1_string_st")))), ("utf8string", (.ptr (.typedef "ASN1_UTF8STRING" (.structTy "asn1_string_st")))), ("set", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("sequence", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("asn1_value", (.ptr (.typedef "ASN1_VALUE" (.structTy "ASN1_VALUE_st"))))])))
    (hfl4 : fieldLayout? prog.tags (.anonUnion [("ptr", (.ptr (.int .i8))), ("boolean", (.typedef "ASN1_BOOLEAN" (.int .i32))), ("asn1_string", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("object", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("integer", (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), ("enumerated", (.ptr (.typedef "ASN1_ENUMERATED" (.structTy "asn1_string_st")))), ("bit_string", (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))), ("octet_string", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("printablestring", (.ptr (.typedef "ASN1_PRINTABLESTRING" (.structTy "asn1_string_st")))), ("t61string", (.ptr (.typedef "ASN1_T61STRING" (.structTy "asn1_string_st")))), ("ia5string", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("generalstring", (.ptr (.typedef "ASN1_GENERALSTRING" (.structTy "asn1_string_st")))), ("bmpstring", (.ptr (.typedef "ASN1_BMPSTRING" (.structTy "asn1_string_st")))), ("universalstring", (.ptr (.typedef "ASN1_UNIVERSALSTRING" (.structTy "asn1_string_st")))), ("utctime", (.ptr (.typedef "ASN1_UTCTIME" (.structTy "asn1_string_st")))), ("generalizedtime", (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st")))), ("visiblestring", (.ptr (.typedef "ASN1_VISIBLESTRING" (.structTy "asn1_string_st")))), ("utf8string", (.ptr (.typedef "ASN1_UTF8STRING" (.structTy "asn1_string_st")))), ("set", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("sequence", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("asn1_value", (.ptr (.typedef "ASN1_VALUE" (.structTy "ASN1_VALUE_st"))))]) "ptr" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "X509_ALGOR_get0" OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGOR_get0 (X509_ALGOR_get0_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v0, v4, v5⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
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

/-- `X509_ALGOR_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_ALGOR_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGOR_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGOR_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGOR_it.retTy rv⌝

theorem X509_ALGOR_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_ALGOR_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_ALGOR_it" OpenSSL.CryptoAsn1.XAlgor.sourceTU_fn_X509_ALGOR_it (X509_ALGOR_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1XAlgor
