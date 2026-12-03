import OpenSSL.Code.crypto.asn1.«a_type.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/a_type.c`: bodies proved under an inferred footprint

`ASN1_TYPE_get`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1AType

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_TYPE_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_TYPE_get_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.AType.sourceTU_fn_ASN1_TYPE_get.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.AType.sourceTU_fn_ASN1_TYPE_get.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.AType.sourceTU_fn_ASN1_TYPE_get.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2

theorem ASN1_TYPE_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_type_st") "type" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "asn1_type_st") "value" = some (8, (.anonUnion [("ptr", (.ptr (.int .i8))), ("boolean", (.typedef "ASN1_BOOLEAN" (.int .i32))), ("asn1_string", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("object", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("integer", (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), ("enumerated", (.ptr (.typedef "ASN1_ENUMERATED" (.structTy "asn1_string_st")))), ("bit_string", (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))), ("octet_string", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("printablestring", (.ptr (.typedef "ASN1_PRINTABLESTRING" (.structTy "asn1_string_st")))), ("t61string", (.ptr (.typedef "ASN1_T61STRING" (.structTy "asn1_string_st")))), ("ia5string", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("generalstring", (.ptr (.typedef "ASN1_GENERALSTRING" (.structTy "asn1_string_st")))), ("bmpstring", (.ptr (.typedef "ASN1_BMPSTRING" (.structTy "asn1_string_st")))), ("universalstring", (.ptr (.typedef "ASN1_UNIVERSALSTRING" (.structTy "asn1_string_st")))), ("utctime", (.ptr (.typedef "ASN1_UTCTIME" (.structTy "asn1_string_st")))), ("generalizedtime", (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st")))), ("visiblestring", (.ptr (.typedef "ASN1_VISIBLESTRING" (.structTy "asn1_string_st")))), ("utf8string", (.ptr (.typedef "ASN1_UTF8STRING" (.structTy "asn1_string_st")))), ("set", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("sequence", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("asn1_value", (.ptr (.typedef "ASN1_VALUE" (.structTy "ASN1_VALUE_st"))))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("ptr", (.ptr (.int .i8))), ("boolean", (.typedef "ASN1_BOOLEAN" (.int .i32))), ("asn1_string", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("object", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("integer", (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))), ("enumerated", (.ptr (.typedef "ASN1_ENUMERATED" (.structTy "asn1_string_st")))), ("bit_string", (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st")))), ("octet_string", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("printablestring", (.ptr (.typedef "ASN1_PRINTABLESTRING" (.structTy "asn1_string_st")))), ("t61string", (.ptr (.typedef "ASN1_T61STRING" (.structTy "asn1_string_st")))), ("ia5string", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("generalstring", (.ptr (.typedef "ASN1_GENERALSTRING" (.structTy "asn1_string_st")))), ("bmpstring", (.ptr (.typedef "ASN1_BMPSTRING" (.structTy "asn1_string_st")))), ("universalstring", (.ptr (.typedef "ASN1_UNIVERSALSTRING" (.structTy "asn1_string_st")))), ("utctime", (.ptr (.typedef "ASN1_UTCTIME" (.structTy "asn1_string_st")))), ("generalizedtime", (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st")))), ("visiblestring", (.ptr (.typedef "ASN1_VISIBLESTRING" (.structTy "asn1_string_st")))), ("utf8string", (.ptr (.typedef "ASN1_UTF8STRING" (.structTy "asn1_string_st")))), ("set", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("sequence", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("asn1_value", (.ptr (.typedef "ASN1_VALUE" (.structTy "ASN1_VALUE_st"))))]) "ptr" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "ASN1_TYPE_get" OpenSSL.CryptoAsn1.AType.sourceTU_fn_ASN1_TYPE_get (ASN1_TYPE_get_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1AType
