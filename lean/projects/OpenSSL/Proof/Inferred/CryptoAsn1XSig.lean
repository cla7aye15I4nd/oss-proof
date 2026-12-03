import OpenSSL.Code.crypto.asn1.«x_sig.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/x_sig.c`: bodies proved under an inferred footprint

`X509_SIG_get0`, `X509_SIG_getm`, `X509_SIG_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1XSig

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `X509_SIG_get0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_SIG_get0_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_get0.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_get0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_get0.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.const_ (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.const_ (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))))

theorem X509_SIG_get0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_sig_st") "algor" = some (0, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_sig_st") "digest" = some (8, (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_SIG_get0" OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_get0 (X509_SIG_get0_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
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

/-- `X509_SIG_getm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def X509_SIG_getm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_getm.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_getm.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_getm.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))

theorem X509_SIG_getm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "X509_sig_st") "algor" = some (0, (.ptr (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_sig_st") "digest" = some (8, (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "X509_SIG_getm" OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_getm (X509_SIG_getm_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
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

/-- `X509_SIG_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def X509_SIG_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_it.retTy rv⌝

theorem X509_SIG_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "X509_SIG_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "X509_SIG_it" OpenSSL.CryptoAsn1.XSig.sourceTU_fn_X509_SIG_it (X509_SIG_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1XSig
