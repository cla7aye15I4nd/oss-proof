import OpenSSL.Code.crypto.asn1.«p8_pkey.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/p8_pkey.c`: bodies proved under an inferred footprint

`PKCS8_PRIV_KEY_INFO_it`, `PKCS8_pkey_get0_attrs`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1P8Pkey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS8_PRIV_KEY_INFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS8_PRIV_KEY_INFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.P8Pkey.sourceTU_fn_PKCS8_PRIV_KEY_INFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.P8Pkey.sourceTU_fn_PKCS8_PRIV_KEY_INFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.P8Pkey.sourceTU_fn_PKCS8_PRIV_KEY_INFO_it.retTy rv⌝

theorem PKCS8_PRIV_KEY_INFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS8_PRIV_KEY_INFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS8_PRIV_KEY_INFO_it" OpenSSL.CryptoAsn1.P8Pkey.sourceTU_fn_PKCS8_PRIV_KEY_INFO_it (PKCS8_PRIV_KEY_INFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS8_pkey_get0_attrs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def PKCS8_pkey_get0_attrs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.P8Pkey.sourceTU_fn_PKCS8_pkey_get0_attrs.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.P8Pkey.sourceTU_fn_PKCS8_pkey_get0_attrs.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "stack_st_X509_ATTRIBUTE")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.P8Pkey.sourceTU_fn_PKCS8_pkey_get0_attrs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.structTy "stack_st_X509_ATTRIBUTE")) g.2.2.2

theorem PKCS8_pkey_get0_attrs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pkcs8_priv_key_info_st") "attributes" = some (24, (.ptr (.structTy "stack_st_X509_ATTRIBUTE")))) :
    PCMBodyValid prog cfg ext n "PKCS8_pkey_get0_attrs" OpenSSL.CryptoAsn1.P8Pkey.sourceTU_fn_PKCS8_pkey_get0_attrs (PKCS8_pkey_get0_attrs_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1P8Pkey
