import OpenSSL.Code.crypto.asn1.«n_pkey.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/n_pkey.c`: bodies proved under an inferred footprint

`NETSCAPE_ENCRYPTED_PKEY_it`, `NETSCAPE_PKEY_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1NPkey

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `NETSCAPE_ENCRYPTED_PKEY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def NETSCAPE_ENCRYPTED_PKEY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.NPkey.sourceTU_fn_NETSCAPE_ENCRYPTED_PKEY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.NPkey.sourceTU_fn_NETSCAPE_ENCRYPTED_PKEY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.NPkey.sourceTU_fn_NETSCAPE_ENCRYPTED_PKEY_it.retTy rv⌝

theorem NETSCAPE_ENCRYPTED_PKEY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "NETSCAPE_ENCRYPTED_PKEY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "NETSCAPE_ENCRYPTED_PKEY_it" OpenSSL.CryptoAsn1.NPkey.sourceTU_fn_NETSCAPE_ENCRYPTED_PKEY_it (NETSCAPE_ENCRYPTED_PKEY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `NETSCAPE_PKEY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def NETSCAPE_PKEY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.NPkey.sourceTU_fn_NETSCAPE_PKEY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.NPkey.sourceTU_fn_NETSCAPE_PKEY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.NPkey.sourceTU_fn_NETSCAPE_PKEY_it.retTy rv⌝

theorem NETSCAPE_PKEY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "NETSCAPE_PKEY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "NETSCAPE_PKEY_it" OpenSSL.CryptoAsn1.NPkey.sourceTU_fn_NETSCAPE_PKEY_it (NETSCAPE_PKEY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1NPkey
