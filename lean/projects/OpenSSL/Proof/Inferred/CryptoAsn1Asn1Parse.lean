import OpenSSL.Code.crypto.asn1.«asn1_parse.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/asn1_parse.c`: bodies proved under an inferred footprint

`ASN1_tag2str`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1Asn1Parse

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_tag2str`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ASN1_tag2str_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.Asn1Parse.sourceTU_fn_ASN1_tag2str.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.Asn1Parse.sourceTU_fn_ASN1_tag2str.retTy
  ghost := BitVec 32 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .i32 g.1] ∧ g.2.2.length = 31⌝ ∗
    ArrayAt tags b1 0 g.2.1 (.ptr (.const_ (.int .i8))) g.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoAsn1.Asn1Parse.sourceTU_fn_ASN1_tag2str.retTy rv⌝

theorem ASN1_tag2str_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "ASN1_tag2str" ++ prog.globalEnv).lookup "tag2str" = some (b1, (.array (.const_ (.ptr (.const_ (.int .i8)))) (some 31)))) :
    PCMBodyValid prog cfg ext n "ASN1_tag2str" OpenSSL.CryptoAsn1.Asn1Parse.sourceTU_fn_ASN1_tag2str (ASN1_tag2str_inferred_spec prog.tags b1) := by
  pcm_enter
  rcases _g with ⟨_x0, q, vs0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1Asn1Parse
