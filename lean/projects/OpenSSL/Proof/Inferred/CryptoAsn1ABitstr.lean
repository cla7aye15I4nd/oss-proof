import OpenSSL.Code.crypto.asn1.«a_bitstr.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/asn1/a_bitstr.c`: bodies proved under an inferred footprint

`ASN1_BIT_STRING_get_bit`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoAsn1ABitstr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ASN1_BIT_STRING_get_bit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ASN1_BIT_STRING_get_bit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoAsn1.ABitstr.sourceTU_fn_ASN1_BIT_STRING_get_bit.params.map (·.ty)
  retTy := OpenSSL.CryptoAsn1.ABitstr.sourceTU_fn_ASN1_BIT_STRING_get_bit.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × Frac × BitVec 32 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ (¬g.2.2.1.toInt < 0 →  ¬g.2.2.2.2.2.2.1.toInt < ((g.2.2.1.toInt.tdiv 8).bmod 4294967296 + 1).bmod 4294967296 →   ((g.2.2.1.toInt.tdiv 8).bmod 4294967296).toNat < g.2.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    BlockInfo g.2.2.2.1 g.2.2.2.2.2.2.2.1 ∗
    BytesAt g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoAsn1.ABitstr.sourceTU_fn_ASN1_BIT_STRING_get_bit.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.ptr (.int .u8)) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    BlockInfo g.2.2.2.1 g.2.2.2.2.2.2.2.1 ∗
    BytesAt g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2

theorem ASN1_BIT_STRING_get_bit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "asn1_string_st") "length" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "asn1_string_st") "data" = some (8, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "ASN1_BIT_STRING_get_bit" OpenSSL.CryptoAsn1.ABitstr.sourceTU_fn_ASN1_BIT_STRING_get_bit (ASN1_BIT_STRING_get_bit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, q, v0, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoAsn1ABitstr
