import OpenSSL.Code.crypto.slh_dsa.«slh_adrs.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/slh_dsa/slh_adrs.c`: bodies proved under an inferred footprint

`slh_adrsc_set_layer_address`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoSlhDsaSlhAdrs

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `slh_adrsc_set_layer_address`: footprint inferred by `pcm_infer_fn`.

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
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def slh_adrsc_set_layer_address_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoSlhDsa.SlhAdrs.sourceTU_fn_slh_adrsc_set_layer_address.params.map (·.ty)
  retTy := OpenSSL.CryptoSlhDsa.SlhAdrs.sourceTU_fn_slh_adrsc_set_layer_address.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoSlhDsa.SlhAdrs.sourceTU_fn_slh_adrsc_set_layer_address.retTy rv⌝

theorem slh_adrsc_set_layer_address_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "slh_adrsc_set_layer_address" OpenSSL.CryptoSlhDsa.SlhAdrs.sourceTU_fn_slh_adrsc_set_layer_address (slh_adrsc_set_layer_address_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoSlhDsaSlhAdrs
