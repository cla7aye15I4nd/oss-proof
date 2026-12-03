import Curl.Code.lib.«escape.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/escape.c`: bodies proved under an inferred footprint

`Curl_hexbyte`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibEscape

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_hexbyte`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_hexbyte_inferred_spec (_tags : TypeEnv) (b2 : BlockId) : PCMFnSpec where
  paramTys := Curl.Lib.Escape.sourceTU_fn_Curl_hexbyte.params.map (·.ty)
  retTy := Curl.Lib.Escape.sourceTU_fn_Curl_hexbyte.retTy
  ghost := BlockId × Nat × BitVec 8 × Frac × BlockMeta × List UInt8 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.1.length) ∧ (((BitVec.ofInt 32 (↑g.2.2.1.toNat : Int)).sshiftRight 4).toInt.toNat < g.2.2.2.2.2.2.2.length) ∧ (0 < g.2.2.2.2.2.1.length →  ((BitVec.ofInt 32 (↑g.2.2.1.toNat : Int)).sshiftRight 4).toInt.toNat < g.2.2.2.2.2.2.2.length →   1 <    (g.2.2.2.2.2.1.set 0      {       toBitVec :=        BitVec.ofNat 8         (g.2.2.2.2.2.2.2.getD ((BitVec.ofInt 32 (↑g.2.2.1.toNat : Int)).sshiftRight 4).toInt.toNat 0).toNat }).length) ∧ (((BitVec.ofInt 32 (↑g.2.2.1.toNat : Int)).sshiftRight 4).toInt.toNat < g.2.2.2.2.2.2.2.length →  1 <    (g.2.2.2.2.2.1.set 0      {       toBitVec :=        BitVec.ofNat 8         (g.2.2.2.2.2.2.2.getD ((BitVec.ofInt 32 (↑g.2.2.1.toNat : Int)).sshiftRight 4).toInt.toNat 0).toNat }).length →   (BitVec.ofInt 32 (↑g.2.2.1.toNat : Int) &&& 15#32).toInt.toNat < g.2.2.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2.2.1 ∗
    BlockInfo b2 g.2.2.2.2.2.2.1 ∗
    BytesAt b2 0 g.2.2.2.1 g.2.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Escape.sourceTU_fn_Curl_hexbyte.retTy rv⌝

theorem Curl_hexbyte_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "Curl_hexbyte" ++ prog.globalEnv).lookup "Curl_udigits" = some (b2, (.array (.const_ (.int .u8)) none))) :
    PCMBodyValid prog cfg ext n "Curl_hexbyte" Curl.Lib.Escape.sourceTU_fn_Curl_hexbyte (Curl_hexbyte_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, bi0, bs0, bi1, bs1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred.LibEscape
