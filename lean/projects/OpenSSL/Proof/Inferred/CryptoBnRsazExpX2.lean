import OpenSSL.Code.crypto.bn.«rsaz_exp_x2.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/bn/rsaz_exp_x2.c`: bodies proved under an inferred footprint

`number_of_digits`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoBnRsazExpX2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `number_of_digits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the 4 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def number_of_digits_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoBn.RsazExpX2.sourceTU_fn_number_of_digits.params.map (·.ty)
  retTy := OpenSSL.CryptoBn.RsazExpX2.sourceTU_fn_number_of_digits.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2] ∧ (-2147483648 ≤ g.1.toInt + g.2.toInt ∧ g.1.toInt + g.2.toInt ≤ 2147483647) ∧ (-2147483648 ≤ (g.1.toInt + g.2.toInt).bmod 4294967296 - 1 ∧ (g.1.toInt + g.2.toInt).bmod 4294967296 - 1 ≤ 2147483647) ∧ (¬g.2.toInt = 0) ∧ (-2147483648 ≤ (((g.1.toInt + g.2.toInt).bmod 4294967296 - 1).bmod 4294967296).tdiv g.2.toInt ∧  (((g.1.toInt + g.2.toInt).bmod 4294967296 - 1).bmod 4294967296).tdiv g.2.toInt ≤ 2147483647)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoBn.RsazExpX2.sourceTU_fn_number_of_digits.retTy rv⌝

theorem number_of_digits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "number_of_digits" OpenSSL.CryptoBn.RsazExpX2.sourceTU_fn_number_of_digits (number_of_digits_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1⟩
  have ⟨⟨heq, _hreq0, _hreq1, _hreq2, _hreq3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hreq0 _hreq1 _hreq2 _hreq3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoBnRsazExpX2
