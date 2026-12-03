import Libunistring.Code.lib.unistr.«u8-uctomb.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/unistr/u8-uctomb.c`: bodies proved under an inferred footprint

`u8_uctomb`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred.LibUnistrU8Uctomb

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `u8_uctomb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def u8_uctomb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Libunistring.LibUnistr.U8Uctomb.sourceTU_fn_u8_uctomb.params.map (·.ty)
  retTy := Libunistring.LibUnistr.U8Uctomb.sourceTU_fn_u8_uctomb.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .i64 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1.perm = .rw ∧ (0 < g.2.2.2.2.2.length) ∧ (((Int.ofNat 3).bmod 4294967296).toNat < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 Frac.full g.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUnistr.U8Uctomb.sourceTU_fn_u8_uctomb.retTy rv⌝

theorem u8_uctomb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "u8_uctomb" Libunistring.LibUnistr.U8Uctomb.sourceTU_fn_u8_uctomb (u8_uctomb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

end Libunistring.Proof.Inferred.LibUnistrU8Uctomb
