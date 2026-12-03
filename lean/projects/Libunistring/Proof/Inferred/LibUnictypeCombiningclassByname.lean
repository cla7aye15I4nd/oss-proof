import Libunistring.Code.lib.unictype.«combiningclass_byname.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/unictype/combiningclass_byname.c`: bodies proved under an inferred footprint

`combining_class_hash`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred.LibUnictypeCombiningclassByname

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `combining_class_hash`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 3 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def combining_class_hash_inferred_spec (_tags : TypeEnv) (b2 : BlockId) : PCMFnSpec where
  paramTys := Libunistring.LibUnictype.CombiningclassByname.sourceTU_fn_combining_class_hash.params.map (·.ty)
  retTy := Libunistring.LibUnictype.CombiningclassByname.sourceTU_fn_combining_class_hash.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BlockMeta × List UInt8 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1.length = 256 ∧ (((Int.ofNat 0).bmod 4294967296).toNat < g.2.2.2.2.2.2.2.length) ∧ ((((↑((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) - (↑1 : Int)) %    (↑18446744073709551616 : Int)).toNat <  g.2.2.2.2.2.2.2.length) ∧ (((Int.ofNat 5).bmod 4294967296).toNat < g.2.2.2.2.2.2.2.length)⌝ ∗
    BlockInfo b2 g.2.2.2.2.1 ∗
    BytesAt b2 0 g.2.2.2.1 g.2.2.2.2.2.1 ∗
    BlockInfo g.1 g.2.2.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Libunistring.LibUnictype.CombiningclassByname.sourceTU_fn_combining_class_hash.retTy rv⌝ ∗
    BlockInfo b2 g.2.2.2.2.1 ∗
    BytesAt b2 0 g.2.2.2.1 g.2.2.2.2.2.1 ∗
    BlockInfo g.1 g.2.2.2.2.2.2.1 ∗
    BytesAt g.1 g.2.1 g.2.2.2.1 g.2.2.2.2.2.2.2

theorem combining_class_hash_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "combining_class_hash" ++ prog.globalEnv).lookup "asso_values" = some (b2, (.array (.const_ (.int .u8)) (some 256)))) :
    PCMBodyValid prog cfg ext n "combining_class_hash" Libunistring.LibUnictype.CombiningclassByname.sourceTU_fn_combining_class_hash (combining_class_hash_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, bi0, bs0, bi1, bs1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Libunistring.Proof.Inferred.LibUnictypeCombiningclassByname
