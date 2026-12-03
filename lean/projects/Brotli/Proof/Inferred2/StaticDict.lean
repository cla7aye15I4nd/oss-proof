import Brotli.Code.c.enc.«static_dict.c»
import Brotli.Proof.Inferred.Dictionary
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/static_dict.c`: bodies that call functions

`AddMatch`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Brotli/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred2.StaticDict

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `AddMatch`: footprint inferred by `pcm_infer_fn`.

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
The body calls `brotli_min_uint32_t`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def AddMatch_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.StaticDict.sourceTU_fn_AddMatch.params.map (·.ty)
  retTy := Brotli.StaticDict.sourceTU_fn_AddMatch.retTy
  ghost := BitVec 64 × BitVec 64 × BitVec 64 × BlockId × Nat × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1.perm = .rw ∧ (g.2.1.toNat < g.2.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.2.2.1 g.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 Frac.full (.int .u32) g.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.StaticDict.sourceTU_fn_AddMatch.retTy rv⌝

theorem AddMatch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "AddMatch" ++ prog.globalEnv).lookup "brotli_min_uint32_t" = none)
    (hce0 : enumConst? prog.tags "brotli_min_uint32_t" = none)
    (hcp0 : prog.fnProtos "brotli_min_uint32_t" = some ((Brotli.Proof.Inferred.Dictionary.brotli_min_uint32_t_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Dictionary.brotli_min_uint32_t_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Dictionary.brotli_min_uint32_t_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "brotli_min_uint32_t" (Brotli.Proof.Inferred.Dictionary.brotli_min_uint32_t_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "AddMatch" Brotli.StaticDict.sourceTU_fn_AddMatch (AddMatch_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, _x2, b3, o3, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha3
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Brotli.Proof.Inferred2.StaticDict
