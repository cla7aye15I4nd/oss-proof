import OpenLDAP.Code.libraries.liblunicode.ure.«ure.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/liblunicode/ure/ure.c`: bodies that call functions

`ure_buffer_create`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenLDAP/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred2.LiblunicodeUre

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ure_buffer_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `calloc`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ure_buffer_create_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblunicode.Ure.sourceTU_fn_ure_buffer_create.params.map (·.ty)
  retTy := OpenLDAP.Liblunicode.Ure.sourceTU_fn_ure_buffer_create.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "_ure_buffer_t" (CTy.structTy "_ure_buffer_t"))))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblunicode.Ure.sourceTU_fn_ure_buffer_create.retTy rv⌝

theorem ure_buffer_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ure_buffer_create" ++ prog.globalEnv).lookup "calloc" = none)
    (hce0 : enumConst? prog.tags "calloc" = none)
    (hcp0 : prog.fnProtos "calloc" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "calloc" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ure_buffer_create" OpenLDAP.Liblunicode.Ure.sourceTU_fn_ure_buffer_create (ure_buffer_create_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LiblunicodeUre
