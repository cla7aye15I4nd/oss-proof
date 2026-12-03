import OpenLDAP.Code.libraries.liblutil.«sockpair.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/liblutil/sockpair.c`: bodies that call functions

`lutil_pair`.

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

namespace OpenLDAP.Proof.Inferred2.LiblutilSockpair

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `lutil_pair`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pipe`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def lutil_pair_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblutil.Sockpair.sourceTU_fn_lutil_pair.params.map (·.ty)
  retTy := OpenLDAP.Liblutil.Sockpair.sourceTU_fn_lutil_pair.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblutil.Sockpair.sourceTU_fn_lutil_pair.retTy rv⌝

theorem lutil_pair_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "lutil_pair" ++ prog.globalEnv).lookup "pipe" = none)
    (hce0 : enumConst? prog.tags "pipe" = none)
    (hcp0 : prog.fnProtos "pipe" = some ((PCMFnSpec.handed [(.ptr (.int .i32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.int .i32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.int .i32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pipe" (PCMFnSpec.handed [(.ptr (.int .i32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "lutil_pair" OpenLDAP.Liblutil.Sockpair.sourceTU_fn_lutil_pair (lutil_pair_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LiblutilSockpair
