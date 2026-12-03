import Ngtcp2.Code.lib.«ngtcp2_gaptr.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_gaptr.c`: bodies that call functions

`gaptr_gap_init`, `ngtcp2_gaptr_free`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Ngtcp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred2.Gaptr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gaptr_gap_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ksl_insert`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gaptr_gap_init_inferred_spec (_tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Gaptr.sourceTU_fn_gaptr_gap_init.params.map (·.ty)
  retTy := Ngtcp2.Gaptr.sourceTU_fn_gaptr_gap_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.null, Val.ptr b1 0, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Gaptr.sourceTU_fn_gaptr_gap_init.retTy rv⌝

theorem gaptr_gap_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gaptr_gap_init" ++ prog.globalEnv).lookup "ngtcp2_ksl_insert" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ksl_insert" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ksl_insert" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))), (.ptr (.typedef "ngtcp2_ksl_it" (.structTy "ngtcp2_ksl_it"))), (.ptr (.const_ (.typedef "ngtcp2_ksl_key" .void))), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))), (.ptr (.typedef "ngtcp2_ksl_it" (.structTy "ngtcp2_ksl_it"))), (.ptr (.const_ (.typedef "ngtcp2_ksl_key" .void))), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))), (.ptr (.typedef "ngtcp2_ksl_it" (.structTy "ngtcp2_ksl_it"))), (.ptr (.const_ (.typedef "ngtcp2_ksl_key" .void))), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ksl_insert" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))), (.ptr (.typedef "ngtcp2_ksl_it" (.structTy "ngtcp2_ksl_it"))), (.ptr (.const_ (.typedef "ngtcp2_ksl_key" .void))), (.ptr .void)] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_gaptr") "gap" = some (0, (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl"))))
    (hgv1 : (prog.fnStatics "gaptr_gap_init" ++ prog.globalEnv).lookup "end" = some (b1, (.const_ (.typedef "ngtcp2_range" (.structTy "ngtcp2_range"))))) :
    PCMBodyValid prog cfg ext n "gaptr_gap_init" Ngtcp2.Gaptr.sourceTU_fn_gaptr_gap_init (gaptr_gap_init_inferred_spec prog.tags b1 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_gaptr_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_ksl_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_gaptr_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Gaptr.sourceTU_fn_ngtcp2_gaptr_free.params.map (·.ty)
  retTy := Ngtcp2.Gaptr.sourceTU_fn_ngtcp2_gaptr_free.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Gaptr.sourceTU_fn_ngtcp2_gaptr_free.retTy rv⌝

theorem ngtcp2_gaptr_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_gaptr_free" ++ prog.globalEnv).lookup "ngtcp2_ksl_free" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_ksl_free" = none)
    (hcp0 : prog.fnProtos "ngtcp2_ksl_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_ksl_free" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_gaptr") "gap" = some (0, (.typedef "ngtcp2_ksl" (.structTy "ngtcp2_ksl")))) :
    PCMBodyValid prog cfg ext n "ngtcp2_gaptr_free" Ngtcp2.Gaptr.sourceTU_fn_ngtcp2_gaptr_free (ngtcp2_gaptr_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Gaptr
