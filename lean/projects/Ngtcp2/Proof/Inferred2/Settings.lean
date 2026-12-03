import Ngtcp2.Code.lib.«ngtcp2_settings.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/ngtcp2_settings.c`: bodies that call functions

`ngtcp2_settings_convert_to_latest`.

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

namespace Ngtcp2.Proof.Inferred2.Settings

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_settings_convert_to_latest`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ngtcp2_settings_default_versioned`, `settings_copy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ngtcp2_settings_convert_to_latest_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Ngtcp2.Settings.sourceTU_fn_ngtcp2_settings_convert_to_latest.params.map (·.ty)
  retTy := Ngtcp2.Settings.sourceTU_fn_ngtcp2_settings_convert_to_latest.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 5), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Settings.sourceTU_fn_ngtcp2_settings_convert_to_latest.retTy rv⌝

theorem ngtcp2_settings_convert_to_latest_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ngtcp2_settings_convert_to_latest" ++ prog.globalEnv).lookup "ngtcp2_settings_default_versioned" = none)
    (hce0 : enumConst? prog.tags "ngtcp2_settings_default_versioned" = none)
    (hcp0 : prog.fnProtos "ngtcp2_settings_default_versioned" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings")))] false .void P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings")))] false .void P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ngtcp2_settings_default_versioned" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings")))] false .void P0))
    (hcl1 : (prog.fnStatics "ngtcp2_settings_convert_to_latest" ++ prog.globalEnv).lookup "settings_copy" = none)
    (hce1 : enumConst? prog.tags "settings_copy" = none)
    (hcp1 : prog.fnProtos "settings_copy" = some ((PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings"))), (.ptr (.const_ (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings")))), (.int .i32)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings"))), (.ptr (.const_ (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings")))), (.int .i32)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings"))), (.ptr (.const_ (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings")))), (.int .i32)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "settings_copy" (PCMFnSpec.handed [(.ptr (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings"))), (.ptr (.const_ (.typedef "ngtcp2_settings" (.structTy "ngtcp2_settings")))), (.int .i32)] false .void P1)) :
    PCMBodyValid prog cfg ext n "ngtcp2_settings_convert_to_latest" Ngtcp2.Settings.sourceTU_fn_ngtcp2_settings_convert_to_latest (ngtcp2_settings_convert_to_latest_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Ngtcp2.Proof.Inferred2.Settings
