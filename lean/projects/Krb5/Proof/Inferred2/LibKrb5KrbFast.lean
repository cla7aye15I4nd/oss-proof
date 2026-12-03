import Krb5.Code.src.lib.krb5.krb.«fast.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/fast.c`: bodies that call functions

`k5_upgrade_to_fast_p`, `krb5int_fast_free_state`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibKrb5KrbFast

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_upgrade_to_fast_p`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5int_find_pa_data`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_upgrade_to_fast_p_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Fast.sourceTU_fn_k5_upgrade_to_fast_p.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Fast.sourceTU_fn_k5_upgrade_to_fast_p.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 144 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 128) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 144) g.2.2.2.2.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 136)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Fast.sourceTU_fn_k5_upgrade_to_fast_p.retTy rv⌝

theorem k5_upgrade_to_fast_p_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_upgrade_to_fast_p" ++ prog.globalEnv).lookup "krb5int_find_pa_data" = none)
    (hce0 : enumConst? prog.tags "krb5int_find_pa_data" = none)
    (hcp0 : prog.fnProtos "krb5int_find_pa_data" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))), (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))), (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))), (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5int_find_pa_data" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))), (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5int_fast_request_state") "armor_key" = some (128, (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "krb5int_fast_request_state") "fast_state_flags" = some (144, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "k5_upgrade_to_fast_p" Krb5.LibKrb5Krb.Fast.sourceTU_fn_k5_upgrade_to_fast_p (k5_upgrade_to_fast_p_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_fast_free_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_keyblock`, `krb5_free_fast_armor`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5int_fast_free_state_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Fast.sourceTU_fn_krb5int_fast_free_state.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Fast.sourceTU_fn_krb5int_fast_free_state.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 136 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 128) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.1 (.ptr (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor"))) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Fast.sourceTU_fn_krb5int_fast_free_state.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 128) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 136) g.2.2.2.2.1 (.ptr (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor"))) g.2.2.2.2.2.2.1

theorem krb5int_fast_free_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_fast_free_state" ++ prog.globalEnv).lookup "krb5_free_keyblock" = none)
    (hce0 : enumConst? prog.tags "krb5_free_keyblock" = none)
    (hcp0 : prog.fnProtos "krb5_free_keyblock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_keyblock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5int_fast_free_state" ++ prog.globalEnv).lookup "krb5_free_fast_armor" = none)
    (hce1 : enumConst? prog.tags "krb5_free_fast_armor" = none)
    (hcp1 : prog.fnProtos "krb5_free_fast_armor" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_fast_armor" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor")))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5int_fast_free_state" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5int_fast_request_state") "armor_key" = some (128, (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "krb5int_fast_request_state") "armor" = some (136, (.ptr (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor"))))) :
    PCMBodyValid prog cfg ext n "krb5int_fast_free_state" Krb5.LibKrb5Krb.Fast.sourceTU_fn_krb5int_fast_free_state (krb5int_fast_free_state_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KrbFast
