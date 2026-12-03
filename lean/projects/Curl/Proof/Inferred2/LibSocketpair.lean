import Curl.Code.lib.«socketpair.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/socketpair.c`: bodies that call functions

`Curl_wakeup_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Curl/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred2.LibSocketpair

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_wakeup_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `wakeup_eventfd`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_wakeup_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Socketpair.sourceTU_fn_Curl_wakeup_init.params.map (·.ty)
  retTy := Curl.Lib.Socketpair.sourceTU_fn_Curl_wakeup_init.retTy
  ghost := BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u8 (if (g.2.2.1.toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Socketpair.sourceTU_fn_Curl_wakeup_init.retTy rv⌝

theorem Curl_wakeup_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_wakeup_init" ++ prog.globalEnv).lookup "wakeup_eventfd" = none)
    (hce0 : enumConst? prog.tags "wakeup_eventfd" = none)
    (hcp0 : prog.fnProtos "wakeup_eventfd" = some ((PCMFnSpec.handed [(.ptr (.typedef "curl_socket_t" (.int .i32))), .bool] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "curl_socket_t" (.int .i32))), .bool] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "curl_socket_t" (.int .i32))), .bool] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "wakeup_eventfd" (PCMFnSpec.handed [(.ptr (.typedef "curl_socket_t" (.int .i32))), .bool] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "Curl_wakeup_init" Curl.Lib.Socketpair.sourceTU_fn_Curl_wakeup_init (Curl_wakeup_init_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred2.LibSocketpair
