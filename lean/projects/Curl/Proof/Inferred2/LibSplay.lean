import Curl.Code.lib.«splay.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/splay.c`: bodies that call functions

`Curl_timeouts_remove`.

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

namespace Curl.Proof.Inferred2.LibSplay

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_timeouts_remove`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `splayremove`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_timeouts_remove_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Splay.sourceTU_fn_Curl_timeouts_remove.params.map (·.ty)
  retTy := Curl.Lib.Splay.sourceTU_fn_Curl_timeouts_remove.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 2100 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.structTy "Curl_tree")) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 2100) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 1792 + 272 + 0) : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Splay.sourceTU_fn_Curl_timeouts_remove.retTy rv⌝

theorem Curl_timeouts_remove_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_timeouts_remove" ++ prog.globalEnv).lookup "splayremove" = none)
    (hce0 : enumConst? prog.tags "splayremove" = none)
    (hcp0 : prog.fnProtos "splayremove" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_tree")), (.ptr (.structTy "Curl_tree")), (.ptr (.ptr (.structTy "Curl_tree")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_tree")), (.ptr (.structTy "Curl_tree")), (.ptr (.ptr (.structTy "Curl_tree")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_tree")), (.ptr (.structTy "Curl_tree")), (.ptr (.ptr (.structTy "Curl_tree")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "splayremove" (PCMFnSpec.handed [(.ptr (.structTy "Curl_tree")), (.ptr (.structTy "Curl_tree")), (.ptr (.ptr (.structTy "Curl_tree")))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "state" = some (1792, (.structTy "UrlState")))
    (hfl1 : fieldLayout? prog.tags (.structTy "UrlState") "timeouts" = some (272, (.structTy "expire_timers")))
    (hfl2 : fieldLayout? prog.tags (.structTy "expire_timers") "splaynode" = some (0, (.structTy "Curl_tree")))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_tree") "registered" = some (36, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_timeouts") "tree" = some (0, (.ptr (.structTy "Curl_tree")))) :
    PCMBodyValid prog cfg ext n "Curl_timeouts_remove" Curl.Lib.Splay.sourceTU_fn_Curl_timeouts_remove (Curl_timeouts_remove_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibSplay
