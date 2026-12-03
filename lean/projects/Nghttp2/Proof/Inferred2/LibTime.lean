import Nghttp2.Code.lib.«nghttp2_time.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp2_time.c`: bodies that call functions

`nghttp2_time_now_sec`, `time_now`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Nghttp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred2.LibTime

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_time_now_sec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_time_now`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_time_now_sec_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Time.timeTU_fn_nghttp2_time_now_sec.params.map (·.ty)
  retTy := Nghttp2.Lib.Time.timeTU_fn_nghttp2_time_now_sec.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g []
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Time.timeTU_fn_nghttp2_time_now_sec.retTy rv⌝

theorem nghttp2_time_now_sec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_time_now_sec" ++ prog.globalEnv).lookup "nghttp2_time_now" = none)
    (hce0 : enumConst? prog.tags "nghttp2_time_now" = none)
    (hcp0 : prog.fnProtos "nghttp2_time_now" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_time_now" (PCMFnSpec.handed ([] : List CTy) false (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_time_now_sec" Nghttp2.Lib.Time.timeTU_fn_nghttp2_time_now_sec (nghttp2_time_now_sec_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `time_now`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `time`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def time_now_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Time.timeTU_fn_time_now.params.map (·.ty)
  retTy := Nghttp2.Lib.Time.timeTU_fn_time_now.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Time.timeTU_fn_time_now.retTy rv⌝

theorem time_now_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "time_now" ++ prog.globalEnv).lookup "time" = none)
    (hce0 : enumConst? prog.tags "time" = none)
    (hcp0 : prog.fnProtos "time" = some ((PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "time" (PCMFnSpec.handed [(.ptr (.typedef "time_t" (.typedef "__time_t" (.int .i64))))] false (.typedef "time_t" (.typedef "__time_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "time_now" Nghttp2.Lib.Time.timeTU_fn_time_now (time_now_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

end Nghttp2.Proof.Inferred2.LibTime
