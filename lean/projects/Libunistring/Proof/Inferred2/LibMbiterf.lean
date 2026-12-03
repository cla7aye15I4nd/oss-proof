import Libunistring.Code.lib.«mbiterf.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/mbiterf.c`: bodies that call functions

`libunistring_mb_width_aux`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Libunistring/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libunistring/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libunistring.Proof.Inferred2.LibMbiterf

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_mb_width_aux`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `libunistring_c32width`, `libunistring_c32iscntrl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_mb_width_aux_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbiterf.sourceTU_fn_libunistring_mb_width_aux.params.map (·.ty)
  retTy := Libunistring.Lib.Mbiterf.sourceTU_fn_libunistring_mb_width_aux.retTy
  ghost := BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2.1 [Val.int IntKind.u32 g.1] ∗
    P1 g.2.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbiterf.sourceTU_fn_libunistring_mb_width_aux.retTy rv⌝

theorem libunistring_mb_width_aux_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_mb_width_aux" ++ prog.globalEnv).lookup "libunistring_c32width" = none)
    (hce0 : enumConst? prog.tags "libunistring_c32width" = none)
    (hcp0 : prog.fnProtos "libunistring_c32width" = some ((PCMFnSpec.handed [(.typedef "char32_t" (.typedef "__uint_least32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "char32_t" (.typedef "__uint_least32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "char32_t" (.typedef "__uint_least32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "libunistring_c32width" (PCMFnSpec.handed [(.typedef "char32_t" (.typedef "__uint_least32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "libunistring_mb_width_aux" ++ prog.globalEnv).lookup "libunistring_c32iscntrl" = none)
    (hce1 : enumConst? prog.tags "libunistring_c32iscntrl" = none)
    (hcp1 : prog.fnProtos "libunistring_c32iscntrl" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "libunistring_c32iscntrl" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "libunistring_mb_width_aux" Libunistring.Lib.Mbiterf.sourceTU_fn_libunistring_mb_width_aux (libunistring_mb_width_aux_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨_x0, gc0, gc1⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Libunistring.Proof.Inferred2.LibMbiterf
