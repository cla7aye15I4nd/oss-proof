import Libunistring.Code.lib.uninorm.«uninorm-filter.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/uninorm/uninorm-filter.c`: bodies that call functions

`uninorm_filter_free`.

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

namespace Libunistring.Proof.Inferred2.LibUninormUninormFilter

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `uninorm_filter_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `uninorm_filter_flush`, `abort`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def uninorm_filter_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.LibUninorm.UninormFilter.sourceTU_fn_uninorm_filter_free.params.map (·.ty)
  retTy := Libunistring.LibUninorm.UninormFilter.sourceTU_fn_uninorm_filter_free.retTy
  ghost := BlockId × Nat × Frac × Val × BitVec 64 × G0 × G1 × G2 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1072 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1056) g.2.2.1 (.ptr (.structTy "ucs4_with_ccc")) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 1072) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.1 [] ∗
    P2 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.LibUninorm.UninormFilter.sourceTU_fn_uninorm_filter_free.retTy rv⌝

theorem uninorm_filter_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "uninorm_filter_free" ++ prog.globalEnv).lookup "uninorm_filter_flush" = none)
    (hce0 : enumConst? prog.tags "uninorm_filter_flush" = none)
    (hcp0 : prog.fnProtos "uninorm_filter_flush" = some ((PCMFnSpec.handed [(.ptr (.structTy "uninorm_filter"))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "uninorm_filter"))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "uninorm_filter"))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "uninorm_filter_flush" (PCMFnSpec.handed [(.ptr (.structTy "uninorm_filter"))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "uninorm_filter_free" ++ prog.globalEnv).lookup "abort" = none)
    (hce1 : enumConst? prog.tags "abort" = none)
    (hcp1 : prog.fnProtos "abort" = some ((PCMFnSpec.handed ([] : List CTy) false .void P1).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P1).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "abort" (PCMFnSpec.handed ([] : List CTy) false .void P1))
    (hcl2 : (prog.fnStatics "uninorm_filter_free" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "uninorm_filter") "sortbuf_count" = some (1072, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "uninorm_filter") "sortbuf" = some (1056, (.ptr (.structTy "ucs4_with_ccc"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "uninorm_filter") "sortbuf_preallocated" = some (32, (.array (.structTy "ucs4_with_ccc") (some 128)))) :
    PCMBodyValid prog cfg ext n "uninorm_filter_free" Libunistring.LibUninorm.UninormFilter.sourceTU_fn_uninorm_filter_free (uninorm_filter_free_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Libunistring.Proof.Inferred2.LibUninormUninormFilter
