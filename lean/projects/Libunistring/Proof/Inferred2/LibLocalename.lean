import Libunistring.Code.lib.«localename.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/localename.c`: bodies that call functions

`libunistring_gl_locale_name`.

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

namespace Libunistring.Proof.Inferred2.LibLocalename

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_gl_locale_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `abort`, `libunistring_gl_locale_name_thread`, `libunistring_gl_locale_name_posix`, `libunistring_gl_locale_name_default`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_gl_locale_name_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Localename.sourceTU_fn_libunistring_gl_locale_name.params.map (·.ty)
  retTy := Libunistring.Lib.Localename.sourceTU_fn_libunistring_gl_locale_name.retTy
  ghost := BitVec 32 × BlockId × Nat × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [] ∗
    P1 g.2.2.2.2.1 [Val.int IntKind.i32 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.1 [Val.int IntKind.i32 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int))] ∗
    P3 g.2.2.2.2.2.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Localename.sourceTU_fn_libunistring_gl_locale_name.retTy rv⌝

theorem libunistring_gl_locale_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_gl_locale_name" ++ prog.globalEnv).lookup "abort" = none)
    (hce0 : enumConst? prog.tags "abort" = none)
    (hcp0 : prog.fnProtos "abort" = some ((PCMFnSpec.handed ([] : List CTy) false .void P0).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "abort" (PCMFnSpec.handed ([] : List CTy) false .void P0))
    (hcl1 : (prog.fnStatics "libunistring_gl_locale_name" ++ prog.globalEnv).lookup "libunistring_gl_locale_name_thread" = none)
    (hce1 : enumConst? prog.tags "libunistring_gl_locale_name_thread" = none)
    (hcp1 : prog.fnProtos "libunistring_gl_locale_name_thread" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P1).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P1).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "libunistring_gl_locale_name_thread" (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P1))
    (hcl2 : (prog.fnStatics "libunistring_gl_locale_name" ++ prog.globalEnv).lookup "libunistring_gl_locale_name_posix" = none)
    (hce2 : enumConst? prog.tags "libunistring_gl_locale_name_posix" = none)
    (hcp2 : prog.fnProtos "libunistring_gl_locale_name_posix" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P2).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P2).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "libunistring_gl_locale_name_posix" (PCMFnSpec.handed [(.int .i32), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P2))
    (hcl3 : (prog.fnStatics "libunistring_gl_locale_name" ++ prog.globalEnv).lookup "libunistring_gl_locale_name_default" = none)
    (hce3 : enumConst? prog.tags "libunistring_gl_locale_name_default" = none)
    (hcp3 : prog.fnProtos "libunistring_gl_locale_name_default" = some ((PCMFnSpec.handed ([] : List CTy) false (.ptr (.const_ (.int .i8))) P3).retTy, (PCMFnSpec.handed ([] : List CTy) false (.ptr (.const_ (.int .i8))) P3).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.ptr (.const_ (.int .i8))) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "libunistring_gl_locale_name_default" (PCMFnSpec.handed ([] : List CTy) false (.ptr (.const_ (.int .i8))) P3)) :
    PCMBodyValid prog cfg ext n "libunistring_gl_locale_name" Libunistring.Lib.Localename.sourceTU_fn_libunistring_gl_locale_name (libunistring_gl_locale_name_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Libunistring.Proof.Inferred2.LibLocalename
