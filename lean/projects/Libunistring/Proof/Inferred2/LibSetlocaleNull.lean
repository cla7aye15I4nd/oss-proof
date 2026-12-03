import Libunistring.Code.lib.«setlocale_null.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/setlocale_null.c`: bodies that call functions

`libunistring_setlocale_null`, `libunistring_setlocale_null_r`.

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

namespace Libunistring.Proof.Inferred2.LibSetlocaleNull

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_setlocale_null`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `libunistring_setlocale_null_unlocked`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_setlocale_null_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.SetlocaleNull.sourceTU_fn_libunistring_setlocale_null.params.map (·.ty)
  retTy := Libunistring.Lib.SetlocaleNull.sourceTU_fn_libunistring_setlocale_null.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.SetlocaleNull.sourceTU_fn_libunistring_setlocale_null.retTy rv⌝

theorem libunistring_setlocale_null_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_setlocale_null" ++ prog.globalEnv).lookup "libunistring_setlocale_null_unlocked" = none)
    (hce0 : enumConst? prog.tags "libunistring_setlocale_null_unlocked" = none)
    (hcp0 : prog.fnProtos "libunistring_setlocale_null_unlocked" = some ((PCMFnSpec.handed [(.int .i32)] false (.ptr (.const_ (.int .i8))) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.const_ (.int .i8))) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.ptr (.const_ (.int .i8))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "libunistring_setlocale_null_unlocked" (PCMFnSpec.handed [(.int .i32)] false (.ptr (.const_ (.int .i8))) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_setlocale_null" Libunistring.Lib.SetlocaleNull.sourceTU_fn_libunistring_setlocale_null (libunistring_setlocale_null_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_setlocale_null_r`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `libunistring_setlocale_null_r_unlocked`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_setlocale_null_r_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.SetlocaleNull.sourceTU_fn_libunistring_setlocale_null_r.params.map (·.ty)
  retTy := Libunistring.Lib.SetlocaleNull.sourceTU_fn_libunistring_setlocale_null_r.retTy
  ghost := BitVec 32 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .int .u64 g.2.2.2.1] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.int IntKind.i32 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.SetlocaleNull.sourceTU_fn_libunistring_setlocale_null_r.retTy rv⌝

theorem libunistring_setlocale_null_r_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_setlocale_null_r" ++ prog.globalEnv).lookup "libunistring_setlocale_null_r_unlocked" = none)
    (hce0 : enumConst? prog.tags "libunistring_setlocale_null_r_unlocked" = none)
    (hcp0 : prog.fnProtos "libunistring_setlocale_null_r_unlocked" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "libunistring_setlocale_null_r_unlocked" (PCMFnSpec.handed [(.int .i32), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_setlocale_null_r" Libunistring.Lib.SetlocaleNull.sourceTU_fn_libunistring_setlocale_null_r (libunistring_setlocale_null_r_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Libunistring.Proof.Inferred2.LibSetlocaleNull
