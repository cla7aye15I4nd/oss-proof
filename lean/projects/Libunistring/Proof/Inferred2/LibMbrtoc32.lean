import Libunistring.Code.lib.«mbrtoc32.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/mbrtoc32.c`: bodies that call functions

`streq0`, `streq1`, `streq2`, `streq3`, `streq4`, `streq5`, `streq6`, `streq7`, `streq8`.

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

namespace Libunistring.Proof.Inferred2.LibMbrtoc32

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `streq0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `streq1`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def streq0_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq0.params.map (·.ty)
  retTy := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq0.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i8 g.2.2.2.2.1, .int .i8 g.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i8 g.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq0.retTy rv⌝

theorem streq0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "streq0" ++ prog.globalEnv).lookup "streq1" = none)
    (hce0 : enumConst? prog.tags "streq1" = none)
    (hcp0 : prog.fnProtos "streq1" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "streq1" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "streq0" Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq0 (streq0_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, _x5, _x6, _x7, _x8, _x9, _x10, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 heq
  injection heq with _ha9 heq
  injection heq with _ha10 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  injection _ha8 with _ _hb8
  replace _hb8 := _hb8.symm
  subst _hb8
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  injection _ha10 with _ _hb10
  replace _hb10 := _hb10.symm
  subst _hb10
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `streq1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `streq2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def streq1_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq1.params.map (·.ty)
  retTy := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq1.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i8 g.2.2.2.2.1, .int .i8 g.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1) g.2.2.2.2.2.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i8 g.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq1.retTy rv⌝

theorem streq1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "streq1" ++ prog.globalEnv).lookup "streq2" = none)
    (hce0 : enumConst? prog.tags "streq2" = none)
    (hcp0 : prog.fnProtos "streq2" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "streq2" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "streq1" Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq1 (streq1_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, _x5, _x6, _x7, _x8, _x9, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 heq
  injection heq with _ha9 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  injection _ha8 with _ _hb8
  replace _hb8 := _hb8.symm
  subst _hb8
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `streq2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `streq3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def streq2_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq2.params.map (·.ty)
  retTy := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i8 g.2.2.2.2.1, .int .i8 g.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 2 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2) g.2.2.2.2.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i8 g.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq2.retTy rv⌝

theorem streq2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "streq2" ++ prog.globalEnv).lookup "streq3" = none)
    (hce0 : enumConst? prog.tags "streq3" = none)
    (hcp0 : prog.fnProtos "streq3" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "streq3" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "streq2" Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq2 (streq2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, _x5, _x6, _x7, _x8, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  injection _ha8 with _ _hb8
  replace _hb8 := _hb8.symm
  subst _hb8
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `streq3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `streq4`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def streq3_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq3.params.map (·.ty)
  retTy := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq3.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i8 g.2.2.2.2.1, .int .i8 g.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 3 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 3) g.2.2.2.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i8 g.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq3.retTy rv⌝

theorem streq3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "streq3" ++ prog.globalEnv).lookup "streq4" = none)
    (hce0 : enumConst? prog.tags "streq4" = none)
    (hcp0 : prog.fnProtos "streq4" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "streq4" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "streq3" Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq3 (streq3_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, _x5, _x6, _x7, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `streq4`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `streq5`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def streq4_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq4.params.map (·.ty)
  retTy := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq4.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i8 g.2.2.2.2.1, .int .i8 g.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 4 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i8 g.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq4.retTy rv⌝

theorem streq4_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "streq4" ++ prog.globalEnv).lookup "streq5" = none)
    (hce0 : enumConst? prog.tags "streq5" = none)
    (hcp0 : prog.fnProtos "streq5" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "streq5" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "streq4" Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq4 (streq4_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, _x5, _x6, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `streq5`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `streq6`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def streq5_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq5.params.map (·.ty)
  retTy := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq5.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i8 g.2.2.2.2.1, .int .i8 g.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.2.1] ∧ g.2.1 + 5 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 5) g.2.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i8 g.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.1, Val.int IntKind.i8 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq5.retTy rv⌝

theorem streq5_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "streq5" ++ prog.globalEnv).lookup "streq6" = none)
    (hce0 : enumConst? prog.tags "streq6" = none)
    (hcp0 : prog.fnProtos "streq6" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "streq6" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "streq5" Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq5 (streq5_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, _x5, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `streq6`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `streq7`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def streq6_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq6.params.map (·.ty)
  retTy := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq6.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × BitVec 8 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i8 g.2.2.2.2.1, .int .i8 g.2.2.2.2.2.1, .int .i8 g.2.2.2.2.2.2.1] ∧ g.2.1 + 6 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 6) g.2.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i8 g.2.2.2.2.2.1,  Val.int IntKind.i8 g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq6.retTy rv⌝

theorem streq6_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "streq6" ++ prog.globalEnv).lookup "streq7" = none)
    (hce0 : enumConst? prog.tags "streq7" = none)
    (hcp0 : prog.fnProtos "streq7" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "streq7" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "streq6" Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq6 (streq6_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, _x4, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `streq7`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `streq8`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def streq7_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq7.params.map (·.ty)
  retTy := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq7.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × BitVec 8 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i8 g.2.2.2.2.1, .int .i8 g.2.2.2.2.2.1] ∧ g.2.1 + 7 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 7) g.2.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i8 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq7.retTy rv⌝

theorem streq7_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "streq7" ++ prog.globalEnv).lookup "streq8" = none)
    (hce0 : enumConst? prog.tags "streq8" = none)
    (hcp0 : prog.fnProtos "streq8" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "streq8" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .i8)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "streq7" Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq7 (streq7_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `streq8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `streq9`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def streq8_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq8.params.map (·.ty)
  retTy := Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq8.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × Frac × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i8 g.2.2.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.1 (.int .i8) (.int .i8 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq8.retTy rv⌝

theorem streq8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "streq8" ++ prog.globalEnv).lookup "streq9" = none)
    (hce0 : enumConst? prog.tags "streq9" = none)
    (hcp0 : prog.fnProtos "streq9" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "streq9" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "streq8" Libunistring.Lib.Mbrtoc32.sourceTU_fn_streq8 (streq8_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Libunistring.Proof.Inferred2.LibMbrtoc32
