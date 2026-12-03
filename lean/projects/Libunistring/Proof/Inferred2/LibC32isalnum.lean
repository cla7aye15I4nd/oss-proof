import Libunistring.Code.lib.«c32isalnum.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/c32isalnum.c`: bodies that call functions

`libunistring_c32isalpha`, `libunistring_c32isblank`, `libunistring_c32iscntrl`,
`libunistring_c32isdigit`, `libunistring_c32isgraph`, `libunistring_c32islower`,
`libunistring_c32isprint`, `libunistring_c32ispunct`, `libunistring_c32isspace`,
`libunistring_c32isupper`, `libunistring_c32isxdigit`, `libunistring_c32tolower`,
`libunistring_c32width`.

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

namespace Libunistring.Proof.Inferred2.LibC32isalnum

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `libunistring_c32isalpha`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswalpha`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32isalpha_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isalpha.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isalpha.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isalpha.retTy rv⌝

theorem libunistring_c32isalpha_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32isalpha" ++ prog.globalEnv).lookup "iswalpha" = none)
    (hce0 : enumConst? prog.tags "iswalpha" = none)
    (hcp0 : prog.fnProtos "iswalpha" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswalpha" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32isalpha" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isalpha (libunistring_c32isalpha_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32isblank`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswblank`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32isblank_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isblank.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isblank.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isblank.retTy rv⌝

theorem libunistring_c32isblank_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32isblank" ++ prog.globalEnv).lookup "iswblank" = none)
    (hce0 : enumConst? prog.tags "iswblank" = none)
    (hcp0 : prog.fnProtos "iswblank" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswblank" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32isblank" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isblank (libunistring_c32isblank_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32iscntrl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswcntrl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32iscntrl_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32iscntrl.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32iscntrl.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32iscntrl.retTy rv⌝

theorem libunistring_c32iscntrl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32iscntrl" ++ prog.globalEnv).lookup "iswcntrl" = none)
    (hce0 : enumConst? prog.tags "iswcntrl" = none)
    (hcp0 : prog.fnProtos "iswcntrl" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswcntrl" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32iscntrl" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32iscntrl (libunistring_c32iscntrl_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32isdigit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswdigit`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32isdigit_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isdigit.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isdigit.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isdigit.retTy rv⌝

theorem libunistring_c32isdigit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32isdigit" ++ prog.globalEnv).lookup "iswdigit" = none)
    (hce0 : enumConst? prog.tags "iswdigit" = none)
    (hcp0 : prog.fnProtos "iswdigit" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswdigit" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32isdigit" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isdigit (libunistring_c32isdigit_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32isgraph`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswgraph`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32isgraph_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isgraph.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isgraph.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isgraph.retTy rv⌝

theorem libunistring_c32isgraph_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32isgraph" ++ prog.globalEnv).lookup "iswgraph" = none)
    (hce0 : enumConst? prog.tags "iswgraph" = none)
    (hcp0 : prog.fnProtos "iswgraph" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswgraph" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32isgraph" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isgraph (libunistring_c32isgraph_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32islower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswlower`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32islower_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32islower.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32islower.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32islower.retTy rv⌝

theorem libunistring_c32islower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32islower" ++ prog.globalEnv).lookup "iswlower" = none)
    (hce0 : enumConst? prog.tags "iswlower" = none)
    (hcp0 : prog.fnProtos "iswlower" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswlower" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32islower" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32islower (libunistring_c32islower_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32isprint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswprint`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32isprint_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isprint.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isprint.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isprint.retTy rv⌝

theorem libunistring_c32isprint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32isprint" ++ prog.globalEnv).lookup "iswprint" = none)
    (hce0 : enumConst? prog.tags "iswprint" = none)
    (hcp0 : prog.fnProtos "iswprint" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswprint" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32isprint" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isprint (libunistring_c32isprint_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32ispunct`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswpunct`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32ispunct_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32ispunct.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32ispunct.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32ispunct.retTy rv⌝

theorem libunistring_c32ispunct_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32ispunct" ++ prog.globalEnv).lookup "iswpunct" = none)
    (hce0 : enumConst? prog.tags "iswpunct" = none)
    (hcp0 : prog.fnProtos "iswpunct" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswpunct" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32ispunct" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32ispunct (libunistring_c32ispunct_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32isspace`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswspace`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32isspace_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isspace.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isspace.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isspace.retTy rv⌝

theorem libunistring_c32isspace_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32isspace" ++ prog.globalEnv).lookup "iswspace" = none)
    (hce0 : enumConst? prog.tags "iswspace" = none)
    (hcp0 : prog.fnProtos "iswspace" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswspace" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32isspace" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isspace (libunistring_c32isspace_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32isupper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswupper`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32isupper_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isupper.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isupper.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isupper.retTy rv⌝

theorem libunistring_c32isupper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32isupper" ++ prog.globalEnv).lookup "iswupper" = none)
    (hce0 : enumConst? prog.tags "iswupper" = none)
    (hcp0 : prog.fnProtos "iswupper" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswupper" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32isupper" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isupper (libunistring_c32isupper_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32isxdigit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `iswxdigit`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32isxdigit_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isxdigit.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isxdigit.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isxdigit.retTy rv⌝

theorem libunistring_c32isxdigit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32isxdigit" ++ prog.globalEnv).lookup "iswxdigit" = none)
    (hce0 : enumConst? prog.tags "iswxdigit" = none)
    (hcp0 : prog.fnProtos "iswxdigit" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "iswxdigit" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32isxdigit" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32isxdigit (libunistring_c32isxdigit_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32tolower`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `towlower`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32tolower_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32tolower.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32tolower.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32tolower.retTy rv⌝

theorem libunistring_c32tolower_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32tolower" ++ prog.globalEnv).lookup "towlower" = none)
    (hce0 : enumConst? prog.tags "towlower" = none)
    (hcp0 : prog.fnProtos "towlower" = some ((PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.typedef "wint_t" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.typedef "wint_t" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.typedef "wint_t" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "towlower" (PCMFnSpec.handed [(.typedef "wint_t" (.int .u32))] false (.typedef "wint_t" (.int .u32)) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32tolower" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32tolower (libunistring_c32tolower_inferred_spec prog.tags P0) := by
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

/-- `libunistring_c32width`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `wcwidth`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def libunistring_c32width_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32width.params.map (·.ty)
  retTy := Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32width.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [ofIntCast IntKind.i32 (if IntKind.u32.signed = true then BitVec.toInt g.1 else (↑(BitVec.toNat g.1) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32width.retTy rv⌝

theorem libunistring_c32width_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "libunistring_c32width" ++ prog.globalEnv).lookup "wcwidth" = none)
    (hce0 : enumConst? prog.tags "wcwidth" = none)
    (hcp0 : prog.fnProtos "wcwidth" = some ((PCMFnSpec.handed [(.typedef "wchar_t" (.int .i32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "wchar_t" (.int .i32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "wchar_t" (.int .i32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "wcwidth" (PCMFnSpec.handed [(.typedef "wchar_t" (.int .i32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "libunistring_c32width" Libunistring.Lib.C32isalnum.sourceTU_fn_libunistring_c32width (libunistring_c32width_inferred_spec prog.tags P0) := by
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

end Libunistring.Proof.Inferred2.LibC32isalnum
