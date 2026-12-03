import OpenLDAP.Code.libraries.liblber.«memory.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/liblber/memory.c`: bodies that call functions

`ber_bvarray_add`, `ber_bvarray_free`, `ber_bvdup`, `ber_bvecadd`, `ber_bvecfree`, `ber_bvfree`,
`ber_bvreplace`, `ber_dupbv`, `ber_mem2bv`, `ber_memalloc`, `ber_memcalloc`, `ber_memfree`,
`ber_memrealloc`, `ber_memvfree`, `ber_str2bv`, `ber_strdup`, `ber_strndup`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`OpenLDAP/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred2.LiblberMemory

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_bvarray_add`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_bvarray_add_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_bvarray_add_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvarray_add.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvarray_add.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvarray_add.retTy rv⌝

theorem ber_bvarray_add_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_bvarray_add" ++ prog.globalEnv).lookup "ber_bvarray_add_x" = none)
    (hce0 : enumConst? prog.tags "ber_bvarray_add_x" = none)
    (hcp0 : prog.fnProtos "ber_bvarray_add_x" = some ((PCMFnSpec.handed [(.ptr (.typedef "BerVarray" (.ptr (.typedef "BerValue" (.structTy "berval"))))), (.ptr (.typedef "BerValue" (.structTy "berval"))), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BerVarray" (.ptr (.typedef "BerValue" (.structTy "berval"))))), (.ptr (.typedef "BerValue" (.structTy "berval"))), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BerVarray" (.ptr (.typedef "BerValue" (.structTy "berval"))))), (.ptr (.typedef "BerValue" (.structTy "berval"))), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_bvarray_add_x" (PCMFnSpec.handed [(.ptr (.typedef "BerVarray" (.ptr (.typedef "BerValue" (.structTy "berval"))))), (.ptr (.typedef "BerValue" (.structTy "berval"))), (.ptr .void)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ber_bvarray_add" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvarray_add (ber_bvarray_add_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_bvarray_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_bvarray_free_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_bvarray_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvarray_free.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvarray_free.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvarray_free.retTy rv⌝

theorem ber_bvarray_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_bvarray_free" ++ prog.globalEnv).lookup "ber_bvarray_free_x" = none)
    (hce0 : enumConst? prog.tags "ber_bvarray_free_x" = none)
    (hcp0 : prog.fnProtos "ber_bvarray_free_x" = some ((PCMFnSpec.handed [(.typedef "BerVarray" (.ptr (.typedef "BerValue" (.structTy "berval")))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "BerVarray" (.ptr (.typedef "BerValue" (.structTy "berval")))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "BerVarray" (.ptr (.typedef "BerValue" (.structTy "berval")))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_bvarray_free_x" (PCMFnSpec.handed [(.typedef "BerVarray" (.ptr (.typedef "BerValue" (.structTy "berval")))), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ber_bvarray_free" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvarray_free (ber_bvarray_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_bvdup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_dupbv_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_bvdup_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvdup.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvdup.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.null, Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvdup.retTy rv⌝

theorem ber_bvdup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_bvdup" ++ prog.globalEnv).lookup "ber_dupbv_x" = none)
    (hce0 : enumConst? prog.tags "ber_dupbv_x" = none)
    (hcp0 : prog.fnProtos "ber_dupbv_x" = some ((PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_dupbv_x" (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0)) :
    PCMBodyValid prog cfg ext n "ber_bvdup" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvdup (ber_bvdup_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_bvecadd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_bvecadd_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_bvecadd_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvecadd.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvecadd.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvecadd.retTy rv⌝

theorem ber_bvecadd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_bvecadd" ++ prog.globalEnv).lookup "ber_bvecadd_x" = none)
    (hce0 : enumConst? prog.tags "ber_bvecadd_x" = none)
    (hcp0 : prog.fnProtos "ber_bvecadd_x" = some ((PCMFnSpec.handed [(.ptr (.ptr (.ptr (.structTy "berval")))), (.ptr (.structTy "berval")), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.ptr (.structTy "berval")))), (.ptr (.structTy "berval")), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.ptr (.structTy "berval")))), (.ptr (.structTy "berval")), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_bvecadd_x" (PCMFnSpec.handed [(.ptr (.ptr (.ptr (.structTy "berval")))), (.ptr (.structTy "berval")), (.ptr .void)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ber_bvecadd" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvecadd (ber_bvecadd_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_bvecfree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_bvecfree_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_bvecfree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvecfree.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvecfree.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvecfree.retTy rv⌝

theorem ber_bvecfree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_bvecfree" ++ prog.globalEnv).lookup "ber_bvecfree_x" = none)
    (hce0 : enumConst? prog.tags "ber_bvecfree_x" = none)
    (hcp0 : prog.fnProtos "ber_bvecfree_x" = some ((PCMFnSpec.handed [(.ptr (.ptr (.structTy "berval"))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "berval"))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.structTy "berval"))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_bvecfree_x" (PCMFnSpec.handed [(.ptr (.ptr (.structTy "berval"))), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ber_bvecfree" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvecfree (ber_bvecfree_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_bvfree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_bvfree_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_bvfree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvfree.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvfree.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvfree.retTy rv⌝

theorem ber_bvfree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_bvfree" ++ prog.globalEnv).lookup "ber_bvfree_x" = none)
    (hce0 : enumConst? prog.tags "ber_bvfree_x" = none)
    (hcp0 : prog.fnProtos "ber_bvfree_x" = some ((PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_bvfree_x" (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ber_bvfree" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvfree (ber_bvfree_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_bvreplace`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_bvreplace_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_bvreplace_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvreplace.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvreplace.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvreplace.retTy rv⌝

theorem ber_bvreplace_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_bvreplace" ++ prog.globalEnv).lookup "ber_bvreplace_x" = none)
    (hce0 : enumConst? prog.tags "ber_bvreplace_x" = none)
    (hcp0 : prog.fnProtos "ber_bvreplace_x" = some ((PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.const_ (.structTy "berval"))), (.ptr .void)] false (.ptr (.structTy "berval")) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.const_ (.structTy "berval"))), (.ptr .void)] false (.ptr (.structTy "berval")) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.const_ (.structTy "berval"))), (.ptr .void)] false (.ptr (.structTy "berval")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_bvreplace_x" (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.const_ (.structTy "berval"))), (.ptr .void)] false (.ptr (.structTy "berval")) P0)) :
    PCMBodyValid prog cfg ext n "ber_bvreplace" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_bvreplace (ber_bvreplace_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_dupbv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_dupbv_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_dupbv_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_dupbv.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_dupbv.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_dupbv.retTy rv⌝

theorem ber_dupbv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_dupbv" ++ prog.globalEnv).lookup "ber_dupbv_x" = none)
    (hce0 : enumConst? prog.tags "ber_dupbv_x" = none)
    (hcp0 : prog.fnProtos "ber_dupbv_x" = some ((PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_dupbv_x" (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0)) :
    PCMBodyValid prog cfg ext n "ber_dupbv" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_dupbv (ber_dupbv_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_mem2bv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_mem2bv_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_mem2bv_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_mem2bv.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_mem2bv.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .i32 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.i32 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_mem2bv.retTy rv⌝

theorem ber_mem2bv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_mem2bv" ++ prog.globalEnv).lookup "ber_mem2bv_x" = none)
    (hce0 : enumConst? prog.tags "ber_mem2bv_x" = none)
    (hcp0 : prog.fnProtos "ber_mem2bv_x" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.int .i32), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.int .i32), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.int .i32), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_mem2bv_x" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.int .i32), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0)) :
    PCMBodyValid prog cfg ext n "ber_mem2bv" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_mem2bv (ber_mem2bv_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_memalloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_memalloc_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_memalloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memalloc.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memalloc.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memalloc.retTy rv⌝

theorem ber_memalloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_memalloc" ++ prog.globalEnv).lookup "ber_memalloc_x" = none)
    (hce0 : enumConst? prog.tags "ber_memalloc_x" = none)
    (hcp0 : prog.fnProtos "ber_memalloc_x" = some ((PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memalloc_x" (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ber_memalloc" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memalloc (ber_memalloc_inferred_spec prog.tags P0) := by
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

/-- `ber_memcalloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_memcalloc_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_memcalloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memcalloc.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memcalloc.retTy
  ghost := BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1]⌝ ∗
    P0 g.2.2 [Val.int IntKind.u64 g.1, Val.int IntKind.u64 g.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memcalloc.retTy rv⌝

theorem ber_memcalloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_memcalloc" ++ prog.globalEnv).lookup "ber_memcalloc_x" = none)
    (hce0 : enumConst? prog.tags "ber_memcalloc_x" = none)
    (hcp0 : prog.fnProtos "ber_memcalloc_x" = some ((PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memcalloc_x" (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ber_memcalloc" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memcalloc (ber_memcalloc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_memfree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_memfree_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_memfree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memfree.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memfree.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memfree.retTy rv⌝

theorem ber_memfree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_memfree" ++ prog.globalEnv).lookup "ber_memfree_x" = none)
    (hce0 : enumConst? prog.tags "ber_memfree_x" = none)
    (hcp0 : prog.fnProtos "ber_memfree_x" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memfree_x" (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ber_memfree" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memfree (ber_memfree_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_memrealloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_memrealloc_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_memrealloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memrealloc.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memrealloc.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memrealloc.retTy rv⌝

theorem ber_memrealloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_memrealloc" ++ prog.globalEnv).lookup "ber_memrealloc_x" = none)
    (hce0 : enumConst? prog.tags "ber_memrealloc_x" = none)
    (hcp0 : prog.fnProtos "ber_memrealloc_x" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memrealloc_x" (PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ber_memrealloc" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memrealloc (ber_memrealloc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_memvfree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_memvfree_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_memvfree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memvfree.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memvfree.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memvfree.retTy rv⌝

theorem ber_memvfree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_memvfree" ++ prog.globalEnv).lookup "ber_memvfree_x" = none)
    (hce0 : enumConst? prog.tags "ber_memvfree_x" = none)
    (hcp0 : prog.fnProtos "ber_memvfree_x" = some ((PCMFnSpec.handed [(.ptr (.ptr .void)), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr .void)), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr .void)), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memvfree_x" (PCMFnSpec.handed [(.ptr (.ptr .void)), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ber_memvfree" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_memvfree (ber_memvfree_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_str2bv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_str2bv_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_str2bv_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_str2bv.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_str2bv.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .i32 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.int IntKind.i32 g.2.2.2.1,  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_str2bv.retTy rv⌝

theorem ber_str2bv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_str2bv" ++ prog.globalEnv).lookup "ber_str2bv_x" = none)
    (hce0 : enumConst? prog.tags "ber_str2bv_x" = none)
    (hcp0 : prog.fnProtos "ber_str2bv_x" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.int .i32), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.int .i32), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.int .i32), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_str2bv_x" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.int .i32), (.ptr (.structTy "berval")), (.ptr .void)] false (.ptr (.structTy "berval")) P0)) :
    PCMBodyValid prog cfg ext n "ber_str2bv" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_str2bv (ber_str2bv_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_strdup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_strdup_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_strdup_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_strdup.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_strdup.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_strdup.retTy rv⌝

theorem ber_strdup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_strdup" ++ prog.globalEnv).lookup "ber_strdup_x" = none)
    (hce0 : enumConst? prog.tags "ber_strdup_x" = none)
    (hcp0 : prog.fnProtos "ber_strdup_x" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr .void)] false (.ptr (.int .i8)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr .void)] false (.ptr (.int .i8)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr .void)] false (.ptr (.int .i8)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_strdup_x" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr .void)] false (.ptr (.int .i8)) P0)) :
    PCMBodyValid prog cfg ext n "ber_strdup" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_strdup (ber_strdup_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_strndup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_strndup_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_strndup_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_strndup.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Memory.sourceTU_fn_ber_strndup.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Memory.sourceTU_fn_ber_strndup.retTy rv⌝

theorem ber_strndup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_strndup" ++ prog.globalEnv).lookup "ber_strndup_x" = none)
    (hce0 : enumConst? prog.tags "ber_strndup_x" = none)
    (hcp0 : prog.fnProtos "ber_strndup_x" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr (.int .i8)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr (.int .i8)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr (.int .i8)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_strndup_x" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr (.int .i8)) P0)) :
    PCMBodyValid prog cfg ext n "ber_strndup" OpenLDAP.Liblber.Memory.sourceTU_fn_ber_strndup (ber_strndup_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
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

end OpenLDAP.Proof.Inferred2.LiblberMemory
