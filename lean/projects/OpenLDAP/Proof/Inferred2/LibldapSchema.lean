import OpenLDAP.Code.libraries.libldap.«schema.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/schema.c`: bodies that call functions

`print_literal`, `print_numericoid`, `print_woid`, `safe_string_free`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapSchema

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `print_literal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `append_to_safe_string`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def print_literal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Schema.sourceTU_fn_print_literal.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Schema.sourceTU_fn_print_literal.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Schema.sourceTU_fn_print_literal.retTy rv⌝

theorem print_literal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "print_literal" ++ prog.globalEnv).lookup "append_to_safe_string" = none)
    (hce0 : enumConst? prog.tags "append_to_safe_string" = none)
    (hcp0 : prog.fnProtos "append_to_safe_string" = some ((PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "append_to_safe_string" (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "print_literal" OpenLDAP.Libldap.Schema.sourceTU_fn_print_literal (print_literal_inferred_spec prog.tags P0) := by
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

/-- `print_numericoid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `append_to_safe_string`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def print_numericoid_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Schema.sourceTU_fn_print_numericoid.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Schema.sourceTU_fn_print_numericoid.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Schema.sourceTU_fn_print_numericoid.retTy rv⌝

theorem print_numericoid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "print_numericoid" ++ prog.globalEnv).lookup "append_to_safe_string" = none)
    (hce0 : enumConst? prog.tags "append_to_safe_string" = none)
    (hcp0 : prog.fnProtos "append_to_safe_string" = some ((PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "append_to_safe_string" (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "print_numericoid" OpenLDAP.Libldap.Schema.sourceTU_fn_print_numericoid (print_numericoid_inferred_spec prog.tags P0) := by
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

/-- `print_woid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `print_whsp`, `append_to_safe_string`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def print_woid_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Schema.sourceTU_fn_print_woid.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Schema.sourceTU_fn_print_woid.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Schema.sourceTU_fn_print_woid.retTy rv⌝

theorem print_woid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "print_woid" ++ prog.globalEnv).lookup "print_whsp" = none)
    (hce0 : enumConst? prog.tags "print_whsp" = none)
    (hcp0 : prog.fnProtos "print_whsp" = some ((PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "print_whsp" (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string")))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "print_woid" ++ prog.globalEnv).lookup "append_to_safe_string" = none)
    (hce1 : enumConst? prog.tags "append_to_safe_string" = none)
    (hcp1 : prog.fnProtos "append_to_safe_string" = some ((PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "append_to_safe_string" (PCMFnSpec.handed [(.ptr (.typedef "safe_string" (.structTy "safe_string"))), (.ptr (.int .i8))] false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "print_woid" OpenLDAP.Libldap.Schema.sourceTU_fn_print_woid (print_woid_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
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

/-- `safe_string_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_memfree_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_string_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Schema.sourceTU_fn_safe_string_free.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Schema.sourceTU_fn_safe_string_free.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [g.2.2.2.1, Val.null] ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Schema.sourceTU_fn_safe_string_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1

theorem safe_string_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "safe_string_free" ++ prog.globalEnv).lookup "ber_memfree_x" = none)
    (hce0 : enumConst? prog.tags "ber_memfree_x" = none)
    (hcp0 : prog.fnProtos "ber_memfree_x" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memfree_x" (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "safe_string") "val" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "safe_string_free" OpenLDAP.Libldap.Schema.sourceTU_fn_safe_string_free (safe_string_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapSchema
