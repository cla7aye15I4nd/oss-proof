import OpenLDAP.Code.libraries.liblber.«decode.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/liblber/decode.c`: bodies that call functions

`ber_get_boolean`, `ber_get_enum`.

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

namespace OpenLDAP.Proof.Inferred2.LiblberDecode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_get_boolean`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_get_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_get_boolean_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Decode.sourceTU_fn_ber_get_boolean.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Decode.sourceTU_fn_ber_get_boolean.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Decode.sourceTU_fn_ber_get_boolean.retTy rv⌝

theorem ber_get_boolean_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_get_boolean" ++ prog.globalEnv).lookup "ber_get_int" = none)
    (hce0 : enumConst? prog.tags "ber_get_int" = none)
    (hcp0 : prog.fnProtos "ber_get_int" = some ((PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.typedef "ber_int_t" (.int .i32)))] false (.typedef "ber_tag_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.typedef "ber_int_t" (.int .i32)))] false (.typedef "ber_tag_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.typedef "ber_int_t" (.int .i32)))] false (.typedef "ber_tag_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_get_int" (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.typedef "ber_int_t" (.int .i32)))] false (.typedef "ber_tag_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ber_get_boolean" OpenLDAP.Liblber.Decode.sourceTU_fn_ber_get_boolean (ber_get_boolean_inferred_spec prog.tags P0) := by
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

/-- `ber_get_enum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_get_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ber_get_enum_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Decode.sourceTU_fn_ber_get_enum.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Decode.sourceTU_fn_ber_get_enum.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Liblber.Decode.sourceTU_fn_ber_get_enum.retTy rv⌝

theorem ber_get_enum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ber_get_enum" ++ prog.globalEnv).lookup "ber_get_int" = none)
    (hce0 : enumConst? prog.tags "ber_get_int" = none)
    (hcp0 : prog.fnProtos "ber_get_int" = some ((PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.typedef "ber_int_t" (.int .i32)))] false (.typedef "ber_tag_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.typedef "ber_int_t" (.int .i32)))] false (.typedef "ber_tag_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.typedef "ber_int_t" (.int .i32)))] false (.typedef "ber_tag_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_get_int" (PCMFnSpec.handed [(.ptr (.typedef "BerElement" (.structTy "berelement"))), (.ptr (.typedef "ber_int_t" (.int .i32)))] false (.typedef "ber_tag_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ber_get_enum" OpenLDAP.Liblber.Decode.sourceTU_fn_ber_get_enum (ber_get_enum_inferred_spec prog.tags P0) := by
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

end OpenLDAP.Proof.Inferred2.LiblberDecode
