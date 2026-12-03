import Krb5.Code.src.lib.krb5.krb.«preauth2.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/preauth2.c`: bodies that call functions

`get_preauth_time`, `krb5_responder_get_challenge`, `krb5_responder_set_answer`, `set_as_key`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibKrb5KrbPreauth2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_preauth_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_init_creds_current_time`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def get_preauth_time_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_get_preauth_time.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_get_preauth_time.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_get_preauth_time.retTy rv⌝

theorem get_preauth_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "get_preauth_time" ++ prog.globalEnv).lookup "k5_init_creds_current_time" = none)
    (hce0 : enumConst? prog.tags "k5_init_creds_current_time" = none)
    (hcp0 : prog.fnProtos "k5_init_creds_current_time" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_init_creds_context" (.ptr (.structTy "_krb5_init_creds_context"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_init_creds_context" (.ptr (.structTy "_krb5_init_creds_context"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_init_creds_context" (.ptr (.structTy "_krb5_init_creds_context"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_init_creds_current_time" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_init_creds_context" (.ptr (.structTy "_krb5_init_creds_context"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "get_preauth_time" Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_get_preauth_time (get_preauth_time_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha4
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_responder_get_challenge`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_response_items_get_challenge`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_responder_get_challenge_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_krb5_responder_get_challenge.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_krb5_responder_get_challenge.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_krb5_responder_get_challenge.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))) g.2.2.2.2.2.2.2.1

theorem krb5_responder_get_challenge_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_responder_get_challenge" ++ prog.globalEnv).lookup "k5_response_items_get_challenge" = none)
    (hce0 : enumConst? prog.tags "k5_response_items_get_challenge" = none)
    (hcp0 : prog.fnProtos "k5_response_items_get_challenge" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "k5_response_items" (.structTy "k5_response_items_st")))), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "k5_response_items" (.structTy "k5_response_items_st")))), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "k5_response_items" (.structTy "k5_response_items_st")))), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_response_items_get_challenge" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "k5_response_items" (.structTy "k5_response_items_st")))), (.ptr (.const_ (.int .i8)))] false (.ptr (.const_ (.int .i8))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_responder_context_st") "items" = some (0, (.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))))) :
    PCMBodyValid prog cfg ext n "krb5_responder_get_challenge" Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_krb5_responder_get_challenge (krb5_responder_get_challenge_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_responder_set_answer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_response_items_set_answer`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_responder_set_answer_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_krb5_responder_set_answer.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_krb5_responder_set_answer.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_krb5_responder_set_answer.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))) g.2.2.2.2.2.2.2.2.2.1

theorem krb5_responder_set_answer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_responder_set_answer" ++ prog.globalEnv).lookup "k5_response_items_set_answer" = none)
    (hce0 : enumConst? prog.tags "k5_response_items_set_answer" = none)
    (hcp0 : prog.fnProtos "k5_response_items_set_answer" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_response_items_set_answer" (PCMFnSpec.handed [(.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8)))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_responder_context_st") "items" = some (0, (.ptr (.typedef "k5_response_items" (.structTy "k5_response_items_st"))))) :
    PCMBodyValid prog cfg ext n "krb5_responder_set_answer" Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_krb5_responder_set_answer (krb5_responder_set_answer_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_as_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_keyblock_contents`, `krb5_copy_keyblock_contents`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def set_as_key_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_set_as_key.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_set_as_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 440) : Int))] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 440) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_set_as_key.retTy rv⌝

theorem set_as_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "set_as_key" ++ prog.globalEnv).lookup "krb5_free_keyblock_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_keyblock_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_keyblock_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_keyblock_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0))
    (hcl1 : (prog.fnStatics "set_as_key" ++ prog.globalEnv).lookup "krb5_copy_keyblock_contents" = none)
    (hce1 : enumConst? prog.tags "krb5_copy_keyblock_contents" = none)
    (hcp1 : prog.fnProtos "krb5_copy_keyblock_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_copy_keyblock_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "as_key" = some (440, (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))) :
    PCMBodyValid prog cfg ext n "set_as_key" Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_set_as_key (set_as_key_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KrbPreauth2
