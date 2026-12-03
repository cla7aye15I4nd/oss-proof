import Krb5.Code.src.lib.gssapi.generic.«util_token.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/generic/util_token.c`: bodies that call functions

`k5_der_add_value`, `k5_der_value_len`.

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

namespace Krb5.Proof.Inferred2.LibGssapiGenericUtilToken

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_der_add_value`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_der_add_taglen`, `k5_buf_add_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_der_add_value_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.UtilToken.sourceTU_fn_k5_der_add_value.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.UtilToken.sourceTU_fn_k5_der_add_value.retTy
  ghost := BlockId × Nat × BitVec 8 × BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u8 g.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.UtilToken.sourceTU_fn_k5_der_add_value.retTy rv⌝

theorem k5_der_add_value_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_der_add_value" ++ prog.globalEnv).lookup "k5_der_add_taglen" = none)
    (hce0 : enumConst? prog.tags "k5_der_add_taglen" = none)
    (hcp0 : prog.fnProtos "k5_der_add_taglen" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_der_add_taglen" (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "k5_der_add_value" ++ prog.globalEnv).lookup "k5_buf_add_len" = none)
    (hce1 : enumConst? prog.tags "k5_buf_add_len" = none)
    (hcp1 : prog.fnProtos "k5_buf_add_len" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_buf_add_len" (PCMFnSpec.handed [(.ptr (.structTy "k5buf")), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false .void P1)) :
    PCMBodyValid prog cfg ext n "k5_der_add_value" Krb5.LibGssapiGeneric.UtilToken.sourceTU_fn_k5_der_add_value (k5_der_add_value_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_der_value_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_der_len_len`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_der_value_len_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiGeneric.UtilToken.sourceTU_fn_k5_der_value_len.params.map (·.ty)
  retTy := Krb5.LibGssapiGeneric.UtilToken.sourceTU_fn_k5_der_value_len.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiGeneric.UtilToken.sourceTU_fn_k5_der_value_len.retTy rv⌝

theorem k5_der_value_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_der_value_len" ++ prog.globalEnv).lookup "k5_der_len_len" = none)
    (hce0 : enumConst? prog.tags "k5_der_len_len" = none)
    (hcp0 : prog.fnProtos "k5_der_len_len" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_der_len_len" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "k5_der_value_len" Krb5.LibGssapiGeneric.UtilToken.sourceTU_fn_k5_der_value_len (k5_der_value_len_inferred_spec prog.tags P0) := by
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

end Krb5.Proof.Inferred2.LibGssapiGenericUtilToken
