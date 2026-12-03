import OpenLDAP.Code.libraries.libldap.«search.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/search.c`: bodies that call functions

`ldap_bv2escaped_filter_value`, `ldap_search_ext`, `ldap_search_ext_s`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapSearch

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_bv2escaped_filter_value`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_bv2escaped_filter_value_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_bv2escaped_filter_value_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Search.sourceTU_fn_ldap_bv2escaped_filter_value.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Search.sourceTU_fn_ldap_bv2escaped_filter_value.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Search.sourceTU_fn_ldap_bv2escaped_filter_value.retTy rv⌝

theorem ldap_bv2escaped_filter_value_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_bv2escaped_filter_value" ++ prog.globalEnv).lookup "ldap_bv2escaped_filter_value_x" = none)
    (hce0 : enumConst? prog.tags "ldap_bv2escaped_filter_value_x" = none)
    (hcp0 : prog.fnProtos "ldap_bv2escaped_filter_value_x" = some ((PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.int .i32), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.int .i32), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.int .i32), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_bv2escaped_filter_value_x" (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.structTy "berval")), (.int .i32), (.ptr .void)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_bv2escaped_filter_value" OpenLDAP.Libldap.Search.sourceTU_fn_ldap_bv2escaped_filter_value (ldap_bv2escaped_filter_value_inferred_spec prog.tags P0) := by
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

/-- `ldap_search_ext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_pvt_search`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_search_ext_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Search.sourceTU_fn_ldap_search_ext.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Search.sourceTU_fn_ldap_search_ext.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32)   (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits    (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Search.sourceTU_fn_ldap_search_ext.retTy rv⌝

theorem ldap_search_ext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_search_ext" ++ prog.globalEnv).lookup "ldap_pvt_search" = none)
    (hce0 : enumConst? prog.tags "ldap_pvt_search" = none)
    (hcp0 : prog.fnProtos "ldap_pvt_search" = some ((PCMFnSpec.handed [(.ptr (.structTy "ldap")), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.structTy "timeval")), (.int .i32), (.int .i32), (.ptr (.int .i32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ldap")), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.structTy "timeval")), (.int .i32), (.int .i32), (.ptr (.int .i32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ldap")), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.structTy "timeval")), (.int .i32), (.int .i32), (.ptr (.int .i32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_search" (PCMFnSpec.handed [(.ptr (.structTy "ldap")), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.structTy "timeval")), (.int .i32), (.int .i32), (.ptr (.int .i32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_search_ext" OpenLDAP.Libldap.Search.sourceTU_fn_ldap_search_ext (ldap_search_ext_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, _x5, b6, o6, b7, o7, b8, o8, _x9, b10, o10, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6, _hlim7⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6 _hlim7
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
  subst _ha3
  subst _ha4
  subst _ha6
  subst _ha7
  subst _ha8
  subst _ha10
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_search_ext_s`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_pvt_search_s`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_search_ext_s_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Search.sourceTU_fn_ldap_search_ext_s.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Search.sourceTU_fn_ldap_search_ext_s.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32)   (BitVec.ofInt (if IntKind.i32.rank < 3 then IntKind.i32 else IntKind.i32).bits    (-if true = true then (BitVec.ofInt IntKind.i32.bits 1).toInt     else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Search.sourceTU_fn_ldap_search_ext_s.retTy rv⌝

theorem ldap_search_ext_s_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_search_ext_s" ++ prog.globalEnv).lookup "ldap_pvt_search_s" = none)
    (hce0 : enumConst? prog.tags "ldap_pvt_search_s" = none)
    (hcp0 : prog.fnProtos "ldap_pvt_search_s" = some ((PCMFnSpec.handed [(.ptr (.structTy "ldap")), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.structTy "timeval")), (.int .i32), (.int .i32), (.ptr (.ptr (.structTy "ldapmsg")))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "ldap")), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.structTy "timeval")), (.int .i32), (.int .i32), (.ptr (.ptr (.structTy "ldapmsg")))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "ldap")), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.structTy "timeval")), (.int .i32), (.int .i32), (.ptr (.ptr (.structTy "ldapmsg")))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_search_s" (PCMFnSpec.handed [(.ptr (.structTy "ldap")), (.ptr (.const_ (.int .i8))), (.int .i32), (.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8))), (.int .i32), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.ptr (.structTy "ldapcontrol"))), (.ptr (.structTy "timeval")), (.int .i32), (.int .i32), (.ptr (.ptr (.structTy "ldapmsg")))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_search_ext_s" OpenLDAP.Libldap.Search.sourceTU_fn_ldap_search_ext_s (ldap_search_ext_s_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, _x5, b6, o6, b7, o7, b8, o8, _x9, b10, o10, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6, _hlim7⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6 _hlim7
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
  subst _ha3
  subst _ha4
  subst _ha6
  subst _ha7
  subst _ha8
  subst _ha10
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha9 with _ _hb9
  replace _hb9 := _hb9.symm
  subst _hb9
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapSearch
