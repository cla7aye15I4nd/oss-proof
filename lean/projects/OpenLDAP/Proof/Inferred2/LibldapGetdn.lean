import OpenLDAP.Code.libraries.libldap.«getdn.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/getdn.c`: bodies that call functions

`ldap_bv2dn`, `ldap_bv2rdn`, `ldap_dn2bv`, `ldap_dnfree`, `ldap_rdn2bv`, `ldap_rdnfree`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapGetdn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_bv2dn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_bv2dn_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_bv2dn_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_bv2dn.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_bv2dn.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_bv2dn.retTy rv⌝

theorem ldap_bv2dn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_bv2dn" ++ prog.globalEnv).lookup "ldap_bv2dn_x" = none)
    (hce0 : enumConst? prog.tags "ldap_bv2dn_x" = none)
    (hcp0 : prog.fnProtos "ldap_bv2dn_x" = some ((PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava")))))))), (.int .u32), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava")))))))), (.int .u32), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava")))))))), (.int .u32), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_bv2dn_x" (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava")))))))), (.int .u32), (.ptr .void)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_bv2dn" OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_bv2dn (ldap_bv2dn_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_bv2rdn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_bv2rdn_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_bv2rdn_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_bv2rdn.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_bv2rdn.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_bv2rdn.retTy rv⌝

theorem ldap_bv2rdn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_bv2rdn" ++ prog.globalEnv).lookup "ldap_bv2rdn_x" = none)
    (hce0 : enumConst? prog.tags "ldap_bv2rdn_x" = none)
    (hcp0 : prog.fnProtos "ldap_bv2rdn_x" = some ((PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava")))))), (.ptr (.ptr (.int .i8))), (.int .u32), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava")))))), (.ptr (.ptr (.int .i8))), (.int .u32), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava")))))), (.ptr (.ptr (.int .i8))), (.int .u32), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_bv2rdn_x" (PCMFnSpec.handed [(.ptr (.structTy "berval")), (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava")))))), (.ptr (.ptr (.int .i8))), (.int .u32), (.ptr .void)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_bv2rdn" OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_bv2rdn (ldap_bv2rdn_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_dn2bv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_dn2bv_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_dn2bv_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_dn2bv.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_dn2bv.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_dn2bv.retTy rv⌝

theorem ldap_dn2bv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_dn2bv" ++ prog.globalEnv).lookup "ldap_dn2bv_x" = none)
    (hce0 : enumConst? prog.tags "ldap_dn2bv_x" = none)
    (hcp0 : prog.fnProtos "ldap_dn2bv_x" = some ((PCMFnSpec.handed [(.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))))), (.ptr (.structTy "berval")), (.int .u32), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))))), (.ptr (.structTy "berval")), (.int .u32), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))))), (.ptr (.structTy "berval")), (.int .u32), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_dn2bv_x" (PCMFnSpec.handed [(.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))))), (.ptr (.structTy "berval")), (.int .u32), (.ptr .void)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_dn2bv" OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_dn2bv (ldap_dn2bv_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_dnfree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_dnfree_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_dnfree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_dnfree.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_dnfree.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_dnfree.retTy rv⌝

theorem ldap_dnfree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_dnfree" ++ prog.globalEnv).lookup "ldap_dnfree_x" = none)
    (hce0 : enumConst? prog.tags "ldap_dnfree_x" = none)
    (hcp0 : prog.fnProtos "ldap_dnfree_x" = some ((PCMFnSpec.handed [(.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_dnfree_x" (PCMFnSpec.handed [(.typedef "LDAPDN" (.ptr (.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))))), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ldap_dnfree" OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_dnfree (ldap_dnfree_inferred_spec prog.tags P0) := by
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

/-- `ldap_rdn2bv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_rdn2bv_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_rdn2bv_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_rdn2bv.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_rdn2bv.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_rdn2bv.retTy rv⌝

theorem ldap_rdn2bv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_rdn2bv" ++ prog.globalEnv).lookup "ldap_rdn2bv_x" = none)
    (hce0 : enumConst? prog.tags "ldap_rdn2bv_x" = none)
    (hcp0 : prog.fnProtos "ldap_rdn2bv_x" = some ((PCMFnSpec.handed [(.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))), (.ptr (.structTy "berval")), (.int .u32), (.ptr .void)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))), (.ptr (.structTy "berval")), (.int .u32), (.ptr .void)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))), (.ptr (.structTy "berval")), (.int .u32), (.ptr .void)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_rdn2bv_x" (PCMFnSpec.handed [(.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))), (.ptr (.structTy "berval")), (.int .u32), (.ptr .void)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_rdn2bv" OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_rdn2bv (ldap_rdn2bv_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_rdnfree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_rdnfree_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_rdnfree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_rdnfree.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_rdnfree.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_rdnfree.retTy rv⌝

theorem ldap_rdnfree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_rdnfree" ++ prog.globalEnv).lookup "ldap_rdnfree_x" = none)
    (hce0 : enumConst? prog.tags "ldap_rdnfree_x" = none)
    (hcp0 : prog.fnProtos "ldap_rdnfree_x" = some ((PCMFnSpec.handed [(.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_rdnfree_x" (PCMFnSpec.handed [(.typedef "LDAPRDN" (.ptr (.ptr (.typedef "LDAPAVA" (.structTy "ldap_ava"))))), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ldap_rdnfree" OpenLDAP.Libldap.Getdn.sourceTU_fn_ldap_rdnfree (ldap_rdnfree_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapGetdn
