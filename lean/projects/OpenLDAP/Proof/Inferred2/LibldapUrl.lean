import OpenLDAP.Code.libraries.libldap.«url.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/url.c`: bodies that call functions

`ldap_url_parse`, `ldap_url_parselist_ext`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapUrl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_url_parse`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_url_parse_ext`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_url_parse_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Url.sourceTU_fn_ldap_url_parse.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Url.sourceTU_fn_ldap_url_parse.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits     (if IntKind.u32.signed = true then      (BitVec.ofInt IntKind.u32.bits         (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 8).toInt         else (↑(BitVec.ofInt IntKind.u32.bits 8).toNat : Int)) |||        BitVec.ofInt IntKind.u32.bits         (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt         else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int))).toInt     else      (↑(BitVec.ofInt IntKind.u32.bits           (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 8).toInt           else (↑(BitVec.ofInt IntKind.u32.bits 8).toNat : Int)) |||          BitVec.ofInt IntKind.u32.bits           (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1).toInt           else (↑(BitVec.ofInt IntKind.u32.bits 1).toNat : Int))).toNat :       Int)) |||    BitVec.ofInt IntKind.u32.bits     (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 2).toInt     else (↑(BitVec.ofInt IntKind.u32.bits 2).toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Url.sourceTU_fn_ldap_url_parse.retTy rv⌝

theorem ldap_url_parse_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_url_parse" ++ prog.globalEnv).lookup "ldap_url_parse_ext" = none)
    (hce0 : enumConst? prog.tags "ldap_url_parse_ext" = none)
    (hcp0 : prog.fnProtos "ldap_url_parse_ext" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.structTy "ldap_url_desc"))), (.int .u32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.structTy "ldap_url_desc"))), (.int .u32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.structTy "ldap_url_desc"))), (.int .u32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_url_parse_ext" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.structTy "ldap_url_desc"))), (.int .u32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_url_parse" OpenLDAP.Libldap.Url.sourceTU_fn_ldap_url_parse (ldap_url_parse_inferred_spec prog.tags P0) := by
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

/-- `ldap_url_parselist_ext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_url_parselist_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_url_parselist_ext_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Url.sourceTU_fn_ldap_url_parselist_ext.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Url.sourceTU_fn_ldap_url_parselist_ext.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Url.sourceTU_fn_ldap_url_parselist_ext.retTy rv⌝

theorem ldap_url_parselist_ext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_url_parselist_ext" ++ prog.globalEnv).lookup "ldap_url_parselist_int" = none)
    (hce0 : enumConst? prog.tags "ldap_url_parselist_int" = none)
    (hcp0 : prog.fnProtos "ldap_url_parselist_int" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "LDAPURLDesc" (.structTy "ldap_url_desc")))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .u32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "LDAPURLDesc" (.structTy "ldap_url_desc")))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .u32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "LDAPURLDesc" (.structTy "ldap_url_desc")))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .u32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_url_parselist_int" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "LDAPURLDesc" (.structTy "ldap_url_desc")))), (.ptr (.const_ (.int .i8))), (.ptr (.const_ (.int .i8))), (.int .u32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_url_parselist_ext" OpenLDAP.Libldap.Url.sourceTU_fn_ldap_url_parselist_ext (ldap_url_parselist_ext_inferred_spec prog.tags P0) := by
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

end OpenLDAP.Proof.Inferred2.LibldapUrl
