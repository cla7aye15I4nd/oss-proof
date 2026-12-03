import OpenLDAP.Code.libraries.libldap.«free.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/free.c`: bodies that call functions

`ldap_memalloc`, `ldap_memcalloc`, `ldap_memfree`, `ldap_memrealloc`, `ldap_memvfree`,
`ldap_strdup`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapFree

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_memalloc`: footprint inferred by `pcm_infer_fn`.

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
def ldap_memalloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memalloc.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memalloc.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memalloc.retTy rv⌝

theorem ldap_memalloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_memalloc" ++ prog.globalEnv).lookup "ber_memalloc_x" = none)
    (hce0 : enumConst? prog.tags "ber_memalloc_x" = none)
    (hcp0 : prog.fnProtos "ber_memalloc_x" = some ((PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memalloc_x" (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ldap_memalloc" OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memalloc (ldap_memalloc_inferred_spec prog.tags P0) := by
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

/-- `ldap_memcalloc`: footprint inferred by `pcm_infer_fn`.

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
def ldap_memcalloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memcalloc.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memcalloc.retTy
  ghost := BitVec 64 × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1]⌝ ∗
    P0 g.2.2 [Val.int IntKind.u64 g.1, Val.int IntKind.u64 g.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memcalloc.retTy rv⌝

theorem ldap_memcalloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_memcalloc" ++ prog.globalEnv).lookup "ber_memcalloc_x" = none)
    (hce0 : enumConst? prog.tags "ber_memcalloc_x" = none)
    (hcp0 : prog.fnProtos "ber_memcalloc_x" = some ((PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memcalloc_x" (PCMFnSpec.handed [(.typedef "ber_len_t" (.int .u64)), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ldap_memcalloc" OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memcalloc (ldap_memcalloc_inferred_spec prog.tags P0) := by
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

/-- `ldap_memfree`: footprint inferred by `pcm_infer_fn`.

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
def ldap_memfree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memfree.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memfree.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memfree.retTy rv⌝

theorem ldap_memfree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_memfree" ++ prog.globalEnv).lookup "ber_memfree_x" = none)
    (hce0 : enumConst? prog.tags "ber_memfree_x" = none)
    (hcp0 : prog.fnProtos "ber_memfree_x" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memfree_x" (PCMFnSpec.handed [(.ptr .void), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ldap_memfree" OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memfree (ldap_memfree_inferred_spec prog.tags P0) := by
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

/-- `ldap_memrealloc`: footprint inferred by `pcm_infer_fn`.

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
def ldap_memrealloc_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memrealloc.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memrealloc.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memrealloc.retTy rv⌝

theorem ldap_memrealloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_memrealloc" ++ prog.globalEnv).lookup "ber_memrealloc_x" = none)
    (hce0 : enumConst? prog.tags "ber_memrealloc_x" = none)
    (hcp0 : prog.fnProtos "ber_memrealloc_x" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memrealloc_x" (PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ldap_memrealloc" OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memrealloc (ldap_memrealloc_inferred_spec prog.tags P0) := by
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

/-- `ldap_memvfree`: footprint inferred by `pcm_infer_fn`.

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
def ldap_memvfree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memvfree.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memvfree.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memvfree.retTy rv⌝

theorem ldap_memvfree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_memvfree" ++ prog.globalEnv).lookup "ber_memvfree_x" = none)
    (hce0 : enumConst? prog.tags "ber_memvfree_x" = none)
    (hcp0 : prog.fnProtos "ber_memvfree_x" = some ((PCMFnSpec.handed [(.ptr (.ptr .void)), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr .void)), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr .void)), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memvfree_x" (PCMFnSpec.handed [(.ptr (.ptr .void)), (.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ldap_memvfree" OpenLDAP.Libldap.Free.sourceTU_fn_ldap_memvfree (ldap_memvfree_inferred_spec prog.tags P0) := by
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

/-- `ldap_strdup`: footprint inferred by `pcm_infer_fn`.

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
def ldap_strdup_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_strdup.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Free.sourceTU_fn_ldap_strdup.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Free.sourceTU_fn_ldap_strdup.retTy rv⌝

theorem ldap_strdup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_strdup" ++ prog.globalEnv).lookup "ber_strdup_x" = none)
    (hce0 : enumConst? prog.tags "ber_strdup_x" = none)
    (hcp0 : prog.fnProtos "ber_strdup_x" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr .void)] false (.ptr (.int .i8)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr .void)] false (.ptr (.int .i8)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr .void)] false (.ptr (.int .i8)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_strdup_x" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr .void)] false (.ptr (.int .i8)) P0)) :
    PCMBodyValid prog cfg ext n "ldap_strdup" OpenLDAP.Libldap.Free.sourceTU_fn_ldap_strdup (ldap_strdup_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapFree
