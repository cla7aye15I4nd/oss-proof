import OpenLDAP.Code.libraries.libldap.«ldap_sync.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/ldap_sync.c`: bodies that call functions

`ldap_sync_init_refresh_and_persist`, `ldap_sync_init_refresh_only`, `ldap_sync_initialize`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapLdapSync

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_sync_init_refresh_and_persist`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_sync_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_sync_init_refresh_and_persist_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_init_refresh_and_persist.params.map (·.ty)
  retTy := OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_init_refresh_and_persist.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 3)]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_init_refresh_and_persist.retTy rv⌝

theorem ldap_sync_init_refresh_and_persist_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_sync_init_refresh_and_persist" ++ prog.globalEnv).lookup "ldap_sync_init" = none)
    (hce0 : enumConst? prog.tags "ldap_sync_init" = none)
    (hcp0 : prog.fnProtos "ldap_sync_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_sync_t" (.structTy "ldap_sync_t"))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_sync_t" (.structTy "ldap_sync_t"))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_sync_t" (.structTy "ldap_sync_t"))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_sync_init" (PCMFnSpec.handed [(.ptr (.typedef "ldap_sync_t" (.structTy "ldap_sync_t"))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_sync_init_refresh_and_persist" OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_init_refresh_and_persist (ldap_sync_init_refresh_and_persist_inferred_spec prog.tags P0) := by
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

/-- `ldap_sync_init_refresh_only`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_sync_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_sync_init_refresh_only_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_init_refresh_only.params.map (·.ty)
  retTy := OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_init_refresh_only.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_init_refresh_only.retTy rv⌝

theorem ldap_sync_init_refresh_only_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_sync_init_refresh_only" ++ prog.globalEnv).lookup "ldap_sync_init" = none)
    (hce0 : enumConst? prog.tags "ldap_sync_init" = none)
    (hcp0 : prog.fnProtos "ldap_sync_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_sync_t" (.structTy "ldap_sync_t"))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_sync_t" (.structTy "ldap_sync_t"))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_sync_t" (.structTy "ldap_sync_t"))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_sync_init" (PCMFnSpec.handed [(.ptr (.typedef "ldap_sync_t" (.structTy "ldap_sync_t"))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_sync_init_refresh_only" OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_init_refresh_only (ldap_sync_init_refresh_only_inferred_spec prog.tags P0) := by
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

/-- `ldap_sync_initialize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_sync_initialize_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_initialize.params.map (·.ty)
  retTy := OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_initialize.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.int IntKind.u64 (BitVec.ofNat 64 (sizeofTy tags (CTy.typedef "ldap_sync_t" (CTy.structTy "ldap_sync_t"))))]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_initialize.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.int .i32)

theorem ldap_sync_initialize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_sync_initialize" ++ prog.globalEnv).lookup "memset" = none)
    (hce0 : enumConst? prog.tags "memset" = none)
    (hcp0 : prog.fnProtos "memset" = some ((PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memset" (PCMFnSpec.handed [(.ptr .void), (.int .i32), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "ldap_sync_t") "ls_scope" = some (8, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ldap_sync_t") "ls_timeout" = some (40, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ldap_sync_initialize" OpenLDAP.Libldap.LdapSync.sourceTU_fn_ldap_sync_initialize (ldap_sync_initialize_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapLdapSync
