import OpenLDAP.Code.libraries.libldap.«thr_posix.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/thr_posix.c`: bodies that call functions

`ldap_int_thread_destroy`, `ldap_int_thread_initialize`, `ldap_pvt_thread_cond_broadcast`,
`ldap_pvt_thread_cond_destroy`, `ldap_pvt_thread_cond_init`, `ldap_pvt_thread_cond_signal`,
`ldap_pvt_thread_cond_wait`, `ldap_pvt_thread_detach`, `ldap_pvt_thread_exit`,
`ldap_pvt_thread_get_concurrency`, `ldap_pvt_thread_join`, `ldap_pvt_thread_key_create`,
`ldap_pvt_thread_key_destroy`, `ldap_pvt_thread_key_getdata`, `ldap_pvt_thread_key_setdata`,
`ldap_pvt_thread_kill`, `ldap_pvt_thread_mutex_destroy`, `ldap_pvt_thread_mutex_init`,
`ldap_pvt_thread_mutex_lock`, `ldap_pvt_thread_mutex_recursive_init`,
`ldap_pvt_thread_mutex_trylock`, `ldap_pvt_thread_mutex_unlock`, `ldap_pvt_thread_rdwr_destroy`,
`ldap_pvt_thread_rdwr_init`, `ldap_pvt_thread_rdwr_rlock`, `ldap_pvt_thread_rdwr_rtrylock`,
`ldap_pvt_thread_rdwr_runlock`, `ldap_pvt_thread_rdwr_wlock`, `ldap_pvt_thread_rdwr_wtrylock`,
`ldap_pvt_thread_rdwr_wunlock`, `ldap_pvt_thread_self`, `ldap_pvt_thread_set_concurrency`,
`ldap_pvt_thread_yield`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapThrPosix

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_int_thread_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_mutexattr_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_int_thread_destroy_inferred_spec (_tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_int_thread_destroy.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_int_thread_destroy.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.ptr b0 0]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_int_thread_destroy.retTy rv⌝

theorem ldap_int_thread_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_int_thread_destroy" ++ prog.globalEnv).lookup "pthread_mutexattr_destroy" = none)
    (hce0 : enumConst? prog.tags "pthread_mutexattr_destroy" = none)
    (hcp0 : prog.fnProtos "pthread_mutexattr_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutexattr_destroy" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))] false (.int .i32) P0))
    (hgv0 : (prog.fnStatics "ldap_int_thread_destroy" ++ prog.globalEnv).lookup "mutex_attr_recursive" = some (b0, (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))) :
    PCMBodyValid prog cfg ext n "ldap_int_thread_destroy" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_int_thread_destroy (ldap_int_thread_destroy_inferred_spec prog.tags b0 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_int_thread_initialize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_mutexattr_init`, `pthread_mutexattr_settype`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_int_thread_initialize_inferred_spec (_tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_int_thread_initialize.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_int_thread_initialize.retTy
  ghost := G0 × G1
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g.1 [Val.ptr b0 0] ∗
    P1 g.2 [Val.ptr b0 0, Val.int IntKind.i32 (BitVec.ofInt 32 1)]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_int_thread_initialize.retTy rv⌝

theorem ldap_int_thread_initialize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_int_thread_initialize" ++ prog.globalEnv).lookup "pthread_mutexattr_init" = none)
    (hce0 : enumConst? prog.tags "pthread_mutexattr_init" = none)
    (hcp0 : prog.fnProtos "pthread_mutexattr_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutexattr_init" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "ldap_int_thread_initialize" ++ prog.globalEnv).lookup "pthread_mutexattr_settype" = none)
    (hce1 : enumConst? prog.tags "pthread_mutexattr_settype" = none)
    (hcp1 : prog.fnProtos "pthread_mutexattr_settype" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))), (.int .i32)] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))), (.int .i32)] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))), (.int .i32)] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutexattr_settype" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))), (.int .i32)] false (.int .i32) P1))
    (hen0 : enumConst? prog.tags "PTHREAD_MUTEX_RECURSIVE" = some 1)
    (hgl0 : (prog.fnStatics "ldap_int_thread_initialize" ++ prog.globalEnv).lookup "PTHREAD_MUTEX_RECURSIVE" = none)
    (hgv0 : (prog.fnStatics "ldap_int_thread_initialize" ++ prog.globalEnv).lookup "mutex_attr_recursive" = some (b0, (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))) :
    PCMBodyValid prog cfg ext n "ldap_int_thread_initialize" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_int_thread_initialize (ldap_int_thread_initialize_inferred_spec prog.tags b0 P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨gc0, gc1⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_cond_broadcast`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_cond_broadcast`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_cond_broadcast_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_broadcast.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_broadcast.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_broadcast.retTy rv⌝

theorem ldap_pvt_thread_cond_broadcast_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_cond_broadcast" ++ prog.globalEnv).lookup "pthread_cond_broadcast" = none)
    (hce0 : enumConst? prog.tags "pthread_cond_broadcast" = none)
    (hcp0 : prog.fnProtos "pthread_cond_broadcast" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_cond_broadcast" (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_cond_broadcast" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_broadcast (ldap_pvt_thread_cond_broadcast_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_cond_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_cond_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_cond_destroy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_destroy.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_destroy.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_destroy.retTy rv⌝

theorem ldap_pvt_thread_cond_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_cond_destroy" ++ prog.globalEnv).lookup "pthread_cond_destroy" = none)
    (hce0 : enumConst? prog.tags "pthread_cond_destroy" = none)
    (hcp0 : prog.fnProtos "pthread_cond_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_cond_destroy" (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_cond_destroy" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_destroy (ldap_pvt_thread_cond_destroy_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_cond_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_cond_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_cond_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_init.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_init.retTy rv⌝

theorem ldap_pvt_thread_cond_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_cond_init" ++ prog.globalEnv).lookup "pthread_cond_init" = none)
    (hce0 : enumConst? prog.tags "pthread_cond_init" = none)
    (hcp0 : prog.fnProtos "pthread_cond_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.const_ (.typedef "pthread_condattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.const_ (.typedef "pthread_condattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.const_ (.typedef "pthread_condattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_cond_init" (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.const_ (.typedef "pthread_condattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_cond_init" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_init (ldap_pvt_thread_cond_init_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_cond_signal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_cond_signal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_cond_signal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_signal.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_signal.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_signal.retTy rv⌝

theorem ldap_pvt_thread_cond_signal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_cond_signal" ++ prog.globalEnv).lookup "pthread_cond_signal" = none)
    (hce0 : enumConst? prog.tags "pthread_cond_signal" = none)
    (hcp0 : prog.fnProtos "pthread_cond_signal" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_cond_signal" (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_cond_signal" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_signal (ldap_pvt_thread_cond_signal_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_cond_wait`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_cond_wait`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_cond_wait_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_wait.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_wait.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_wait.retTy rv⌝

theorem ldap_pvt_thread_cond_wait_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_cond_wait" ++ prog.globalEnv).lookup "pthread_cond_wait" = none)
    (hce0 : enumConst? prog.tags "pthread_cond_wait" = none)
    (hcp0 : prog.fnProtos "pthread_cond_wait" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_cond_wait" (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_cond_wait" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_cond_wait (ldap_pvt_thread_cond_wait_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_detach`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_detach`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_detach_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_detach.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_detach.retTy
  ghost := BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u64 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_detach.retTy rv⌝

theorem ldap_pvt_thread_detach_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_detach" ++ prog.globalEnv).lookup "pthread_detach" = none)
    (hce0 : enumConst? prog.tags "pthread_detach" = none)
    (hcp0 : prog.fnProtos "pthread_detach" = some ((PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_detach" (PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_detach" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_detach (ldap_pvt_thread_detach_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_exit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_exit`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_exit_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_exit.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_exit.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_exit.retTy rv⌝

theorem ldap_pvt_thread_exit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_exit" ++ prog.globalEnv).lookup "pthread_exit" = none)
    (hce0 : enumConst? prog.tags "pthread_exit" = none)
    (hcp0 : prog.fnProtos "pthread_exit" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_exit" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_exit" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_exit (ldap_pvt_thread_exit_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_get_concurrency`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_getconcurrency`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_get_concurrency_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_get_concurrency.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_get_concurrency.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g []
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_get_concurrency.retTy rv⌝

theorem ldap_pvt_thread_get_concurrency_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_get_concurrency" ++ prog.globalEnv).lookup "pthread_getconcurrency" = none)
    (hce0 : enumConst? prog.tags "pthread_getconcurrency" = none)
    (hcp0 : prog.fnProtos "pthread_getconcurrency" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_getconcurrency" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_get_concurrency" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_get_concurrency (ldap_pvt_thread_get_concurrency_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_join`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_join`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_join_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_join.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_join.retTy
  ghost := BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.int IntKind.u64 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_join.retTy rv⌝

theorem ldap_pvt_thread_join_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_join" ++ prog.globalEnv).lookup "pthread_join" = none)
    (hce0 : enumConst? prog.tags "pthread_join" = none)
    (hcp0 : prog.fnProtos "pthread_join" = some ((PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64)), (.ptr (.ptr .void))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64)), (.ptr (.ptr .void))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64)), (.ptr (.ptr .void))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_join" (PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64)), (.ptr (.ptr .void))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_join" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_join (ldap_pvt_thread_join_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_key_create`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_key_create`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_key_create_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_create.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_create.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_create.retTy rv⌝

theorem ldap_pvt_thread_key_create_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_key_create" ++ prog.globalEnv).lookup "pthread_key_create" = none)
    (hce0 : enumConst? prog.tags "pthread_key_create" = none)
    (hcp0 : prog.fnProtos "pthread_key_create" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_key_t" (.int .u32))), (.fnPtr .void [(.ptr .void)] false)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_key_t" (.int .u32))), (.fnPtr .void [(.ptr .void)] false)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_key_t" (.int .u32))), (.fnPtr .void [(.ptr .void)] false)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_key_create" (PCMFnSpec.handed [(.ptr (.typedef "pthread_key_t" (.int .u32))), (.fnPtr .void [(.ptr .void)] false)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_key_create" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_create (ldap_pvt_thread_key_create_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_key_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_key_delete`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_key_destroy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_destroy.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_destroy.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_destroy.retTy rv⌝

theorem ldap_pvt_thread_key_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_key_destroy" ++ prog.globalEnv).lookup "pthread_key_delete" = none)
    (hce0 : enumConst? prog.tags "pthread_key_delete" = none)
    (hcp0 : prog.fnProtos "pthread_key_delete" = some ((PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_key_delete" (PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_key_destroy" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_destroy (ldap_pvt_thread_key_destroy_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_key_getdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_getspecific`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_pvt_thread_key_getdata_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_getdata.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_getdata.retTy
  ghost := BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.1 (g.2.2.1 + 0) (.ptr .void) ∗
    P0 g.2.2.2 [Val.int IntKind.u32 g.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_getdata.retTy rv⌝ ∗
    PointsToAny tags g.2.1 (g.2.2.1 + 0) (.ptr .void)

theorem ldap_pvt_thread_key_getdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_key_getdata" ++ prog.globalEnv).lookup "pthread_getspecific" = none)
    (hce0 : enumConst? prog.tags "pthread_getspecific" = none)
    (hcp0 : prog.fnProtos "pthread_getspecific" = some ((PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_getspecific" (PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32))] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_key_getdata" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_getdata (ldap_pvt_thread_key_getdata_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_key_setdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_setspecific`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_key_setdata_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_setdata.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_setdata.retTy
  ghost := BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.int IntKind.u32 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_setdata.retTy rv⌝

theorem ldap_pvt_thread_key_setdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_key_setdata" ++ prog.globalEnv).lookup "pthread_setspecific" = none)
    (hce0 : enumConst? prog.tags "pthread_setspecific" = none)
    (hcp0 : prog.fnProtos "pthread_setspecific" = some ((PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32)), (.ptr (.const_ .void))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32)), (.ptr (.const_ .void))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32)), (.ptr (.const_ .void))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_setspecific" (PCMFnSpec.handed [(.typedef "pthread_key_t" (.int .u32)), (.ptr (.const_ .void))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_key_setdata" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_key_setdata (ldap_pvt_thread_key_setdata_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_kill`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_kill`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_kill_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_kill.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_kill.retTy
  ghost := BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .i32 g.2.1]⌝ ∗
    P0 g.2.2 [Val.int IntKind.u64 g.1, Val.int IntKind.i32 g.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_kill.retTy rv⌝

theorem ldap_pvt_thread_kill_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_kill" ++ prog.globalEnv).lookup "pthread_kill" = none)
    (hce0 : enumConst? prog.tags "pthread_kill" = none)
    (hcp0 : prog.fnProtos "pthread_kill" = some ((PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64)), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64)), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64)), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_kill" (PCMFnSpec.handed [(.typedef "pthread_t" (.int .u64)), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_kill" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_kill (ldap_pvt_thread_kill_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_mutex_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_mutex_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_mutex_destroy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_destroy.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_destroy.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_destroy.retTy rv⌝

theorem ldap_pvt_thread_mutex_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_mutex_destroy" ++ prog.globalEnv).lookup "pthread_mutex_destroy" = none)
    (hce0 : enumConst? prog.tags "pthread_mutex_destroy" = none)
    (hcp0 : prog.fnProtos "pthread_mutex_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutex_destroy" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_mutex_destroy" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_destroy (ldap_pvt_thread_mutex_destroy_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_mutex_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_mutex_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_mutex_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_init.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_init.retTy rv⌝

theorem ldap_pvt_thread_mutex_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_mutex_init" ++ prog.globalEnv).lookup "pthread_mutex_init" = none)
    (hce0 : enumConst? prog.tags "pthread_mutex_init" = none)
    (hcp0 : prog.fnProtos "pthread_mutex_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutex_init" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_mutex_init" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_init (ldap_pvt_thread_mutex_init_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_mutex_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_mutex_lock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_mutex_lock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_lock.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_lock.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_lock.retTy rv⌝

theorem ldap_pvt_thread_mutex_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_mutex_lock" ++ prog.globalEnv).lookup "pthread_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "pthread_mutex_lock" = none)
    (hcp0 : prog.fnProtos "pthread_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_mutex_lock" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_lock (ldap_pvt_thread_mutex_lock_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_mutex_recursive_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_mutex_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_mutex_recursive_init_inferred_spec (_tags : TypeEnv) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_recursive_init.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_recursive_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b1 0]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_recursive_init.retTy rv⌝

theorem ldap_pvt_thread_mutex_recursive_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_mutex_recursive_init" ++ prog.globalEnv).lookup "pthread_mutex_init" = none)
    (hce0 : enumConst? prog.tags "pthread_mutex_init" = none)
    (hcp0 : prog.fnProtos "pthread_mutex_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutex_init" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))]))))] false (.int .i32) P0))
    (hgv1 : (prog.fnStatics "ldap_pvt_thread_mutex_recursive_init" ++ prog.globalEnv).lookup "mutex_attr_recursive" = some (b1, (.typedef "pthread_mutexattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 4))), ("__align", (.int .i32))])))) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_mutex_recursive_init" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_recursive_init (ldap_pvt_thread_mutex_recursive_init_inferred_spec prog.tags b1 P0) := by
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

/-- `ldap_pvt_thread_mutex_trylock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_mutex_trylock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_mutex_trylock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_trylock.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_trylock.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_trylock.retTy rv⌝

theorem ldap_pvt_thread_mutex_trylock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_mutex_trylock" ++ prog.globalEnv).lookup "pthread_mutex_trylock" = none)
    (hce0 : enumConst? prog.tags "pthread_mutex_trylock" = none)
    (hcp0 : prog.fnProtos "pthread_mutex_trylock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutex_trylock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_mutex_trylock" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_trylock (ldap_pvt_thread_mutex_trylock_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_mutex_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_mutex_unlock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_unlock.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_unlock.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_unlock.retTy rv⌝

theorem ldap_pvt_thread_mutex_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_mutex_unlock" ++ prog.globalEnv).lookup "pthread_mutex_unlock" = none)
    (hce0 : enumConst? prog.tags "pthread_mutex_unlock" = none)
    (hcp0 : prog.fnProtos "pthread_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_mutex_unlock" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_mutex_unlock (ldap_pvt_thread_mutex_unlock_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_rdwr_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_rwlock_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_rdwr_destroy_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_destroy.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_destroy.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_destroy.retTy rv⌝

theorem ldap_pvt_thread_rdwr_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_rdwr_destroy" ++ prog.globalEnv).lookup "pthread_rwlock_destroy" = none)
    (hce0 : enumConst? prog.tags "pthread_rwlock_destroy" = none)
    (hcp0 : prog.fnProtos "pthread_rwlock_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_rwlock_destroy" (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_rdwr_destroy" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_destroy (ldap_pvt_thread_rdwr_destroy_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_rdwr_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_rwlock_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_rdwr_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_init.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_init.retTy rv⌝

theorem ldap_pvt_thread_rdwr_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_rdwr_init" ++ prog.globalEnv).lookup "pthread_rwlock_init" = none)
    (hce0 : enumConst? prog.tags "pthread_rwlock_init" = none)
    (hcp0 : prog.fnProtos "pthread_rwlock_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_rwlockattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 8))), ("__align", (.int .i64))]))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_rwlockattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 8))), ("__align", (.int .i64))]))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_rwlockattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 8))), ("__align", (.int .i64))]))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_rwlock_init" (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))]))), (.ptr (.const_ (.typedef "pthread_rwlockattr_t" (.anonUnion [("__size", (.array (.int .i8) (some 8))), ("__align", (.int .i64))]))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_rdwr_init" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_init (ldap_pvt_thread_rdwr_init_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_rdwr_rlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_rwlock_rdlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_rdwr_rlock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_rlock.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_rlock.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_rlock.retTy rv⌝

theorem ldap_pvt_thread_rdwr_rlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_rdwr_rlock" ++ prog.globalEnv).lookup "pthread_rwlock_rdlock" = none)
    (hce0 : enumConst? prog.tags "pthread_rwlock_rdlock" = none)
    (hcp0 : prog.fnProtos "pthread_rwlock_rdlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_rwlock_rdlock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_rdwr_rlock" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_rlock (ldap_pvt_thread_rdwr_rlock_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_rdwr_rtrylock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_rwlock_tryrdlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_rdwr_rtrylock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_rtrylock.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_rtrylock.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_rtrylock.retTy rv⌝

theorem ldap_pvt_thread_rdwr_rtrylock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_rdwr_rtrylock" ++ prog.globalEnv).lookup "pthread_rwlock_tryrdlock" = none)
    (hce0 : enumConst? prog.tags "pthread_rwlock_tryrdlock" = none)
    (hcp0 : prog.fnProtos "pthread_rwlock_tryrdlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_rwlock_tryrdlock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_rdwr_rtrylock" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_rtrylock (ldap_pvt_thread_rdwr_rtrylock_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_rdwr_runlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_rwlock_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_rdwr_runlock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_runlock.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_runlock.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_runlock.retTy rv⌝

theorem ldap_pvt_thread_rdwr_runlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_rdwr_runlock" ++ prog.globalEnv).lookup "pthread_rwlock_unlock" = none)
    (hce0 : enumConst? prog.tags "pthread_rwlock_unlock" = none)
    (hcp0 : prog.fnProtos "pthread_rwlock_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_rwlock_unlock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_rdwr_runlock" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_runlock (ldap_pvt_thread_rdwr_runlock_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_rdwr_wlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_rwlock_wrlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_rdwr_wlock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wlock.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wlock.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wlock.retTy rv⌝

theorem ldap_pvt_thread_rdwr_wlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_rdwr_wlock" ++ prog.globalEnv).lookup "pthread_rwlock_wrlock" = none)
    (hce0 : enumConst? prog.tags "pthread_rwlock_wrlock" = none)
    (hcp0 : prog.fnProtos "pthread_rwlock_wrlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_rwlock_wrlock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_rdwr_wlock" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wlock (ldap_pvt_thread_rdwr_wlock_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_rdwr_wtrylock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_rwlock_trywrlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_rdwr_wtrylock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wtrylock.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wtrylock.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wtrylock.retTy rv⌝

theorem ldap_pvt_thread_rdwr_wtrylock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_rdwr_wtrylock" ++ prog.globalEnv).lookup "pthread_rwlock_trywrlock" = none)
    (hce0 : enumConst? prog.tags "pthread_rwlock_trywrlock" = none)
    (hcp0 : prog.fnProtos "pthread_rwlock_trywrlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_rwlock_trywrlock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_rdwr_wtrylock" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wtrylock (ldap_pvt_thread_rdwr_wtrylock_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_rdwr_wunlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_rwlock_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_rdwr_wunlock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wunlock.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wunlock.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wunlock.retTy rv⌝

theorem ldap_pvt_thread_rdwr_wunlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_rdwr_wunlock" ++ prog.globalEnv).lookup "pthread_rwlock_unlock" = none)
    (hce0 : enumConst? prog.tags "pthread_rwlock_unlock" = none)
    (hcp0 : prog.fnProtos "pthread_rwlock_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_rwlock_unlock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_rwlock_t" (.anonUnion [("__data", (.structTy "__pthread_rwlock_arch_t")), ("__size", (.array (.int .i8) (some 56))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_rdwr_wunlock" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_rdwr_wunlock (ldap_pvt_thread_rdwr_wunlock_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_self`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_self`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_self_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_self.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_self.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g []
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_self.retTy rv⌝

theorem ldap_pvt_thread_self_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_self" ++ prog.globalEnv).lookup "pthread_self" = none)
    (hce0 : enumConst? prog.tags "pthread_self" = none)
    (hcp0 : prog.fnProtos "pthread_self" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "pthread_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "pthread_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "pthread_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_self" (PCMFnSpec.handed ([] : List CTy) false (.typedef "pthread_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_self" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_self (ldap_pvt_thread_self_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_set_concurrency`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_setconcurrency`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_set_concurrency_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_set_concurrency.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_set_concurrency.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1]⌝ ∗
    P0 g.2 [Val.int IntKind.i32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_set_concurrency.retTy rv⌝

theorem ldap_pvt_thread_set_concurrency_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_set_concurrency" ++ prog.globalEnv).lookup "pthread_setconcurrency" = none)
    (hce0 : enumConst? prog.tags "pthread_setconcurrency" = none)
    (hcp0 : prog.fnProtos "pthread_setconcurrency" = some ((PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_setconcurrency" (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_set_concurrency" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_set_concurrency (ldap_pvt_thread_set_concurrency_inferred_spec prog.tags P0) := by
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

/-- `ldap_pvt_thread_yield`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `sched_yield`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_thread_yield_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_yield.params.map (·.ty)
  retTy := OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_yield.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g []
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_yield.retTy rv⌝

theorem ldap_pvt_thread_yield_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_thread_yield" ++ prog.globalEnv).lookup "sched_yield" = none)
    (hce0 : enumConst? prog.tags "sched_yield" = none)
    (hcp0 : prog.fnProtos "sched_yield" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "sched_yield" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_yield" OpenLDAP.Libldap.ThrPosix.sourceTU_fn_ldap_pvt_thread_yield (ldap_pvt_thread_yield_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

end OpenLDAP.Proof.Inferred2.LibldapThrPosix
