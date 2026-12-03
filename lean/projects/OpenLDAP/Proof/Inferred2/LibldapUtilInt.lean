import OpenLDAP.Code.libraries.libldap.«util-int.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `libraries/libldap/util-int.c`: bodies that call functions

`ldap_int_utils_init`, `ldap_pvt_ctime`, `safe_realloc`.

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

namespace OpenLDAP.Proof.Inferred2.LibldapUtilInt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_int_utils_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ldap_pvt_thread_mutex_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_int_utils_init_inferred_spec (tags : TypeEnv) (b0 : BlockId) (b1 : BlockId) (b2 : BlockId) (b3 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.UtilInt.sourceTU_fn_ldap_int_utils_init.params.map (·.ty)
  retTy := OpenLDAP.Libldap.UtilInt.sourceTU_fn_ldap_int_utils_init.retTy
  ghost := BitVec 32 × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsToRW tags b0 0 (.int .i32) (.int .i32 g.1) ∗
    P0 g.2.1 [Val.ptr b1 0] ∗
    P0 g.2.2.1 [Val.ptr b2 0] ∗
    P0 g.2.2.2 [Val.ptr b3 0]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.UtilInt.sourceTU_fn_ldap_int_utils_init.retTy rv⌝

theorem ldap_int_utils_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_int_utils_init" ++ prog.globalEnv).lookup "ldap_pvt_thread_mutex_init" = none)
    (hce0 : enumConst? prog.tags "ldap_pvt_thread_mutex_init" = none)
    (hcp0 : prog.fnProtos "ldap_pvt_thread_mutex_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ldap_pvt_thread_mutex_init" (PCMFnSpec.handed [(.ptr (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0))
    (hgv0 : (prog.fnStatics "ldap_int_utils_init" ++ prog.globalEnv).lookup "done" = some (b0, (.int .i32)))
    (hgv1 : (prog.fnStatics "ldap_int_utils_init" ++ prog.globalEnv).lookup "ldap_int_resolv_mutex" = some (b1, (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv2 : (prog.fnStatics "ldap_int_utils_init" ++ prog.globalEnv).lookup "ldap_int_hostname_mutex" = some (b2, (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv3 : (prog.fnStatics "ldap_int_utils_init" ++ prog.globalEnv).lookup "ldap_int_gettime_mutex" = some (b3, (.typedef "ldap_pvt_thread_mutex_t" (.typedef "ldap_int_thread_mutex_t" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "ldap_int_utils_init" OpenLDAP.Libldap.UtilInt.sourceTU_fn_ldap_int_utils_init (ldap_int_utils_init_inferred_spec prog.tags b0 b1 b2 b3 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨v0, gc0, gc1, gc2⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_ctime`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ctime_r`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ldap_pvt_ctime_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.UtilInt.sourceTU_fn_ldap_pvt_ctime.params.map (·.ty)
  retTy := OpenLDAP.Libldap.UtilInt.sourceTU_fn_ldap_pvt_ctime.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.UtilInt.sourceTU_fn_ldap_pvt_ctime.retTy rv⌝

theorem ldap_pvt_ctime_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ldap_pvt_ctime" ++ prog.globalEnv).lookup "ctime_r" = none)
    (hce0 : enumConst? prog.tags "ctime_r" = none)
    (hcp0 : prog.fnProtos "ctime_r" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "time_t" (.typedef "__time_t" (.int .i64))))), (.ptr (.int .i8))] false (.ptr (.int .i8)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "time_t" (.typedef "__time_t" (.int .i64))))), (.ptr (.int .i8))] false (.ptr (.int .i8)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "time_t" (.typedef "__time_t" (.int .i64))))), (.ptr (.int .i8))] false (.ptr (.int .i8)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ctime_r" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "time_t" (.typedef "__time_t" (.int .i64))))), (.ptr (.int .i8))] false (.ptr (.int .i8)) P0)) :
    PCMBodyValid prog cfg ext n "ldap_pvt_ctime" OpenLDAP.Libldap.UtilInt.sourceTU_fn_ldap_pvt_ctime (ldap_pvt_ctime_inferred_spec prog.tags P0) := by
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

/-- `safe_realloc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ber_memrealloc_x`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_realloc_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.UtilInt.sourceTU_fn_safe_realloc.params.map (·.ty)
  retTy := OpenLDAP.Libldap.UtilInt.sourceTU_fn_safe_realloc.retTy
  ghost := BlockId × Nat × BitVec 32 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.int .i8)) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [g.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.i32.signed = true then g.2.2.1.toInt else (↑g.2.2.1.toNat : Int)), Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.UtilInt.sourceTU_fn_safe_realloc.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.int .i8))

theorem safe_realloc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "safe_realloc" ++ prog.globalEnv).lookup "ber_memrealloc_x" = none)
    (hce0 : enumConst? prog.tags "ber_memrealloc_x" = none)
    (hcp0 : prog.fnProtos "ber_memrealloc_x" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ber_memrealloc_x" (PCMFnSpec.handed [(.ptr .void), (.typedef "ber_len_t" (.int .u64)), (.ptr .void)] false (.ptr .void) P0)) :
    PCMBodyValid prog cfg ext n "safe_realloc" OpenLDAP.Libldap.UtilInt.sourceTU_fn_safe_realloc (safe_realloc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0, gc0⟩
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

end OpenLDAP.Proof.Inferred2.LibldapUtilInt
