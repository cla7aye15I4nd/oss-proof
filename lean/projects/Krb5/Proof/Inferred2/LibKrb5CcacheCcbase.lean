import Krb5.Code.src.lib.krb5.ccache.«ccbase.c»
import Krb5.Proof.Inferred.LibApputilsNetServer
import Krb5.Proof.Inferred.LibKrb5CcacheCcbase
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/ccache/ccbase.c`: bodies that call functions

`k5_cc_mutex_finish_init`, `k5_cc_mutex_force_unlock`, `k5_cc_mutex_init`, `k5_cc_mutex_lock`,
`k5_cc_mutex_unlock`, `k5_cccol_lock`, `k5_cccol_unlock`, `krb5int_cc_initialize`,
`krb5int_cc_typecursor_free`.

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

namespace Krb5.Proof.Inferred2.LibKrb5CcacheCcbase

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_cc_mutex_finish_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_mutex_finish_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_cc_mutex_finish_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_finish_init.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_finish_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 40) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) ∗
    PointsToAny tags g.1 (g.2 + 48) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_finish_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 40) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) ∗
    PointsToAny tags g.1 (g.2 + 48) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))

theorem k5_cc_mutex_finish_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "k5_cc_mutex_finish_init" ++ prog.globalEnv).lookup "k5_mutex_finish_init" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_finish_init" = none)
    (hcp0 : prog.fnProtos "k5_mutex_finish_init" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_finish_init" (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "lock" = some (0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "owner" = some (40, (.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "refcount" = some (48, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "k5_cc_mutex_finish_init" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_finish_init (k5_cc_mutex_finish_init_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_cc_mutex_force_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_cc_mutex_force_unlock_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_force_unlock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_force_unlock.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 40) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) ∗
    PointsToAny tags g.1 (g.2 + 48) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_force_unlock.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 40) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) ∗
    PointsToAny tags g.1 (g.2 + 48) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))

theorem k5_cc_mutex_force_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "refcount" = some (48, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "owner" = some (40, (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))) :
    PCMBodyValid prog cfg ext n "k5_cc_mutex_force_unlock" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_force_unlock (k5_cc_mutex_force_unlock_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_cc_mutex_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_mutex_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_cc_mutex_init_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_init.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_init.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))

theorem k5_cc_mutex_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_cc_mutex_init" ++ prog.globalEnv).lookup "k5_mutex_init" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_init" = none)
    (hcp0 : prog.fnProtos "k5_mutex_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_init" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "lock" = some (0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "owner" = some (40, (.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "refcount" = some (48, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "k5_cc_mutex_init" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_init (k5_cc_mutex_init_inferred_spec prog.tags P0) := by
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

/-- `k5_cc_mutex_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
No specification is known here for `k5_mutex_lock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_cc_mutex_lock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_lock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_lock.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.2.2.2.1.toInt + 1 ∧ g.2.2.2.2.2.1.toInt + 1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 40) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) g.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 48) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_lock.retTy rv⌝

theorem k5_cc_mutex_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_cc_mutex_lock" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "owner" = some (40, (.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "refcount" = some (48, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "lock" = some (0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "k5_cc_mutex_lock" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_lock (k5_cc_mutex_lock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_cc_mutex_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_cc_mutex_unlock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_unlock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_unlock.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 40) (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))) g.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 48) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_unlock.retTy rv⌝

theorem k5_cc_mutex_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_cc_mutex_unlock" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp0 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "owner" = some (40, (.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "refcount" = some (48, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "lock" = some (0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "k5_cc_mutex_unlock" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cc_mutex_unlock (k5_cc_mutex_unlock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, v1, gc0⟩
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

/-- `k5_cccol_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_cc_mutex_lock`, `k5_mutex_lock`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_cccol_lock_inferred_spec (_tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) (b3 : BlockId) (b4 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cccol_lock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cccol_lock.retTy
  ghost := BlockId × Nat × G0 × G1 × G0 × G0 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b1 0] ∗
    P1 g.2.2.2.1 [Val.ptr b2 0] ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b3 0] ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b4 0] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr b2 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cccol_lock.retTy rv⌝

theorem k5_cccol_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_cccol_lock" ++ prog.globalEnv).lookup "k5_cc_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_cc_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_cc_mutex_lock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_lock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0))
    (hcl1 : (prog.fnStatics "k5_cccol_lock" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp1 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1))
    (hcl2 : (prog.fnStatics "k5_cccol_lock" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2))
    (hgv1 : (prog.fnStatics "k5_cccol_lock" ++ prog.globalEnv).lookup "cccol_lock" = some (b1, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex"))))
    (hgv2 : (prog.fnStatics "k5_cccol_lock" ++ prog.globalEnv).lookup "cc_typelist_lock" = some (b2, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv3 : (prog.fnStatics "k5_cccol_lock" ++ prog.globalEnv).lookup "krb5int_cc_file_mutex" = some (b3, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex"))))
    (hgv4 : (prog.fnStatics "k5_cccol_lock" ++ prog.globalEnv).lookup "krb5int_mcc_mutex" = some (b4, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))) :
    PCMBodyValid prog cfg ext n "k5_cccol_lock" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cccol_lock (k5_cccol_lock_inferred_spec prog.tags b1 b2 b3 b4 P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1, gc2, gc3, gc4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_cccol_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_cc_mutex_assert_locked`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `k5_mutex_lock`, `k5_cc_mutex_unlock`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_cccol_unlock_inferred_spec (_tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) (b3 : BlockId) (b4 : BlockId) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cccol_unlock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cccol_unlock.retTy
  ghost := BlockId × Nat × G1 × G2 × G2 × G3 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P1 g.2.2.1 [Val.ptr b2 0] ∗
    P2 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b3 0] ∗
    P2 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b4 0] ∗
    P3 g.2.2.2.2.2.1 [Val.ptr b2 0] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b1 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cccol_unlock.retTy rv⌝

theorem k5_cccol_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {b4 : BlockId} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_cccol_unlock" ++ prog.globalEnv).lookup "k5_cc_mutex_assert_locked" = none)
    (hce0 : enumConst? prog.tags "k5_cc_mutex_assert_locked" = none)
    (hcp0 : prog.fnProtos "k5_cc_mutex_assert_locked" = some ((Krb5.Proof.Inferred.LibKrb5CcacheCcbase.k5_cc_mutex_assert_locked_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibKrb5CcacheCcbase.k5_cc_mutex_assert_locked_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibKrb5CcacheCcbase.k5_cc_mutex_assert_locked_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_assert_locked" (Krb5.Proof.Inferred.LibKrb5CcacheCcbase.k5_cc_mutex_assert_locked_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "k5_cccol_unlock" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp1 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1))
    (hcl2 : (prog.fnStatics "k5_cccol_unlock" ++ prog.globalEnv).lookup "k5_cc_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_cc_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_cc_mutex_unlock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_unlock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P2))
    (hcl3 : (prog.fnStatics "k5_cccol_unlock" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce3 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp3 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3))
    (hgv1 : (prog.fnStatics "k5_cccol_unlock" ++ prog.globalEnv).lookup "cccol_lock" = some (b1, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex"))))
    (hgv2 : (prog.fnStatics "k5_cccol_unlock" ++ prog.globalEnv).lookup "cc_typelist_lock" = some (b2, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv3 : (prog.fnStatics "k5_cccol_unlock" ++ prog.globalEnv).lookup "krb5int_mcc_mutex" = some (b3, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex"))))
    (hgv4 : (prog.fnStatics "k5_cccol_unlock" ++ prog.globalEnv).lookup "krb5int_cc_file_mutex" = some (b4, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))) :
    PCMBodyValid prog cfg ext n "k5_cccol_unlock" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_k5_cccol_unlock (k5_cccol_unlock_inferred_spec prog.tags b1 b2 b3 b4 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0, gc1, gc2, gc3, gc4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_cc_initialize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_mutex_finish_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `k5_cc_mutex_finish_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_cc_initialize_inferred_spec (_tags : TypeEnv) (b0 : BlockId) (b1 : BlockId) (_b2 : BlockId) (b3 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_krb5int_cc_initialize.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_krb5int_cc_initialize.retTy
  ghost := G0 × G0 × G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g.1 [Val.ptr b0 0] ∗
    P0 g.2.1 [Val.ptr b1 0] ∗
    P0 g.2.2 [Val.ptr b3 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_krb5int_cc_initialize.retTy rv⌝

theorem krb5int_cc_initialize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {b1 : BlockId} {b2 : BlockId} {b3 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_cc_initialize" ++ prog.globalEnv).lookup "k5_cc_mutex_finish_init" = none)
    (hce0 : enumConst? prog.tags "k5_cc_mutex_finish_init" = none)
    (hcp0 : prog.fnProtos "k5_cc_mutex_finish_init" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_finish_init" (PCMFnSpec.handed [(.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hcl1 : (prog.fnStatics "krb5int_cc_initialize" ++ prog.globalEnv).lookup "k5_mutex_finish_init" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_finish_init" = none)
    (hcp1 : prog.fnProtos "k5_mutex_finish_init" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_finish_init" (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags))
    (hgv0 : (prog.fnStatics "krb5int_cc_initialize" ++ prog.globalEnv).lookup "cccol_lock" = some (b0, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex"))))
    (hgv1 : (prog.fnStatics "krb5int_cc_initialize" ++ prog.globalEnv).lookup "krb5int_mcc_mutex" = some (b1, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex"))))
    (hgv2 : (prog.fnStatics "krb5int_cc_initialize" ++ prog.globalEnv).lookup "cc_typelist_lock" = some (b2, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv3 : (prog.fnStatics "krb5int_cc_initialize" ++ prog.globalEnv).lookup "krb5int_cc_file_mutex" = some (b3, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))) :
    PCMBodyValid prog cfg ext n "krb5int_cc_initialize" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_krb5int_cc_initialize (krb5int_cc_initialize_inferred_spec prog.tags b0 b1 b2 b3 P0) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨gc0, gc1, gc2⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_cc_typecursor_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5int_cc_typecursor_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_krb5int_cc_typecursor_free.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_krb5int_cc_typecursor_free.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_cc_typecursor" (.ptr (.structTy "krb5_cc_typecursor"))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_krb5int_cc_typecursor_free.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_cc_typecursor" (.ptr (.structTy "krb5_cc_typecursor")))

theorem krb5int_cc_typecursor_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_cc_typecursor_free" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5int_cc_typecursor_free" Krb5.LibKrb5Ccache.Ccbase.sourceTU_fn_krb5int_cc_typecursor_free (krb5int_cc_typecursor_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5CcacheCcbase
