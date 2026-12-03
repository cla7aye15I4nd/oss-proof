import Krb5.Code.src.lib.krb5.ccache.«cc_file.c»
import Krb5.Proof.Inferred.LibKrb5CcacheCcbase
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/ccache/cc_file.c`: bodies that call functions

`fcc_close`, `fcc_lock`, `fcc_unlock`, `free_fccdata`.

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

namespace Krb5.Proof.Inferred2.LibKrb5CcacheCcFile

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fcc_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free_fccdata`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def fcc_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_close.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_close.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) g.2.2.2.2.2.1

theorem fcc_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "fcc_close" ++ prog.globalEnv).lookup "free_fccdata" = none)
    (hce0 : enumConst? prog.tags "free_fccdata" = none)
    (hcp0 : prog.fnProtos "free_fccdata" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "fcc_data" (.structTy "fcc_data_st")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "fcc_data" (.structTy "fcc_data_st")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "fcc_data" (.structTy "fcc_data_st")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free_fccdata" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "fcc_data" (.structTy "fcc_data_st")))] false .void P0))
    (hcl1 : (prog.fnStatics "fcc_close" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ccache") "data" = some (16, (.typedef "krb5_pointer" (.ptr .void)))) :
    PCMBodyValid prog cfg ext n "fcc_close" Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_close (fcc_close_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `fcc_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_cc_mutex_lock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def fcc_lock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_lock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_lock.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_lock.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem fcc_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "fcc_lock" ++ prog.globalEnv).lookup "k5_cc_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_cc_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_cc_mutex_lock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_lock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ccache") "data" = some (16, (.typedef "krb5_pointer" (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.structTy "fcc_data_st") "lock" = some (0, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))) :
    PCMBodyValid prog cfg ext n "fcc_lock" Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_lock (fcc_lock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fcc_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_cc_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def fcc_unlock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_unlock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_unlock.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_unlock.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem fcc_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "fcc_unlock" ++ prog.globalEnv).lookup "k5_cc_mutex_unlock" = none)
    (hce0 : enumConst? prog.tags "k5_cc_mutex_unlock" = none)
    (hcp0 : prog.fnProtos "k5_cc_mutex_unlock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_unlock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ccache") "data" = some (16, (.typedef "krb5_pointer" (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.structTy "fcc_data_st") "lock" = some (0, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))) :
    PCMBodyValid prog cfg ext n "fcc_unlock" Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_fcc_unlock (fcc_unlock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `free_fccdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_cc_mutex_assert_unlocked`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `free`, `k5_os_mutex_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def free_fccdata_inferred_spec (tags : TypeEnv) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_free_fccdata.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_free_fccdata.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G1 × G2 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    P1 g.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_free_fccdata.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1

theorem free_fccdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "free_fccdata" ++ prog.globalEnv).lookup "k5_cc_mutex_assert_unlocked" = none)
    (hce0 : enumConst? prog.tags "k5_cc_mutex_assert_unlocked" = none)
    (hcp0 : prog.fnProtos "k5_cc_mutex_assert_unlocked" = some ((Krb5.Proof.Inferred.LibKrb5CcacheCcbase.k5_cc_mutex_assert_unlocked_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibKrb5CcacheCcbase.k5_cc_mutex_assert_unlocked_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibKrb5CcacheCcbase.k5_cc_mutex_assert_unlocked_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_assert_unlocked" (Krb5.Proof.Inferred.LibKrb5CcacheCcbase.k5_cc_mutex_assert_unlocked_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "free_fccdata" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hcl2 : (prog.fnStatics "free_fccdata" ++ prog.globalEnv).lookup "k5_os_mutex_destroy" = none)
    (hce2 : enumConst? prog.tags "k5_os_mutex_destroy" = none)
    (hcp2 : prog.fnProtos "k5_os_mutex_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_os_mutex_destroy" (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "fcc_data_st") "lock" = some (0, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "fcc_data_st") "filename" = some (56, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "lock" = some (0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "free_fccdata" Krb5.LibKrb5Ccache.CcFile.sourceTU_fn_free_fccdata (free_fccdata_inferred_spec prog.tags P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5CcacheCcFile
