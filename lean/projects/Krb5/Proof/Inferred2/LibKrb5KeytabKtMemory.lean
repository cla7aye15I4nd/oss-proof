import Krb5.Code.src.lib.krb5.keytab.«kt_memory.c»
import Krb5.Proof.Inferred.LibApputilsNetServer
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/keytab/kt_memory.c`: bodies that call functions

`krb5_mkt_start_seq_get`, `krb5int_mkt_initialize`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KeytabKtMemory

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_mkt_start_seq_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_mutex_lock`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_mkt_start_seq_get_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Keytab.KtMemory.sourceTU_fn_krb5_mkt_start_seq_get.params.map (·.ty)
  retTy := Krb5.LibKrb5Keytab.KtMemory.sourceTU_fn_krb5_mkt_start_seq_get.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_kt_cursor" (.typedef "krb5_pointer" (.ptr .void))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 56) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_mkt_cursor" (.ptr (.structTy "_krb5_mkt_link"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.2.1 + 8) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Keytab.KtMemory.sourceTU_fn_krb5_mkt_start_seq_get.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "krb5_kt_cursor" (.typedef "krb5_pointer" (.ptr .void))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 56) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_mkt_cursor" (.ptr (.structTy "_krb5_mkt_link"))) g.2.2.2.2.2.2.2.2.2.1

theorem krb5_mkt_start_seq_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_mkt_start_seq_get" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_mkt_start_seq_get" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp1 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_kt") "data" = some (16, (.typedef "krb5_pointer" (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_mkt_data") "lock" = some (8, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_mkt_data") "link" = some (56, (.typedef "krb5_mkt_cursor" (.ptr (.structTy "_krb5_mkt_link"))))) :
    PCMBodyValid prog cfg ext n "krb5_mkt_start_seq_get" Krb5.LibKrb5Keytab.KtMemory.sourceTU_fn_krb5_mkt_start_seq_get (krb5_mkt_start_seq_get_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_mkt_initialize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_mutex_finish_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_mkt_initialize_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Keytab.KtMemory.sourceTU_fn_krb5int_mkt_initialize.params.map (·.ty)
  retTy := Krb5.LibKrb5Keytab.KtMemory.sourceTU_fn_krb5int_mkt_initialize.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Keytab.KtMemory.sourceTU_fn_krb5int_mkt_initialize.retTy rv⌝

theorem krb5int_mkt_initialize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hcl0 : (prog.fnStatics "krb5int_mkt_initialize" ++ prog.globalEnv).lookup "k5_mutex_finish_init" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_finish_init" = none)
    (hcp0 : prog.fnProtos "k5_mutex_finish_init" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_finish_init" (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags))
    (hgv0 : (prog.fnStatics "krb5int_mkt_initialize" ++ prog.globalEnv).lookup "krb5int_mkt_mutex" = some (b0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "krb5int_mkt_initialize" Krb5.LibKrb5Keytab.KtMemory.sourceTU_fn_krb5int_mkt_initialize (krb5int_mkt_initialize_inferred_spec prog.tags b0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KeytabKtMemory
