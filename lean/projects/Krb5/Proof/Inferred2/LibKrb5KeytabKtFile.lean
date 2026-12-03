import Krb5.Code.src.lib.krb5.keytab.«kt_file.c»
import Krb5.Proof.Inferred.LibApputilsNetServer
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/keytab/kt_file.c`: bodies that call functions

`krb5_ktfile_close`, `krb5_ktfileint_openr`, `krb5_ktfileint_openw`, `more_recent`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KeytabKtFile

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_ktfile_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`, `explicit_bzero`, `k5_os_mutex_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_ktfile_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfile_close.params.map (·.ty)
  retTy := Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfile_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1 × G2 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.const_ (.structTy "_krb5_kt_ops"))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 16) : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8192).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 8192).toNat : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 8224) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfile_close.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.const_ (.structTy "_krb5_kt_ops"))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1

theorem krb5_ktfile_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_ktfile_close" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_ktfile_close" ++ prog.globalEnv).lookup "explicit_bzero" = none)
    (hce1 : enumConst? prog.tags "explicit_bzero" = none)
    (hcp1 : prog.fnProtos "explicit_bzero" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "explicit_bzero" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_ktfile_close" ++ prog.globalEnv).lookup "k5_os_mutex_destroy" = none)
    (hce2 : enumConst? prog.tags "k5_os_mutex_destroy" = none)
    (hcp2 : prog.fnProtos "k5_os_mutex_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_os_mutex_destroy" (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_kt") "data" = some (16, (.typedef "krb5_pointer" (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_ktfile_data") "name" = some (0, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_ktfile_data") "iobuf" = some (16, (.array (.int .i8) (some 8192))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_ktfile_data") "lock" = some (8224, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_kt") "ops" = some (8, (.ptr (.const_ (.structTy "_krb5_kt_ops"))))) :
    PCMBodyValid prog cfg ext n "krb5_ktfile_close" Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfile_close (krb5_ktfile_close_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, gc0, gc1, gc2, gc3, gc4⟩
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

/-- `krb5_ktfileint_openr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_ktfileint_open`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_ktfileint_openr_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfileint_openr.params.map (·.ty)
  retTy := Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfileint_openr.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfileint_openr.retTy rv⌝

theorem krb5_ktfileint_openr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_ktfileint_openr" ++ prog.globalEnv).lookup "krb5_ktfileint_open" = none)
    (hce0 : enumConst? prog.tags "krb5_ktfileint_open" = none)
    (hcp0 : prog.fnProtos "krb5_ktfileint_open" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_ktfileint_open" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_ktfileint_openr" Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfileint_openr (krb5_ktfileint_openr_inferred_spec prog.tags P0) := by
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

/-- `krb5_ktfileint_openw`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_ktfileint_open`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_ktfileint_openw_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfileint_openw.params.map (·.ty)
  retTy := Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfileint_openw.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2)]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfileint_openw.retTy rv⌝

theorem krb5_ktfileint_openw_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_ktfileint_openw" ++ prog.globalEnv).lookup "krb5_ktfileint_open" = none)
    (hce0 : enumConst? prog.tags "krb5_ktfileint_open" = none)
    (hcp0 : prog.fnProtos "krb5_ktfileint_open" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_ktfileint_open" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.int .i32)] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_ktfileint_openw" Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_krb5_ktfileint_openw (krb5_ktfileint_openw_inferred_spec prog.tags P0) := by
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

/-- `more_recent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `ts_after`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def more_recent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_more_recent.params.map (·.ty)
  retTy := Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_more_recent.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 20 < ptrDiffLimit ∧ g.2.2.2.1 + 20 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.2.1 (.typedef "krb5_kvno" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 20) g.2.2.2.2.1 (.typedef "krb5_kvno" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_more_recent.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 20) g.2.2.2.2.1 (.typedef "krb5_kvno" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 20) g.2.2.2.2.1 (.typedef "krb5_kvno" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2)

theorem more_recent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "more_recent" ++ prog.globalEnv).lookup "ts_after" = none)
    (hce0 : enumConst? prog.tags "ts_after" = none)
    (hcp0 : prog.fnProtos "ts_after" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.ts_after_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.ts_after_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.ts_after_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ts_after" (Krb5.Proof.Inferred.LibApputilsNetServer.ts_after_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_keytab_entry_st") "timestamp" = some (16, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "krb5_keytab_entry_st") "vno" = some (20, (.typedef "krb5_kvno" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "more_recent" Krb5.LibKrb5Keytab.KtFile.sourceTU_fn_more_recent (more_recent_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2, v0, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KeytabKtFile
