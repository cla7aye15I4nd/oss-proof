import Krb5.Code.src.lib.krb5.ccache.«cc_kcm.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/ccache/cc_kcm.c`: bodies that call functions

`cache_call`, `free_canonprinc`, `free_uuid_list`, `get_primary_name`, `kcm_close`, `kcm_lock`,
`kcm_unlock`, `kcmio_close`, `kcmreq_free`.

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

namespace Krb5.Proof.Inferred2.LibKrb5CcacheCcKcm

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cache_call`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_cc_mutex_lock`, `kcmio_call`, `k5_cc_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cache_call_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_cache_call.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_cache_call.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 64) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "kcmio")) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.2.1 + 8) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_cache_call.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 64) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "kcmio")) g.2.2.2.2.2.2.2.2.2.1

theorem cache_call_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cache_call" ++ prog.globalEnv).lookup "k5_cc_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_cc_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_cc_mutex_lock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_lock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0))
    (hcl1 : (prog.fnStatics "cache_call" ++ prog.globalEnv).lookup "kcmio_call" = none)
    (hce1 : enumConst? prog.tags "kcmio_call" = none)
    (hcp1 : prog.fnProtos "kcmio_call" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.structTy "kcmio")), (.ptr (.structTy "kcmreq"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.structTy "kcmio")), (.ptr (.structTy "kcmreq"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.structTy "kcmio")), (.ptr (.structTy "kcmreq"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "kcmio_call" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.structTy "kcmio")), (.ptr (.structTy "kcmreq"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1))
    (hcl2 : (prog.fnStatics "cache_call" ++ prog.globalEnv).lookup "k5_cc_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_cc_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_cc_mutex_unlock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_unlock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ccache") "data" = some (16, (.typedef "krb5_pointer" (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kcm_cache_data") "lock" = some (8, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "kcm_cache_data") "io" = some (64, (.ptr (.structTy "kcmio")))) :
    PCMBodyValid prog cfg ext n "cache_call" Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_cache_call (cache_call_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v1, gc0, gc1, gc2⟩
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

/-- `free_canonprinc`: footprint inferred by `pcm_infer_fn`.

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
def free_canonprinc_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_free_canonprinc.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_free_canonprinc.retTy
  ghost := BlockId × Nat × Frac × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [g.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_free_canonprinc.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.1

theorem free_canonprinc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "free_canonprinc" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "canonprinc") "canonhost" = some (24, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "canonprinc") "realm" = some (32, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "free_canonprinc" Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_free_canonprinc (free_canonprinc_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `free_uuid_list`: footprint inferred by `pcm_infer_fn`.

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
def free_uuid_list_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_free_uuid_list.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_free_uuid_list.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .u8)) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [g.2.2.2.1] ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_free_uuid_list.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.int .u8)) g.2.2.2.1

theorem free_uuid_list_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "free_uuid_list" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "uuid_list") "uuidbytes" = some (0, (.ptr (.int .u8)))) :
    PCMBodyValid prog cfg ext n "free_uuid_list" Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_free_uuid_list (free_uuid_list_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `get_primary_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `kcmreq_init`, `kcmio_call`, `kcmreq_get_name`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def get_primary_name_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_get_primary_name.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_get_primary_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.const_ (.int .i8))) ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast (if true = true then IntKind.u32 else IntKind.i32)   (if IntKind.i32.signed = true then (BitVec.ofInt 32 20).toInt else (↑(BitVec.ofInt 32 20).toNat : Int)),  Val.null] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_get_primary_name.retTy rv⌝

theorem get_primary_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "get_primary_name" ++ prog.globalEnv).lookup "kcmreq_init" = none)
    (hce0 : enumConst? prog.tags "kcmreq_init" = none)
    (hcp0 : prog.fnProtos "kcmreq_init" = some ((PCMFnSpec.handed [(.ptr (.structTy "kcmreq")), (.typedef "kcm_opcode" (.enumTy "kcm_opcode" true)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "kcmreq")), (.typedef "kcm_opcode" (.enumTy "kcm_opcode" true)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "kcmreq")), (.typedef "kcm_opcode" (.enumTy "kcm_opcode" true)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "kcmreq_init" (PCMFnSpec.handed [(.ptr (.structTy "kcmreq")), (.typedef "kcm_opcode" (.enumTy "kcm_opcode" true)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache")))] false .void P0))
    (hcl1 : (prog.fnStatics "get_primary_name" ++ prog.globalEnv).lookup "kcmio_call" = none)
    (hce1 : enumConst? prog.tags "kcmio_call" = none)
    (hcp1 : prog.fnProtos "kcmio_call" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.structTy "kcmio")), (.ptr (.structTy "kcmreq"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.structTy "kcmio")), (.ptr (.structTy "kcmreq"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.structTy "kcmio")), (.ptr (.structTy "kcmreq"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "kcmio_call" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.structTy "kcmio")), (.ptr (.structTy "kcmreq"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1))
    (hcl2 : (prog.fnStatics "get_primary_name" ++ prog.globalEnv).lookup "kcmreq_get_name" = none)
    (hce2 : enumConst? prog.tags "kcmreq_get_name" = none)
    (hcp2 : prog.fnProtos "kcmreq_get_name" = some ((PCMFnSpec.handed [(.ptr (.structTy "kcmreq")), (.ptr (.ptr (.const_ (.int .i8))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "kcmreq")), (.ptr (.ptr (.const_ (.int .i8))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "kcmreq")), (.ptr (.ptr (.const_ (.int .i8))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "kcmreq_get_name" (PCMFnSpec.handed [(.ptr (.structTy "kcmreq")), (.ptr (.ptr (.const_ (.int .i8))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P2))
    (hen0 : enumConst? prog.tags "KCM_OP_GET_DEFAULT_CACHE" = some 20)
    (hgl0 : (prog.fnStatics "get_primary_name" ++ prog.globalEnv).lookup "KCM_OP_GET_DEFAULT_CACHE" = none) :
    PCMBodyValid prog cfg ext n "get_primary_name" Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_get_primary_name (get_primary_name_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kcm_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_os_mutex_destroy`, `kcmio_close`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def kcm_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_close.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_close.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1 × G2 × G2 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 64) g.2.2.2.2.2.2.1 (.ptr (.structTy "kcmio")) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 8 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_close.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 64) g.2.2.2.2.2.2.1 (.ptr (.structTy "kcmio")) g.2.2.2.2.2.2.2.2.1

theorem kcm_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kcm_close" ++ prog.globalEnv).lookup "k5_os_mutex_destroy" = none)
    (hce0 : enumConst? prog.tags "k5_os_mutex_destroy" = none)
    (hcp0 : prog.fnProtos "k5_os_mutex_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_os_mutex_destroy" (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "kcm_close" ++ prog.globalEnv).lookup "kcmio_close" = none)
    (hce1 : enumConst? prog.tags "kcmio_close" = none)
    (hcp1 : prog.fnProtos "kcmio_close" = some ((PCMFnSpec.handed [(.ptr (.structTy "kcmio"))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "kcmio"))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "kcmio"))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "kcmio_close" (PCMFnSpec.handed [(.ptr (.structTy "kcmio"))] false .void P1))
    (hcl2 : (prog.fnStatics "kcm_close" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ccache") "data" = some (16, (.typedef "krb5_pointer" (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kcm_cache_data") "lock" = some (8, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_k5_cc_mutex") "lock" = some (0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "kcm_cache_data") "io" = some (64, (.ptr (.structTy "kcmio"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "kcm_cache_data") "residual" = some (0, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "kcm_close" Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_close (kcm_close_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v1, gc0, gc1, gc2, gc3, gc4⟩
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

/-- `kcm_lock`: footprint inferred by `pcm_infer_fn`.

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
def kcm_lock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_lock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_lock.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 8) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_lock.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem kcm_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kcm_lock" ++ prog.globalEnv).lookup "k5_cc_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_cc_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_cc_mutex_lock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_lock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ccache") "data" = some (16, (.typedef "krb5_pointer" (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kcm_cache_data") "lock" = some (8, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))) :
    PCMBodyValid prog cfg ext n "kcm_lock" Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_lock (kcm_lock_inferred_spec prog.tags P0) := by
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

/-- `kcm_unlock`: footprint inferred by `pcm_infer_fn`.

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
def kcm_unlock_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_unlock.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_unlock.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.1 + 8) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_unlock.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "krb5_pointer" (.ptr .void)) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)))

theorem kcm_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kcm_unlock" ++ prog.globalEnv).lookup "k5_cc_mutex_unlock" = none)
    (hce0 : enumConst? prog.tags "k5_cc_mutex_unlock" = none)
    (hcp0 : prog.fnProtos "k5_cc_mutex_unlock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_cc_mutex_unlock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ccache") "data" = some (16, (.typedef "krb5_pointer" (.ptr .void))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kcm_cache_data") "lock" = some (8, (.typedef "k5_cc_mutex" (.structTy "_k5_cc_mutex")))) :
    PCMBodyValid prog cfg ext n "kcm_unlock" Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcm_unlock (kcm_unlock_inferred_spec prog.tags P0) := by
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

/-- `kcmio_close`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `close`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kcmio_close_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcmio_close.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcmio_close.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    P0 g.2.2.2.2.1 [Val.int IntKind.i32 g.2.2.2.1] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcmio_close.retTy rv⌝

theorem kcmio_close_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kcmio_close" ++ prog.globalEnv).lookup "close" = none)
    (hce0 : enumConst? prog.tags "close" = none)
    (hcp0 : prog.fnProtos "close" = some ((PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "close" (PCMFnSpec.handed [(.int .i32)] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "kcmio_close" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "kcmio") "fd" = some (0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "kcmio_close" Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcmio_close (kcmio_close_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kcmreq_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_buf_free`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def kcmreq_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcmreq_free.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcmreq_free.retTy
  ghost := BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcmreq_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.ptr .void) g.2.2.2.1

theorem kcmreq_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kcmreq_free" ++ prog.globalEnv).lookup "k5_buf_free" = none)
    (hce0 : enumConst? prog.tags "k5_buf_free" = none)
    (hcp0 : prog.fnProtos "k5_buf_free" = some ((PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_buf_free" (PCMFnSpec.handed [(.ptr (.structTy "k5buf"))] false .void P0))
    (hcl1 : (prog.fnStatics "kcmreq_free" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "kcmreq") "reqbuf" = some (0, (.structTy "k5buf")))
    (hfl1 : fieldLayout? prog.tags (.structTy "kcmreq") "reply_mem" = some (56, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "kcmreq_free" Krb5.LibKrb5Ccache.CcKcm.sourceTU_fn_kcmreq_free (kcmreq_free_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5CcacheCcKcm
