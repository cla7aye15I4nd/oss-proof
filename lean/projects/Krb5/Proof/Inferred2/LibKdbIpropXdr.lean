import Krb5.Code.src.lib.kdb.«iprop_xdr.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/kdb/iprop_xdr.c`: bodies that call functions

`xdr_int16_t`, `xdr_int32_t`, `xdr_kdb_fullresync_result_t`, `xdr_kdb_incr_result_t`,
`xdr_kdb_last_t`, `xdr_kdb_sno_t`, `xdr_kdbe_attr_type_t`, `xdr_kdbe_data_t`, `xdr_kdbe_time_t`,
`xdr_kdbe_tl_t`, `xdr_uint32_t`, `xdr_update_status_t`, `xdr_utf8str_t`.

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

namespace Krb5.Proof.Inferred2.LibKdbIpropXdr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `xdr_int16_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_short`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_int16_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_int16_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_int16_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_int16_t.retTy rv⌝

theorem xdr_int16_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_int16_t" ++ prog.globalEnv).lookup "gssrpc_xdr_short" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_short" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_short" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i16))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i16))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i16))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_short" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i16))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_int16_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_int16_t (xdr_int16_t_inferred_spec prog.tags P0) := by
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

/-- `xdr_int32_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_int32_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_int32_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_int32_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_int32_t.retTy rv⌝

theorem xdr_int32_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_int32_t" ++ prog.globalEnv).lookup "gssrpc_xdr_int" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_int" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_int" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i32))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i32))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i32))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_int" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.int .i32))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_int32_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_int32_t (xdr_int32_t_inferred_spec prog.tags P0) := by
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

/-- `xdr_kdb_fullresync_result_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_kdb_last_t`, `xdr_update_status_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kdb_fullresync_result_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_fullresync_result_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_fullresync_result_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 12) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_fullresync_result_t.retTy rv⌝

theorem xdr_kdb_fullresync_result_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kdb_fullresync_result_t" ++ prog.globalEnv).lookup "xdr_kdb_last_t" = none)
    (hce0 : enumConst? prog.tags "xdr_kdb_last_t" = none)
    (hcp0 : prog.fnProtos "xdr_kdb_last_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_last_t" (.structTy "kdb_last_t")))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_last_t" (.structTy "kdb_last_t")))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_last_t" (.structTy "kdb_last_t")))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_kdb_last_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_last_t" (.structTy "kdb_last_t")))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_kdb_fullresync_result_t" ++ prog.globalEnv).lookup "xdr_update_status_t" = none)
    (hce1 : enumConst? prog.tags "xdr_update_status_t" = none)
    (hcp1 : prog.fnProtos "xdr_update_status_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "update_status_t" (.enumTy "update_status_t" true)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "update_status_t" (.enumTy "update_status_t" true)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "update_status_t" (.enumTy "update_status_t" true)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_update_status_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "update_status_t" (.enumTy "update_status_t" true)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "kdb_fullresync_result_t") "lastentry" = some (0, (.typedef "kdb_last_t" (.structTy "kdb_last_t"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kdb_fullresync_result_t") "ret" = some (12, (.typedef "update_status_t" (.enumTy "update_status_t" true)))) :
    PCMBodyValid prog cfg ext n "xdr_kdb_fullresync_result_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_fullresync_result_t (xdr_kdb_fullresync_result_t_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `xdr_kdb_incr_result_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_kdb_last_t`, `xdr_kdb_ulog_t`, `xdr_update_status_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kdb_incr_result_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_incr_result_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_incr_result_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_incr_result_t.retTy rv⌝

theorem xdr_kdb_incr_result_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kdb_incr_result_t" ++ prog.globalEnv).lookup "xdr_kdb_last_t" = none)
    (hce0 : enumConst? prog.tags "xdr_kdb_last_t" = none)
    (hcp0 : prog.fnProtos "xdr_kdb_last_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_last_t" (.structTy "kdb_last_t")))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_last_t" (.structTy "kdb_last_t")))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_last_t" (.structTy "kdb_last_t")))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_kdb_last_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_last_t" (.structTy "kdb_last_t")))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_kdb_incr_result_t" ++ prog.globalEnv).lookup "xdr_kdb_ulog_t" = none)
    (hce1 : enumConst? prog.tags "xdr_kdb_ulog_t" = none)
    (hcp1 : prog.fnProtos "xdr_kdb_ulog_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_ulog_t" (.anonStruct [("kdb_ulog_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("kdb_ulog_t_val", (.ptr (.typedef "kdb_incr_update_t" (.structTy "kdb_incr_update_t"))))])))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_ulog_t" (.anonStruct [("kdb_ulog_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("kdb_ulog_t_val", (.ptr (.typedef "kdb_incr_update_t" (.structTy "kdb_incr_update_t"))))])))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_ulog_t" (.anonStruct [("kdb_ulog_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("kdb_ulog_t_val", (.ptr (.typedef "kdb_incr_update_t" (.structTy "kdb_incr_update_t"))))])))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_kdb_ulog_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_ulog_t" (.anonStruct [("kdb_ulog_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("kdb_ulog_t_val", (.ptr (.typedef "kdb_incr_update_t" (.structTy "kdb_incr_update_t"))))])))] false (.typedef "bool_t" (.int .i32)) P1))
    (hcl2 : (prog.fnStatics "xdr_kdb_incr_result_t" ++ prog.globalEnv).lookup "xdr_update_status_t" = none)
    (hce2 : enumConst? prog.tags "xdr_update_status_t" = none)
    (hcp2 : prog.fnProtos "xdr_update_status_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "update_status_t" (.enumTy "update_status_t" true)))] false (.typedef "bool_t" (.int .i32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "update_status_t" (.enumTy "update_status_t" true)))] false (.typedef "bool_t" (.int .i32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "update_status_t" (.enumTy "update_status_t" true)))] false (.typedef "bool_t" (.int .i32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "xdr_update_status_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "update_status_t" (.enumTy "update_status_t" true)))] false (.typedef "bool_t" (.int .i32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "kdb_incr_result_t") "lastentry" = some (0, (.typedef "kdb_last_t" (.structTy "kdb_last_t"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kdb_incr_result_t") "updates" = some (16, (.typedef "kdb_ulog_t" (.anonStruct [("kdb_ulog_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("kdb_ulog_t_val", (.ptr (.typedef "kdb_incr_update_t" (.structTy "kdb_incr_update_t"))))]))))
    (hfl2 : fieldLayout? prog.tags (.structTy "kdb_incr_result_t") "ret" = some (32, (.typedef "update_status_t" (.enumTy "update_status_t" true)))) :
    PCMBodyValid prog cfg ext n "xdr_kdb_incr_result_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_incr_result_t (xdr_kdb_incr_result_t_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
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

/-- `xdr_kdb_last_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_kdb_sno_t`, `xdr_kdbe_time_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kdb_last_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_last_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_last_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 4) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_last_t.retTy rv⌝

theorem xdr_kdb_last_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kdb_last_t" ++ prog.globalEnv).lookup "xdr_kdb_sno_t" = none)
    (hce0 : enumConst? prog.tags "xdr_kdb_sno_t" = none)
    (hcp0 : prog.fnProtos "xdr_kdb_sno_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_kdb_sno_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_kdb_last_t" ++ prog.globalEnv).lookup "xdr_kdbe_time_t" = none)
    (hce1 : enumConst? prog.tags "xdr_kdbe_time_t" = none)
    (hcp1 : prog.fnProtos "xdr_kdbe_time_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdbe_time_t" (.structTy "kdbe_time_t")))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdbe_time_t" (.structTy "kdbe_time_t")))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdbe_time_t" (.structTy "kdbe_time_t")))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_kdbe_time_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "kdbe_time_t" (.structTy "kdbe_time_t")))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "kdb_last_t") "last_sno" = some (0, (.typedef "kdb_sno_t" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kdb_last_t") "last_time" = some (4, (.typedef "kdbe_time_t" (.structTy "kdbe_time_t")))) :
    PCMBodyValid prog cfg ext n "xdr_kdb_last_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_last_t (xdr_kdb_last_t_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `xdr_kdb_sno_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_uint32_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kdb_sno_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_sno_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_sno_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_sno_t.retTy rv⌝

theorem xdr_kdb_sno_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kdb_sno_t" ++ prog.globalEnv).lookup "xdr_uint32_t" = none)
    (hce0 : enumConst? prog.tags "xdr_uint32_t" = none)
    (hcp0 : prog.fnProtos "xdr_uint32_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_uint32_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_kdb_sno_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdb_sno_t (xdr_kdb_sno_t_inferred_spec prog.tags P0) := by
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

/-- `xdr_kdbe_attr_type_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_enum`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kdbe_attr_type_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_attr_type_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_attr_type_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_attr_type_t.retTy rv⌝

theorem xdr_kdbe_attr_type_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kdbe_attr_type_t" ++ prog.globalEnv).lookup "gssrpc_xdr_enum" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_enum" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_enum" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_enum" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_kdbe_attr_type_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_attr_type_t (xdr_kdbe_attr_type_t_inferred_spec prog.tags P0) := by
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

/-- `xdr_kdbe_data_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_int32_t`, `xdr_utf8str_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kdbe_data_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_data_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_data_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_data_t.retTy rv⌝

theorem xdr_kdbe_data_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kdbe_data_t" ++ prog.globalEnv).lookup "xdr_int32_t" = none)
    (hce0 : enumConst? prog.tags "xdr_int32_t" = none)
    (hcp0 : prog.fnProtos "xdr_int32_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_int32_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_kdbe_data_t" ++ prog.globalEnv).lookup "xdr_utf8str_t" = none)
    (hce1 : enumConst? prog.tags "xdr_utf8str_t" = none)
    (hcp1 : prog.fnProtos "xdr_utf8str_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "utf8str_t" (.anonStruct [("utf8str_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("utf8str_t_val", (.ptr (.int .i8)))])))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "utf8str_t" (.anonStruct [("utf8str_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("utf8str_t_val", (.ptr (.int .i8)))])))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "utf8str_t" (.anonStruct [("utf8str_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("utf8str_t_val", (.ptr (.int .i8)))])))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "xdr_utf8str_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "utf8str_t" (.anonStruct [("utf8str_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("utf8str_t_val", (.ptr (.int .i8)))])))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "kdbe_data_t") "k_magic" = some (0, (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kdbe_data_t") "k_data" = some (8, (.typedef "utf8str_t" (.anonStruct [("utf8str_t_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("utf8str_t_val", (.ptr (.int .i8)))])))) :
    PCMBodyValid prog cfg ext n "xdr_kdbe_data_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_data_t (xdr_kdbe_data_t_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `xdr_kdbe_time_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_uint32_t`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kdbe_time_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_time_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_time_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 4) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_time_t.retTy rv⌝

theorem xdr_kdbe_time_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kdbe_time_t" ++ prog.globalEnv).lookup "xdr_uint32_t" = none)
    (hce0 : enumConst? prog.tags "xdr_uint32_t" = none)
    (hcp0 : prog.fnProtos "xdr_uint32_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_uint32_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "kdbe_time_t") "seconds" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kdbe_time_t") "useconds" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "xdr_kdbe_time_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_time_t (xdr_kdbe_time_t_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `xdr_kdbe_tl_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `xdr_int16_t`, `gssrpc_xdr_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_kdbe_tl_t_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_tl_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_tl_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.1   (Int64.ofInt    ((Int64.ofInt (↑(g.2.2.2.1 + 8) : Int)).toInt +     (↑(memberBit         (memberBit 0           (if (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth?.isSome = true then            max 1 (alignofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))))           else sizeofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))))           (max 1 (alignofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32)))))           (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth? +          (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth?.getD           (8 * sizeofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32)))))         (if (CTy.int IntKind.i8).ptr.bitWidth?.isSome = true then          max 1 (alignofTy tags (CTy.int IntKind.i8).ptr)         else sizeofTy tags (CTy.int IntKind.i8).ptr)         (max 1 (alignofTy tags (CTy.int IntKind.i8).ptr)) (CTy.int IntKind.i8).ptr.bitWidth? /        8) :      Int))),  Val.ptr g.2.2.1   (Int64.ofInt    ((Int64.ofInt (↑(g.2.2.2.1 + 8) : Int)).toInt +     (↑(memberBit 0         (if (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth?.isSome = true then          max 1 (alignofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))))         else sizeofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))))         (max 1 (alignofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32)))))         (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth? /        8) :      Int))),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then    (~~~BitVec.ofInt IntKind.i32.bits       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toInt   else    (↑(~~~BitVec.ofInt IntKind.i32.bits         (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toNat :     Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_tl_t.retTy rv⌝

theorem xdr_kdbe_tl_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_kdbe_tl_t" ++ prog.globalEnv).lookup "xdr_int16_t" = none)
    (hce0 : enumConst? prog.tags "xdr_int16_t" = none)
    (hcp0 : prog.fnProtos "xdr_int16_t" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int16_t" (.typedef "__int16_t" (.int .i16))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int16_t" (.typedef "__int16_t" (.int .i16))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int16_t" (.typedef "__int16_t" (.int .i16))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "xdr_int16_t" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "int16_t" (.typedef "__int16_t" (.int .i16))))] false (.typedef "bool_t" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "xdr_kdbe_tl_t" ++ prog.globalEnv).lookup "gssrpc_xdr_bytes" = none)
    (hce1 : enumConst? prog.tags "gssrpc_xdr_bytes" = none)
    (hcp1 : prog.fnProtos "gssrpc_xdr_bytes" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_bytes" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "kdbe_tl_t") "tl_type" = some (0, (.typedef "int16_t" (.typedef "__int16_t" (.int .i16)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "kdbe_tl_t") "tl_data" = some (8, (.anonStruct [("tl_data_len", (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), ("tl_data_val", (.ptr (.int .i8)))]))) :
    PCMBodyValid prog cfg ext n "xdr_kdbe_tl_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_kdbe_tl_t (xdr_kdbe_tl_t_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `xdr_uint32_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_u_int`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_uint32_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_uint32_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_uint32_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_uint32_t.retTy rv⌝

theorem xdr_uint32_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_uint32_t" ++ prog.globalEnv).lookup "gssrpc_xdr_u_int" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_u_int" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_u_int" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_u_int" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32))))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_uint32_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_uint32_t (xdr_uint32_t_inferred_spec prog.tags P0) := by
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

/-- `xdr_update_status_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_enum`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_update_status_t_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_update_status_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_update_status_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_update_status_t.retTy rv⌝

theorem xdr_update_status_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_update_status_t" ++ prog.globalEnv).lookup "gssrpc_xdr_enum" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_enum" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_enum" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_enum" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.typedef "enum_t" (.int .i32)))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_update_status_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_update_status_t (xdr_update_status_t_inferred_spec prog.tags P0) := by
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

/-- `xdr_utf8str_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssrpc_xdr_bytes`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def xdr_utf8str_t_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_utf8str_t.params.map (·.ty)
  retTy := Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_utf8str_t.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.1   (Int64.ofInt    (↑(g.2.2.2.1 +       memberBit         (memberBit 0           (if (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth?.isSome = true then            max 1 (alignofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))))           else sizeofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))))           (max 1 (alignofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32)))))           (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth? +          (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth?.getD           (8 * sizeofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32)))))         (if (CTy.int IntKind.i8).ptr.bitWidth?.isSome = true then          max 1 (alignofTy tags (CTy.int IntKind.i8).ptr)         else sizeofTy tags (CTy.int IntKind.i8).ptr)         (max 1 (alignofTy tags (CTy.int IntKind.i8).ptr)) (CTy.int IntKind.i8).ptr.bitWidth? /        8) :     Int)),  Val.ptr g.2.2.1   (Int64.ofInt    (↑(g.2.2.2.1 +       memberBit 0         (if (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth?.isSome = true then          max 1 (alignofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))))         else sizeofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))))         (max 1 (alignofTy tags (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32)))))         (CTy.typedef "u_int" (CTy.typedef "__u_int" (CTy.int IntKind.u32))).bitWidth? /        8) :     Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then    (~~~BitVec.ofInt IntKind.i32.bits       (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toInt   else    (↑(~~~BitVec.ofInt IntKind.i32.bits         (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))).toNat :     Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_utf8str_t.retTy rv⌝

theorem xdr_utf8str_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "xdr_utf8str_t" ++ prog.globalEnv).lookup "gssrpc_xdr_bytes" = none)
    (hce0 : enumConst? prog.tags "gssrpc_xdr_bytes" = none)
    (hcp0 : prog.fnProtos "gssrpc_xdr_bytes" = some ((PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssrpc_xdr_bytes" (PCMFnSpec.handed [(.ptr (.typedef "XDR" (.structTy "XDR"))), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "u_int" (.typedef "__u_int" (.int .u32)))), (.typedef "u_int" (.typedef "__u_int" (.int .u32)))] false (.typedef "bool_t" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "xdr_utf8str_t" Krb5.LibKdb.IpropXdr.sourceTU_fn_xdr_utf8str_t (xdr_utf8str_t_inferred_spec prog.tags P0) := by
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

end Krb5.Proof.Inferred2.LibKdbIpropXdr
