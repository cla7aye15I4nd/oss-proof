import OpenSSL.Code.ssl.quic.«quic_ackm.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_ackm.c`: bodies proved under an inferred footprint

`ackm_in_persistent_congestion`, `ackm_queue_probe_anti_deadlock_handshake`,
`ackm_queue_probe_anti_deadlock_initial`, `min_u32`, `ossl_ackm_get0_probe_request`,
`ossl_ackm_on_rx_datagram`, `ossl_ackm_set_ack_deadline_callback`,
`ossl_ackm_set_loss_detection_deadline_callback`, `ossl_list_tx_history_head`,
`ossl_list_tx_history_is_empty`, `ossl_list_tx_history_next`, `ossl_list_tx_history_num`,
`ossl_list_tx_history_prev`, `ossl_list_tx_history_tail`, `ossl_list_uint_set_head`,
`ossl_list_uint_set_is_empty`, `ossl_list_uint_set_num`, `ossl_list_uint_set_prev`,
`ossl_list_uint_set_tail`, `ossl_quic_pn_max`, `range_contains`, `safe_div_time`,
`tx_pkt_info_compare`, `tx_pkt_info_hash`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicAckm

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ackm_in_persistent_congestion`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ackm_in_persistent_congestion_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_in_persistent_congestion.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_in_persistent_congestion.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_in_persistent_congestion.retTy rv⌝

theorem ackm_in_persistent_congestion_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ackm_in_persistent_congestion" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_in_persistent_congestion (ackm_in_persistent_congestion_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `ackm_queue_probe_anti_deadlock_handshake`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ackm_queue_probe_anti_deadlock_handshake_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_queue_probe_anti_deadlock_handshake.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_queue_probe_anti_deadlock_handshake.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 472 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 472) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2)
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_queue_probe_anti_deadlock_handshake.retTy rv⌝

theorem ackm_queue_probe_anti_deadlock_handshake_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_ackm_st") "pending_probe" = some (468, (.typedef "OSSL_ACKM_PROBE_INFO" (.structTy "ossl_ackm_probe_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_ackm_probe_info_st") "anti_deadlock_handshake" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ackm_queue_probe_anti_deadlock_handshake" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_queue_probe_anti_deadlock_handshake (ackm_queue_probe_anti_deadlock_handshake_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ackm_queue_probe_anti_deadlock_initial`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ackm_queue_probe_anti_deadlock_initial_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_queue_probe_anti_deadlock_initial.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_queue_probe_anti_deadlock_initial.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 468 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 468) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_queue_probe_anti_deadlock_initial.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 468) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem ackm_queue_probe_anti_deadlock_initial_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_ackm_st") "pending_probe" = some (468, (.typedef "OSSL_ACKM_PROBE_INFO" (.structTy "ossl_ackm_probe_info_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_ackm_probe_info_st") "anti_deadlock_initial" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ackm_queue_probe_anti_deadlock_initial" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ackm_queue_probe_anti_deadlock_initial (ackm_queue_probe_anti_deadlock_initial_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `min_u32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def min_u32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_min_u32.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_min_u32.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_min_u32.retTy rv⌝

theorem min_u32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "min_u32" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_min_u32 (min_u32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ackm_get0_probe_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_ackm_get0_probe_request_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_get0_probe_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_get0_probe_request.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_get0_probe_request.retTy rv⌝

theorem ossl_ackm_get0_probe_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_ackm_st") "pending_probe" = some (468, (.typedef "OSSL_ACKM_PROBE_INFO" (.structTy "ossl_ackm_probe_info_st")))) :
    PCMBodyValid prog cfg ext n "ossl_ackm_get0_probe_request" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_get0_probe_request (ossl_ackm_get0_probe_request_inferred_spec prog.tags) := by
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

/-- `ossl_ackm_on_rx_datagram`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_ackm_on_rx_datagram_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_on_rx_datagram.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_on_rx_datagram.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_on_rx_datagram.retTy rv⌝

theorem ossl_ackm_on_rx_datagram_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_ackm_on_rx_datagram" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_on_rx_datagram (ossl_ackm_on_rx_datagram_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ackm_set_ack_deadline_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ackm_set_ack_deadline_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_set_ack_deadline_callback.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_set_ack_deadline_callback.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 2392 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 2384) (.fnPtr .void [(.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])), (.int .i32), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 2392) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_set_ack_deadline_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 2384) (.fnPtr .void [(.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])), (.int .i32), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 2392) (.ptr .void)

theorem ossl_ackm_set_ack_deadline_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_ackm_st") "ack_deadline_cb" = some (2384, (.fnPtr .void [(.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])), (.int .i32), (.ptr .void)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_ackm_st") "ack_deadline_cb_arg" = some (2392, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_ackm_set_ack_deadline_callback" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_set_ack_deadline_callback (ossl_ackm_set_ack_deadline_callback_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ackm_set_loss_detection_deadline_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ackm_set_loss_detection_deadline_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_set_loss_detection_deadline_callback.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_set_loss_detection_deadline_callback.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 2376 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 2368) (.fnPtr .void [(.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 2376) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_set_loss_detection_deadline_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 2368) (.fnPtr .void [(.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 2376) (.ptr .void)

theorem ossl_ackm_set_loss_detection_deadline_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_ackm_st") "loss_detection_deadline_cb" = some (2368, (.fnPtr .void [(.typedef "OSSL_TIME" (.anonStruct [("t", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))])), (.ptr .void)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_ackm_st") "loss_detection_deadline_cb_arg" = some (2376, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_ackm_set_loss_detection_deadline_callback" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_ackm_set_loss_detection_deadline_callback (ossl_ackm_set_loss_detection_deadline_callback_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_tx_history_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_tx_history_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_head.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))) g.2.2.2

theorem ossl_list_tx_history_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_tx_history") "alpha" = some (0, (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_tx_history_head" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_head (ossl_list_tx_history_head_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_tx_history_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_tx_history_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_is_empty.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_tx_history_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_tx_history") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_tx_history_is_empty" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_is_empty (ossl_list_tx_history_is_empty_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_tx_history_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_tx_history_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_next.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))) g.2.2.2

theorem ossl_list_tx_history_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_ackm_tx_pkt_st") "ossl_list_tx_history" = some (72, (.anonStruct [("next", (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st")))), ("prev", (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st")))), ("prev", (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))))]) "next" = some (0, (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_tx_history_next" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_next (ossl_list_tx_history_next_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_tx_history_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_tx_history_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_num.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_tx_history_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_tx_history") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_tx_history_num" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_num (ossl_list_tx_history_num_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_tx_history_prev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_tx_history_prev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_prev.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_prev.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_prev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))) g.2.2.2

theorem ossl_list_tx_history_prev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_ackm_tx_pkt_st") "ossl_list_tx_history" = some (72, (.anonStruct [("next", (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st")))), ("prev", (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st")))), ("prev", (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))))]) "prev" = some (8, (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_tx_history_prev" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_prev (ossl_list_tx_history_prev_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_tx_history_tail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_tx_history_tail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_tail.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_tail.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_tail.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))) g.2.2.2

theorem ossl_list_tx_history_tail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_tx_history") "omega" = some (8, (.ptr (.typedef "OSSL_ACKM_TX_PKT" (.structTy "ossl_ackm_tx_pkt_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_tx_history_tail" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_tx_history_tail (ossl_list_tx_history_tail_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_uint_set_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_uint_set_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_head.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))) g.2.2.2

theorem ossl_list_uint_set_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_uint_set") "alpha" = some (0, (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_uint_set_head" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_head (ossl_list_uint_set_head_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_uint_set_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_uint_set_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_is_empty.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_uint_set_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_uint_set") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_uint_set_is_empty" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_is_empty (ossl_list_uint_set_is_empty_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_uint_set_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_uint_set_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_num.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_uint_set_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_uint_set") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_uint_set_num" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_num (ossl_list_uint_set_num_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_uint_set_prev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_uint_set_prev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_prev.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_prev.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_prev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))) g.2.2.2

theorem ossl_list_uint_set_prev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "uint_set_item_st") "ossl_list_uint_set" = some (0, (.anonStruct [("next", (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st")))), ("prev", (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st")))), ("prev", (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))))]) "prev" = some (8, (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_uint_set_prev" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_prev (ossl_list_uint_set_prev_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_uint_set_tail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_uint_set_tail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_tail.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_tail.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_tail.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))) g.2.2.2

theorem ossl_list_uint_set_tail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_uint_set") "omega" = some (8, (.ptr (.typedef "UINT_SET_ITEM" (.structTy "uint_set_item_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_uint_set_tail" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_list_uint_set_tail (ossl_list_uint_set_tail_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_pn_max`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_pn_max_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_quic_pn_max.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_quic_pn_max.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_quic_pn_max.retTy rv⌝

theorem ossl_quic_pn_max_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_pn_max" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_ossl_quic_pn_max (ossl_quic_pn_max_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `range_contains`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def range_contains_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_range_contains.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_range_contains.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_range_contains.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.2)

theorem range_contains_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_ack_range_st") "start" = some (0, (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_quic_ack_range_st") "end" = some (8, (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "range_contains" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_range_contains (range_contains_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `safe_div_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def safe_div_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_safe_div_time.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_safe_div_time.retTy
  ghost := BitVec 64 × BitVec 64 × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_safe_div_time.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem safe_div_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "safe_div_time" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_safe_div_time (safe_div_time_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, b2, o2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tx_pkt_info_compare`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tx_pkt_info_compare_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_tx_pkt_info_compare.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_tx_pkt_info_compare.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_tx_pkt_info_compare.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.2.2)

theorem tx_pkt_info_compare_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_ackm_tx_pkt_st") "pkt_num" = some (0, (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "tx_pkt_info_compare" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_tx_pkt_info_compare (tx_pkt_info_compare_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1⟩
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

/-- `tx_pkt_info_hash`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tx_pkt_info_hash_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_tx_pkt_info_hash.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicAckm.sourceTU_fn_tx_pkt_info_hash.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicAckm.sourceTU_fn_tx_pkt_info_hash.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2)

theorem tx_pkt_info_hash_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_ackm_tx_pkt_st") "pkt_num" = some (0, (.typedef "QUIC_PN" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "tx_pkt_info_hash" OpenSSL.SslQuic.QuicAckm.sourceTU_fn_tx_pkt_info_hash (tx_pkt_info_hash_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicAckm
