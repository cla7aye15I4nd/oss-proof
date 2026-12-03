import OpenSSL.Code.ssl.quic.«quic_txp.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_txp.c`: bodies proved under an inferred footprint

`ossl_quic_enc_level_to_pkt_type`, `ossl_quic_frame_type_is_ack_eliciting`,
`ossl_quic_tx_packetiser_check_unvalidated_credit`,
`ossl_quic_tx_packetiser_consume_unvalidated_credit`,
`ossl_quic_tx_packetiser_notify_handshake_complete`,
`ossl_quic_tx_packetiser_record_received_closing_bytes`,
`ossl_quic_tx_packetiser_schedule_handshake_done`, `ossl_quic_tx_packetiser_set_ack_tx_cb`,
`ossl_quic_tx_packetiser_set_msg_callback`, `ossl_quic_tx_packetiser_set_msg_callback_arg`,
`ossl_quic_tx_packetiser_set_protocol_version`, `ossl_quic_tx_packetiser_set_validated`,
`try_len`, `tx_helper_get_space_left`, `tx_helper_unrestrict`, `txp_check_token_len`,
`txp_determine_pn_len`, `txp_enlink_tmp`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicTxp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_enc_level_to_pkt_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_enc_level_to_pkt_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_enc_level_to_pkt_type.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_enc_level_to_pkt_type.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_enc_level_to_pkt_type.retTy rv⌝

theorem ossl_quic_enc_level_to_pkt_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_enc_level_to_pkt_type" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_enc_level_to_pkt_type (ossl_quic_enc_level_to_pkt_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_frame_type_is_ack_eliciting`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_frame_type_is_ack_eliciting_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_frame_type_is_ack_eliciting.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_frame_type_is_ack_eliciting.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_frame_type_is_ack_eliciting.retTy rv⌝

theorem ossl_quic_frame_type_is_ack_eliciting_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_frame_type_is_ack_eliciting" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_frame_type_is_ack_eliciting (ossl_quic_frame_type_is_ack_eliciting_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_tx_packetiser_check_unvalidated_credit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_check_unvalidated_credit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_check_unvalidated_credit.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_check_unvalidated_credit.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 480 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 480) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_check_unvalidated_credit.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 480) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem ossl_quic_tx_packetiser_check_unvalidated_credit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "unvalidated_credit" = some (480, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_check_unvalidated_credit" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_check_unvalidated_credit (ossl_quic_tx_packetiser_check_unvalidated_credit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_tx_packetiser_consume_unvalidated_credit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_consume_unvalidated_credit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_consume_unvalidated_credit.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_consume_unvalidated_credit.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 480 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 480) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_consume_unvalidated_credit.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 480) (.typedef "size_t" (.int .u64))

theorem ossl_quic_tx_packetiser_consume_unvalidated_credit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "unvalidated_credit" = some (480, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_consume_unvalidated_credit" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_consume_unvalidated_credit (ossl_quic_tx_packetiser_consume_unvalidated_credit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_tx_packetiser_notify_handshake_complete`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_notify_handshake_complete_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_notify_handshake_complete.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_notify_handshake_complete.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 489 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 489) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_notify_handshake_complete.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 489) (.int .u8)

theorem ossl_quic_tx_packetiser_notify_handshake_complete_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "handshake_complete" = some (489, (.bitField (.int .u32) 1 3))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_notify_handshake_complete" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_notify_handshake_complete (ossl_quic_tx_packetiser_notify_handshake_complete_inferred_spec prog.tags) := by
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

/-- `ossl_quic_tx_packetiser_record_received_closing_bytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_record_received_closing_bytes_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_record_received_closing_bytes.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_record_received_closing_bytes.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 536 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 536) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_record_received_closing_bytes.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 536) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_tx_packetiser_record_received_closing_bytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "closing_bytes_recv" = some (536, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_record_received_closing_bytes" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_record_received_closing_bytes (ossl_quic_tx_packetiser_record_received_closing_bytes_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_tx_packetiser_schedule_handshake_done`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_schedule_handshake_done_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_schedule_handshake_done.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_schedule_handshake_done.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 488 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 488) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_schedule_handshake_done.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 488) (.int .u8)

theorem ossl_quic_tx_packetiser_schedule_handshake_done_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "want_handshake_done" = some (488, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_schedule_handshake_done" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_schedule_handshake_done (ossl_quic_tx_packetiser_schedule_handshake_done_inferred_spec prog.tags) := by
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

/-- `ossl_quic_tx_packetiser_set_ack_tx_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_set_ack_tx_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_ack_tx_cb.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_ack_tx_cb.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 712 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 704) (.fnPtr .void [(.ptr (.const_ (.typedef "OSSL_QUIC_FRAME_ACK" (.structTy "ossl_quic_frame_ack_st")))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 712) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_ack_tx_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 704) (.fnPtr .void [(.ptr (.const_ (.typedef "OSSL_QUIC_FRAME_ACK" (.structTy "ossl_quic_frame_ack_st")))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr .void)] false) ∗
    PointsToAny tags g.1 (g.2.1 + 712) (.ptr .void)

theorem ossl_quic_tx_packetiser_set_ack_tx_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "ack_tx_cb" = some (704, (.fnPtr .void [(.ptr (.const_ (.typedef "OSSL_QUIC_FRAME_ACK" (.structTy "ossl_quic_frame_ack_st")))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.ptr .void)] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "ack_tx_cb_arg" = some (712, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_set_ack_tx_cb" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_ack_tx_cb (ossl_quic_tx_packetiser_set_ack_tx_cb_inferred_spec prog.tags) := by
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

/-- `ossl_quic_tx_packetiser_set_msg_callback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_set_msg_callback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_msg_callback.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_msg_callback.retTy
  ghost := BlockId × Nat × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2 : Int))] ∧ g.2.1 + 696 < ptrDiffLimit ∧ g.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 680) (.typedef "ossl_msg_cb" (.fnPtr .void [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 696) (.ptr (.typedef "SSL" (.structTy "ssl_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_msg_callback.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 680) (.typedef "ossl_msg_cb" (.fnPtr .void [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 696) (.ptr (.typedef "SSL" (.structTy "ssl_st")))

theorem ossl_quic_tx_packetiser_set_msg_callback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "msg_callback" = some (680, (.typedef "ossl_msg_cb" (.fnPtr .void [(.int .i32), (.int .i32), (.int .i32), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "SSL" (.structTy "ssl_st"))), (.ptr .void)] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "msg_callback_ssl" = some (696, (.ptr (.typedef "SSL" (.structTy "ssl_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_set_msg_callback" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_msg_callback (ossl_quic_tx_packetiser_set_msg_callback_inferred_spec prog.tags) := by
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

/-- `ossl_quic_tx_packetiser_set_msg_callback_arg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_set_msg_callback_arg_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_msg_callback_arg.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_msg_callback_arg.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 688 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 688) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_msg_callback_arg.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 688) (.ptr .void)

theorem ossl_quic_tx_packetiser_set_msg_callback_arg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "msg_callback_arg" = some (688, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_set_msg_callback_arg" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_msg_callback_arg (ossl_quic_tx_packetiser_set_msg_callback_arg_inferred_spec prog.tags) := by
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

/-- `ossl_quic_tx_packetiser_set_protocol_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_set_protocol_version_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_protocol_version.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_protocol_version.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2] ∧ g.2.1 + 280 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 280) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_protocol_version.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 280) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem ossl_quic_tx_packetiser_set_protocol_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "args" = some (0, (.typedef "OSSL_QUIC_TX_PACKETISER_ARGS" (.structTy "ossl_quic_tx_packetiser_args_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_args_st") "protocol_version" = some (280, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_set_protocol_version" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_protocol_version (ossl_quic_tx_packetiser_set_protocol_version_inferred_spec prog.tags) := by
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

/-- `ossl_quic_tx_packetiser_set_validated`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_tx_packetiser_set_validated_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_validated.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_validated.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 480 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 480) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_validated.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 480) (.typedef "size_t" (.int .u64))

theorem ossl_quic_tx_packetiser_set_validated_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_quic_tx_packetiser_st") "unvalidated_credit" = some (480, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_quic_tx_packetiser_set_validated" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_ossl_quic_tx_packetiser_set_validated (ossl_quic_tx_packetiser_set_validated_inferred_spec prog.tags) := by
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

/-- `try_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def try_len_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_try_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_try_len.retTy
  ghost := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2 : Int))] ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2 + 0) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_try_len.retTy rv⌝ ∗
    PointsToAny tags g.2.2.2.2.2.1 (g.2.2.2.2.2.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2 + 0) (.typedef "size_t" (.int .u64))

theorem try_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "try_len" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_try_len (try_len_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, _x2, _x3, _x4, b5, o5, b6, o6⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha5
  subst _ha6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tx_helper_get_space_left`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tx_helper_get_space_left_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_tx_helper_get_space_left.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_tx_helper_get_space_left.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 52 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 52) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_tx_helper_get_space_left.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 52) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2)

theorem tx_helper_get_space_left_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tx_helper") "max_ppl" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "tx_helper") "reserve_allowed" = some (52, (.bitField (.int .u32) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "tx_helper") "bytes_appended" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "tx_helper") "reserve" = some (32, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "tx_helper_get_space_left" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_tx_helper_get_space_left (tx_helper_get_space_left_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v2, v3, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `tx_helper_unrestrict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def tx_helper_unrestrict_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_tx_helper_unrestrict.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_tx_helper_unrestrict.retTy
  ghost := BlockId × Nat × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 52 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 52) (.int .u8) (.int .u8 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_tx_helper_unrestrict.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 52) (.int .u8)

theorem tx_helper_unrestrict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "tx_helper") "reserve_allowed" = some (52, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "tx_helper_unrestrict" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_tx_helper_unrestrict (tx_helper_unrestrict_inferred_spec prog.tags) := by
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

/-- `txp_check_token_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def txp_check_token_len_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_check_token_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_check_token_len.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_check_token_len.retTy rv⌝

theorem txp_check_token_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "txp_check_token_len" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_check_token_len (txp_check_token_len_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `txp_determine_pn_len`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def txp_determine_pn_len_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_determine_pn_len.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_determine_pn_len.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_determine_pn_len.retTy rv⌝

theorem txp_determine_pn_len_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "txp_determine_pn_len" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_determine_pn_len (txp_determine_pn_len_inferred_spec prog.tags) := by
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

/-- `txp_enlink_tmp`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def txp_enlink_tmp_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_enlink_tmp.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_enlink_tmp.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "QUIC_STREAM" (.structTy "quic_stream_st"))) g.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 48) (.ptr (.typedef "QUIC_STREAM" (.structTy "quic_stream_st")))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_enlink_tmp.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "QUIC_STREAM" (.structTy "quic_stream_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 48) (.ptr (.typedef "QUIC_STREAM" (.structTy "quic_stream_st")))

theorem txp_enlink_tmp_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "txp_next" = some (48, (.ptr (.typedef "QUIC_STREAM" (.structTy "quic_stream_st"))))) :
    PCMBodyValid prog cfg ext n "txp_enlink_tmp" OpenSSL.SslQuic.QuicTxp.sourceTU_fn_txp_enlink_tmp (txp_enlink_tmp_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicTxp
