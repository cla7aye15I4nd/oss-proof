import OpenSSL.Code.ssl.quic.«quic_channel.c»
import SepLogic.PCM.AutoSegment

/-!
# `ssl/quic/quic_channel.c`: bodies proved under an inferred footprint

`ch_get_local_stream_max_ptr`, `ch_get_local_stream_next_ordinal_ptr`,
`ch_get_remote_stream_count_rxfc`, `get_stream_limit`, `min_u64_ignore_0`,
`ossl_ch_reset_rx_state`, `ossl_list_ch_head`, `ossl_list_ch_is_empty`, `ossl_list_ch_next`,
`ossl_list_ch_num`, `ossl_list_ch_prev`, `ossl_list_ch_tail`, `ossl_quic_channel_get0_demux`,
`ossl_quic_channel_get0_port`, `ossl_quic_channel_get0_ssl`, `ossl_quic_channel_get0_tls`,
`ossl_quic_channel_get_ack_delay_exponent_peer_request`,
`ossl_quic_channel_get_ack_delay_exponent_request`,
`ossl_quic_channel_get_active_conn_id_limit_peer_request`,
`ossl_quic_channel_get_active_conn_id_limit_request`, `ossl_quic_channel_get_diag_num_rx_ack`,
`ossl_quic_channel_get_disable_active_migration_peer_request`,
`ossl_quic_channel_get_disable_active_migration_request`, `ossl_quic_channel_get_init_dcid`,
`ossl_quic_channel_get_max_ack_delay_peer_request`,
`ossl_quic_channel_get_max_ack_delay_request`, `ossl_quic_channel_get_max_data_peer_request`,
`ossl_quic_channel_get_max_data_request`, `ossl_quic_channel_get_max_idle_timeout_actual`,
`ossl_quic_channel_get_max_idle_timeout_peer_request`,
`ossl_quic_channel_get_max_idle_timeout_request`,
`ossl_quic_channel_get_max_stream_data_peer_request`,
`ossl_quic_channel_get_max_stream_data_request`,
`ossl_quic_channel_get_max_streams_peer_request`, `ossl_quic_channel_get_max_streams_request`,
`ossl_quic_channel_get_max_udp_payload_size_peer_request`,
`ossl_quic_channel_get_max_udp_payload_size_request`,
`ossl_quic_channel_get_on_new_conn_id_handled`, `ossl_quic_channel_get_path_challenge_count`,
`ossl_quic_channel_get_path_response_count`, `ossl_quic_channel_get_qsm`,
`ossl_quic_channel_get_statm`, `ossl_quic_channel_have_generated_transport_params`,
`ossl_quic_channel_is_active`, `ossl_quic_channel_is_closing`, `ossl_quic_channel_is_draining`,
`ossl_quic_channel_is_handshake_complete`, `ossl_quic_channel_is_handshake_confirmed`,
`ossl_quic_channel_is_server`, `ossl_quic_channel_is_terminated`, `ossl_quic_channel_net_error`,
`ossl_quic_channel_set_incoming_stream_auto_reject`,
`ossl_quic_channel_set_txku_threshold_override`, `ossl_quic_enc_level_to_pn_space`,
`ossl_quic_pkt_type_has_version`, `ossl_quic_pkt_type_to_enc_level`, `ossl_quic_pn_valid`,
`ossl_quic_stream_is_bidi`, `ossl_quic_stream_is_server_init`, `rxku_allowed`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.SslQuicQuicChannel

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ch_get_local_stream_max_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ch_get_local_stream_max_ptr_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_local_stream_max_ptr.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_local_stream_max_ptr.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_local_stream_max_ptr.retTy rv⌝

theorem ch_get_local_stream_max_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_local_streams_uni" = some (1440, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_local_streams_bidi" = some (1432, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ch_get_local_stream_max_ptr" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_local_stream_max_ptr (ch_get_local_stream_max_ptr_inferred_spec prog.tags) := by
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

/-- `ch_get_local_stream_next_ordinal_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ch_get_local_stream_next_ordinal_ptr_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_local_stream_next_ordinal_ptr.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_local_stream_next_ordinal_ptr.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_local_stream_next_ordinal_ptr.retTy rv⌝

theorem ch_get_local_stream_next_ordinal_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "next_local_stream_ordinal_uni" = some (1504, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "next_local_stream_ordinal_bidi" = some (1496, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ch_get_local_stream_next_ordinal_ptr" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_local_stream_next_ordinal_ptr (ch_get_local_stream_next_ordinal_ptr_inferred_spec prog.tags) := by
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

/-- `ch_get_remote_stream_count_rxfc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ch_get_remote_stream_count_rxfc_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_remote_stream_count_rxfc.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_remote_stream_count_rxfc.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_remote_stream_count_rxfc.retTy rv⌝

theorem ch_get_remote_stream_count_rxfc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_streams_uni_rxfc" = some (752, (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_streams_bidi_rxfc" = some (656, (.typedef "QUIC_RXFC" (.structTy "quic_rxfc_st")))) :
    PCMBodyValid prog cfg ext n "ch_get_remote_stream_count_rxfc" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ch_get_remote_stream_count_rxfc (ch_get_remote_stream_count_rxfc_inferred_spec prog.tags) := by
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

/-- `get_stream_limit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def get_stream_limit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_get_stream_limit.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_get_stream_limit.retTy
  ghost := BitVec 32 × BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 + 1440 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 1432) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 1440) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_get_stream_limit.retTy rv⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 1432) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 1440) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)

theorem get_stream_limit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_local_streams_uni" = some (1440, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_local_streams_bidi" = some (1432, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "get_stream_limit" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_get_stream_limit (get_stream_limit_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `min_u64_ignore_0`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def min_u64_ignore_0_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_min_u64_ignore_0.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_min_u64_ignore_0.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_min_u64_ignore_0.retTy rv⌝

theorem min_u64_ignore_0_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "min_u64_ignore_0" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_min_u64_ignore_0 (min_u64_ignore_0_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_ch_reset_rx_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_ch_reset_rx_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_ch_reset_rx_state.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_ch_reset_rx_state.retTy
  ghost := BlockId × Nat × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1645 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 1643) (.int .u8) (.int .u8 g.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 1645) (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_ch_reset_rx_state.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1643) (.int .u8) ∗
    PointsToAny tags g.1 (g.2.1 + 1645) (.int .u8)

theorem ossl_ch_reset_rx_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "did_crypto_frame" = some (1643, (.bitField (.int .u32) 1 4)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "seen_path_challenge" = some (1645, (.bitField (.int .u32) 1 3))) :
    PCMBodyValid prog cfg ext n "ossl_ch_reset_rx_state" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_ch_reset_rx_state (ossl_ch_reset_rx_state_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_list_ch_head`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_ch_head_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_head.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_head.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_head.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_list_ch_head_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_ch") "alpha" = some (0, (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_ch_head" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_head (ossl_list_ch_head_inferred_spec prog.tags) := by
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

/-- `ossl_list_ch_is_empty`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_ch_is_empty_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_is_empty.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_is_empty.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_is_empty.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_ch_is_empty_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_ch") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_ch_is_empty" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_is_empty (ossl_list_ch_is_empty_inferred_spec prog.tags) := by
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

/-- `ossl_list_ch_next`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_ch_next_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_next.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_next.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_next.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_list_ch_next_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "ossl_list_ch" = some (8, (.anonStruct [("next", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st")))), ("prev", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st")))), ("prev", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))]) "next" = some (0, (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_ch_next" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_next (ossl_list_ch_next_inferred_spec prog.tags) := by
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

/-- `ossl_list_ch_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_ch_num_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_num.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_num.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_num.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ossl_list_ch_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_ch") "num_elems" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ossl_list_ch_num" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_num (ossl_list_ch_num_inferred_spec prog.tags) := by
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

/-- `ossl_list_ch_prev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_ch_prev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_prev.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_prev.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_prev.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_list_ch_prev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "ossl_list_ch" = some (8, (.anonStruct [("next", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st")))), ("prev", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("next", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st")))), ("prev", (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))]) "prev" = some (8, (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_ch_prev" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_prev (ossl_list_ch_prev_inferred_spec prog.tags) := by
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

/-- `ossl_list_ch_tail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_list_ch_tail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_tail.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_tail.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_tail.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))) g.2.2.2

theorem ossl_list_ch_tail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_list_st_ch") "omega" = some (8, (.ptr (.typedef "QUIC_CHANNEL" (.structTy "quic_channel_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_list_ch_tail" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_list_ch_tail (ossl_list_ch_tail_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get0_demux`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get0_demux_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_demux.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_demux.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "QUIC_DEMUX" (.structTy "quic_demux_st"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_demux.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "QUIC_DEMUX" (.structTy "quic_demux_st"))) g.2.2.2.2.2

theorem ossl_quic_channel_get0_demux_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "port" = some (0, (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_port_st") "demux" = some (64, (.ptr (.typedef "QUIC_DEMUX" (.structTy "quic_demux_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get0_demux" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_demux (ossl_quic_channel_get0_demux_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_get0_port`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get0_port_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_port.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_port.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_port.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))) g.2.2.2

theorem ossl_quic_channel_get0_port_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "port" = some (0, (.ptr (.typedef "QUIC_PORT" (.structTy "quic_port_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get0_port" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_port (ossl_quic_channel_get0_port_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get0_ssl`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get0_ssl_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_ssl.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_ssl.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "SSL" (.structTy "ssl_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_ssl.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "SSL" (.structTy "ssl_st"))) g.2.2.2

theorem ossl_quic_channel_get0_ssl_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tls" = some (48, (.ptr (.typedef "SSL" (.structTy "ssl_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get0_ssl" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_ssl (ossl_quic_channel_get0_ssl_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get0_tls`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get0_tls_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_tls.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_tls.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "SSL" (.structTy "ssl_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_tls.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "SSL" (.structTy "ssl_st"))) g.2.2.2

theorem ossl_quic_channel_get0_tls_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tls" = some (48, (.ptr (.typedef "SSL" (.structTy "ssl_st"))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get0_tls" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get0_tls (ossl_quic_channel_get0_tls_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_ack_delay_exponent_peer_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_ack_delay_exponent_peer_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_ack_delay_exponent_peer_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_ack_delay_exponent_peer_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1416 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1416) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_ack_delay_exponent_peer_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1416) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_get_ack_delay_exponent_peer_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_ack_delay_exp" = some (1416, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_ack_delay_exponent_peer_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_ack_delay_exponent_peer_request (ossl_quic_channel_get_ack_delay_exponent_peer_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_ack_delay_exponent_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_ack_delay_exponent_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_ack_delay_exponent_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_ack_delay_exponent_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1344 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1344) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_ack_delay_exponent_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1344) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_get_ack_delay_exponent_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_ack_delay_exp" = some (1344, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_ack_delay_exponent_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_ack_delay_exponent_request (ossl_quic_channel_get_ack_delay_exponent_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_active_conn_id_limit_peer_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_active_conn_id_limit_peer_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_active_conn_id_limit_peer_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_active_conn_id_limit_peer_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1488 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1488) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_active_conn_id_limit_peer_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1488) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_active_conn_id_limit_peer_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_active_conn_id_limit" = some (1488, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_active_conn_id_limit_peer_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_active_conn_id_limit_peer_request (ossl_quic_channel_get_active_conn_id_limit_peer_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_active_conn_id_limit_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_active_conn_id_limit_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_active_conn_id_limit_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_active_conn_id_limit_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1352 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1352) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_active_conn_id_limit_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1352) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_active_conn_id_limit_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_active_conn_id_limit" = some (1352, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_active_conn_id_limit_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_active_conn_id_limit_request (ossl_quic_channel_get_active_conn_id_limit_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_diag_num_rx_ack`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_diag_num_rx_ack_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_diag_num_rx_ack.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_diag_num_rx_ack.retTy
  ghost := BlockId × Nat × Frac × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1418 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1418) g.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_diag_num_rx_ack.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1418) g.2.2.1 (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2.2)

theorem ossl_quic_channel_get_diag_num_rx_ack_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "diag_num_rx_ack" = some (1418, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_diag_num_rx_ack" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_diag_num_rx_ack (ossl_quic_channel_get_diag_num_rx_ack_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_disable_active_migration_peer_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_disable_active_migration_peer_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_disable_active_migration_peer_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_disable_active_migration_peer_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1417 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1417) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_disable_active_migration_peer_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1417) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_get_disable_active_migration_peer_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_disable_active_migration" = some (1417, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_disable_active_migration_peer_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_disable_active_migration_peer_request (ossl_quic_channel_get_disable_active_migration_peer_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_disable_active_migration_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_disable_active_migration_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_disable_active_migration_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_disable_active_migration_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1345 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1345) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_disable_active_migration_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1345) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_get_disable_active_migration_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_disable_active_migration" = some (1345, (.int .u8))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_disable_active_migration_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_disable_active_migration_request (ossl_quic_channel_get_disable_active_migration_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_init_dcid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_channel_get_init_dcid_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_init_dcid.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_init_dcid.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_init_dcid.retTy rv⌝

theorem ossl_quic_channel_get_init_dcid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "init_dcid" = some (1144, (.typedef "QUIC_CONN_ID" (.structTy "quic_conn_id_st")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_init_dcid" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_init_dcid (ossl_quic_channel_get_init_dcid_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_max_ack_delay_peer_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_ack_delay_peer_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_ack_delay_peer_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_ack_delay_peer_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1408 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1408) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_ack_delay_peer_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1408) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_max_ack_delay_peer_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_max_ack_delay" = some (1408, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_ack_delay_peer_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_ack_delay_peer_request (ossl_quic_channel_get_max_ack_delay_peer_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_max_ack_delay_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_ack_delay_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_ack_delay_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_ack_delay_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1336 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1336) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_ack_delay_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1336) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_max_ack_delay_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_max_ack_delay" = some (1336, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_ack_delay_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_ack_delay_request (ossl_quic_channel_get_max_ack_delay_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_max_data_peer_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_data_peer_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_data_peer_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_data_peer_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1360 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1360) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_data_peer_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1360) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_max_data_peer_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_init_max_data" = some (1360, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_data_peer_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_data_peer_request (ossl_quic_channel_get_max_data_peer_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_max_data_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_data_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_data_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_data_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1288 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1288) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_data_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1288) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_max_data_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_init_max_data" = some (1288, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_data_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_data_request (ossl_quic_channel_get_max_data_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_max_idle_timeout_actual`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_idle_timeout_actual_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_actual.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_actual.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1464 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1464) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_actual.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1464) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_max_idle_timeout_actual_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_idle_timeout" = some (1464, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_idle_timeout_actual" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_actual (ossl_quic_channel_get_max_idle_timeout_actual_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_max_idle_timeout_peer_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_idle_timeout_peer_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_peer_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_peer_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1456 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1456) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_peer_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1456) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_max_idle_timeout_peer_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_idle_timeout_remote_req" = some (1456, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_idle_timeout_peer_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_peer_request (ossl_quic_channel_get_max_idle_timeout_peer_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_max_idle_timeout_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_idle_timeout_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1448 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1448) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1448) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_max_idle_timeout_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "max_idle_timeout_local_req" = some (1448, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_idle_timeout_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_idle_timeout_request (ossl_quic_channel_get_max_idle_timeout_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_max_stream_data_peer_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_stream_data_peer_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_stream_data_peer_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_stream_data_peer_request.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 + 1384 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1368) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1376) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1384) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_stream_data_peer_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1368) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1376) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1384) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)

theorem ossl_quic_channel_get_max_stream_data_peer_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_init_max_stream_data_uni" = some (1384, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_init_max_stream_data_bidi_remote" = some (1376, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_init_max_stream_data_bidi_local" = some (1368, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_stream_data_peer_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_stream_data_peer_request (ossl_quic_channel_get_max_stream_data_peer_request_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v2, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_get_max_stream_data_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_stream_data_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_stream_data_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_stream_data_request.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 + 1312 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1296) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1304) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1312) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_stream_data_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1296) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1304) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1312) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)

theorem ossl_quic_channel_get_max_stream_data_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_init_max_stream_data_uni" = some (1312, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_init_max_stream_data_bidi_remote" = some (1304, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_init_max_stream_data_bidi_local" = some (1296, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_stream_data_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_stream_data_request (ossl_quic_channel_get_max_stream_data_request_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v2, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_get_max_streams_peer_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_streams_peer_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_streams_peer_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_streams_peer_request.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 1400 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1392) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1400) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_streams_peer_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1392) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1400) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)

theorem ossl_quic_channel_get_max_streams_peer_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_init_max_streams_uni" = some (1400, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_init_max_streams_bidi" = some (1392, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_streams_peer_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_streams_peer_request (ossl_quic_channel_get_max_streams_peer_request_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_get_max_streams_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_streams_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_streams_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_streams_request.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 1328 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1320) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1328) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_streams_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1320) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1328) g.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)

theorem ossl_quic_channel_get_max_streams_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_init_max_streams_uni" = some (1328, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_init_max_streams_bidi" = some (1320, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_streams_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_streams_request (ossl_quic_channel_get_max_streams_request_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_get_max_udp_payload_size_peer_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_udp_payload_size_peer_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_udp_payload_size_peer_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_udp_payload_size_peer_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1472 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1472) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_udp_payload_size_peer_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1472) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_max_udp_payload_size_peer_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rx_max_udp_payload_size" = some (1472, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_udp_payload_size_peer_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_udp_payload_size_peer_request (ossl_quic_channel_get_max_udp_payload_size_peer_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_max_udp_payload_size_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_max_udp_payload_size_request_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_udp_payload_size_request.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_udp_payload_size_request.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1480 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1480) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_udp_payload_size_request.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1480) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_max_udp_payload_size_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "tx_max_udp_payload_size" = some (1480, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_max_udp_payload_size_request" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_max_udp_payload_size_request (ossl_quic_channel_get_max_udp_payload_size_request_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_on_new_conn_id_handled`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_on_new_conn_id_handled_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_on_new_conn_id_handled.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_on_new_conn_id_handled.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1704 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1704) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_on_new_conn_id_handled.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1704) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2)

theorem ossl_quic_channel_get_on_new_conn_id_handled_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "on_new_conn_id_handled" = some (1704, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_on_new_conn_id_handled" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_on_new_conn_id_handled (ossl_quic_channel_get_on_new_conn_id_handled_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_path_challenge_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_path_challenge_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_path_challenge_count.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_path_challenge_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1692 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1692) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_path_challenge_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1692) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ossl_quic_channel_get_path_challenge_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "path_challenge_rx" = some (1692, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_path_challenge_count" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_path_challenge_count (ossl_quic_channel_get_path_challenge_count_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_path_response_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_get_path_response_count_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_path_response_count.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_path_response_count.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1696 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1696) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_path_response_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1696) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ossl_quic_channel_get_path_response_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "path_response_tx" = some (1696, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_path_response_count" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_path_response_count (ossl_quic_channel_get_path_response_count_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_qsm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_channel_get_qsm_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_qsm.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_qsm.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_qsm.retTy rv⌝

theorem ossl_quic_channel_get_qsm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "qsm" = some (848, (.typedef "QUIC_STREAM_MAP" (.structTy "quic_stream_map_st")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_qsm" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_qsm (ossl_quic_channel_get_qsm_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_get_statm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_channel_get_statm_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_statm.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_statm.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_statm.retTy rv⌝

theorem ossl_quic_channel_get_statm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "statm" = some (992, (.typedef "OSSL_STATM" (.structTy "ossl_statm_st")))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_get_statm" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_get_statm (ossl_quic_channel_get_statm_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_have_generated_transport_params`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_have_generated_transport_params_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_have_generated_transport_params.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_have_generated_transport_params.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1641 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_have_generated_transport_params.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_have_generated_transport_params_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "got_local_transport_params" = some (1641, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_have_generated_transport_params" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_have_generated_transport_params (ossl_quic_channel_have_generated_transport_params_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_is_active`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_is_active_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_active.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_active.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1640 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_active.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_is_active_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "state" = some (1640, (.bitField (.int .u32) 3 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_is_active" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_active (ossl_quic_channel_is_active_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_is_closing`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_is_closing_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_closing.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_closing.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1640 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_closing.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_is_closing_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "state" = some (1640, (.bitField (.int .u32) 3 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_is_closing" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_closing (ossl_quic_channel_is_closing_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_is_draining`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_is_draining_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_draining.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_draining.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1640 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_draining.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_is_draining_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "state" = some (1640, (.bitField (.int .u32) 3 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_is_draining" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_draining (ossl_quic_channel_is_draining_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_is_handshake_complete`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_is_handshake_complete_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_handshake_complete.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_handshake_complete.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1641 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_handshake_complete.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_is_handshake_complete_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "handshake_complete" = some (1641, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_is_handshake_complete" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_handshake_complete (ossl_quic_channel_is_handshake_complete_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_is_handshake_confirmed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_is_handshake_confirmed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_handshake_confirmed.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_handshake_confirmed.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1641 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_handshake_confirmed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_is_handshake_confirmed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "handshake_confirmed" = some (1641, (.bitField (.int .u32) 1 2))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_is_handshake_confirmed" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_handshake_confirmed (ossl_quic_channel_is_handshake_confirmed_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_is_server`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_is_server_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_server.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_server.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1643 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1643) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_server.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1643) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_is_server_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "is_server" = some (1643, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_is_server" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_server (ossl_quic_channel_is_server_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_is_terminated`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_is_terminated_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_terminated.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_terminated.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1640 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_terminated.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1640) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_is_terminated_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "state" = some (1640, (.bitField (.int .u32) 3 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_is_terminated" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_is_terminated (ossl_quic_channel_is_terminated_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_net_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_net_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_net_error.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_net_error.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1644 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1644) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_net_error.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1644) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_channel_net_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "net_error" = some (1644, (.bitField (.int .u32) 1 5))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_net_error" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_net_error (ossl_quic_channel_net_error_inferred_spec prog.tags) := by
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

/-- `ossl_quic_channel_set_incoming_stream_auto_reject`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_set_incoming_stream_auto_reject_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_incoming_stream_auto_reject.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_incoming_stream_auto_reject.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 + 1643 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1528) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToRW tags g.1 (g.2.1 + 1643) (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_incoming_stream_auto_reject.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1528) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 1643) (.int .u8)

theorem ossl_quic_channel_set_incoming_stream_auto_reject_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "incoming_stream_auto_reject" = some (1643, (.bitField (.int .u32) 1 6)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "incoming_stream_auto_reject_aec" = some (1528, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_set_incoming_stream_auto_reject" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_incoming_stream_auto_reject (ossl_quic_channel_set_incoming_stream_auto_reject_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_channel_set_txku_threshold_override`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_channel_set_txku_threshold_override_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_txku_threshold_override.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_txku_threshold_override.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 + 1536 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1536) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_txku_threshold_override.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 1536) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem ossl_quic_channel_set_txku_threshold_override_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "txku_threshold_override" = some (1536, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ossl_quic_channel_set_txku_threshold_override" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_channel_set_txku_threshold_override (ossl_quic_channel_set_txku_threshold_override_inferred_spec prog.tags) := by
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

/-- `ossl_quic_enc_level_to_pn_space`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_enc_level_to_pn_space_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_enc_level_to_pn_space.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_enc_level_to_pn_space.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_enc_level_to_pn_space.retTy rv⌝

theorem ossl_quic_enc_level_to_pn_space_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "QUIC_PN_SPACE_INITIAL" = some 0)
    (hgl0 : (prog.fnStatics "ossl_quic_enc_level_to_pn_space" ++ prog.globalEnv).lookup "QUIC_PN_SPACE_INITIAL" = none)
    (hen1 : enumConst? prog.tags "QUIC_PN_SPACE_HANDSHAKE" = some 1)
    (hgl1 : (prog.fnStatics "ossl_quic_enc_level_to_pn_space" ++ prog.globalEnv).lookup "QUIC_PN_SPACE_HANDSHAKE" = none)
    (hen2 : enumConst? prog.tags "QUIC_PN_SPACE_APP" = some 2)
    (hgl2 : (prog.fnStatics "ossl_quic_enc_level_to_pn_space" ++ prog.globalEnv).lookup "QUIC_PN_SPACE_APP" = none) :
    PCMBodyValid prog cfg ext n "ossl_quic_enc_level_to_pn_space" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_enc_level_to_pn_space (ossl_quic_enc_level_to_pn_space_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_pkt_type_has_version`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_pkt_type_has_version_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pkt_type_has_version.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pkt_type_has_version.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pkt_type_has_version.retTy rv⌝

theorem ossl_quic_pkt_type_has_version_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_pkt_type_has_version" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pkt_type_has_version (ossl_quic_pkt_type_has_version_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_pkt_type_to_enc_level`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_pkt_type_to_enc_level_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pkt_type_to_enc_level.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pkt_type_to_enc_level.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pkt_type_to_enc_level.retTy rv⌝

theorem ossl_quic_pkt_type_to_enc_level_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "QUIC_ENC_LEVEL_INITIAL" = some 0)
    (hgl0 : (prog.fnStatics "ossl_quic_pkt_type_to_enc_level" ++ prog.globalEnv).lookup "QUIC_ENC_LEVEL_INITIAL" = none)
    (hen1 : enumConst? prog.tags "QUIC_ENC_LEVEL_HANDSHAKE" = some 2)
    (hgl1 : (prog.fnStatics "ossl_quic_pkt_type_to_enc_level" ++ prog.globalEnv).lookup "QUIC_ENC_LEVEL_HANDSHAKE" = none)
    (hen2 : enumConst? prog.tags "QUIC_ENC_LEVEL_0RTT" = some 1)
    (hgl2 : (prog.fnStatics "ossl_quic_pkt_type_to_enc_level" ++ prog.globalEnv).lookup "QUIC_ENC_LEVEL_0RTT" = none)
    (hen3 : enumConst? prog.tags "QUIC_ENC_LEVEL_1RTT" = some 3)
    (hgl3 : (prog.fnStatics "ossl_quic_pkt_type_to_enc_level" ++ prog.globalEnv).lookup "QUIC_ENC_LEVEL_1RTT" = none)
    (hen4 : enumConst? prog.tags "QUIC_ENC_LEVEL_NUM" = some 4)
    (hgl4 : (prog.fnStatics "ossl_quic_pkt_type_to_enc_level" ++ prog.globalEnv).lookup "QUIC_ENC_LEVEL_NUM" = none) :
    PCMBodyValid prog cfg ext n "ossl_quic_pkt_type_to_enc_level" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pkt_type_to_enc_level (ossl_quic_pkt_type_to_enc_level_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_pn_valid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_quic_pn_valid_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pn_valid.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pn_valid.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pn_valid.retTy rv⌝

theorem ossl_quic_pn_valid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_quic_pn_valid" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_pn_valid (ossl_quic_pn_valid_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_quic_stream_is_bidi`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_is_bidi_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_stream_is_bidi.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_stream_is_bidi.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_stream_is_bidi.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_stream_is_bidi_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "type" = some (256, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_is_bidi" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_stream_is_bidi (ossl_quic_stream_is_bidi_inferred_spec prog.tags) := by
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

/-- `ossl_quic_stream_is_server_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ossl_quic_stream_is_server_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_stream_is_server_init.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_stream_is_server_init.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 256 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_stream_is_server_init.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 256) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem ossl_quic_stream_is_server_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_stream_st") "type" = some (256, (.bitField (.int .u32) 8 0))) :
    PCMBodyValid prog cfg ext n "ossl_quic_stream_is_server_init" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_ossl_quic_stream_is_server_init (ossl_quic_stream_is_server_init_inferred_spec prog.tags) := by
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

/-- `rxku_allowed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def rxku_allowed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_rxku_allowed.params.map (·.ty)
  retTy := OpenSSL.SslQuic.QuicChannel.sourceTU_fn_rxku_allowed.retTy
  ghost := BlockId × Nat × Frac × BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 1644 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1644) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.SslQuic.QuicChannel.sourceTU_fn_rxku_allowed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 1641) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 1644) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2)

theorem rxku_allowed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "quic_channel_st") "handshake_confirmed" = some (1641, (.bitField (.int .u32) 1 2)))
    (hfl1 : fieldLayout? prog.tags (.structTy "quic_channel_st") "rxku_pending_confirm" = some (1644, (.bitField (.int .u32) 1 2))) :
    PCMBodyValid prog cfg ext n "rxku_allowed" OpenSSL.SslQuic.QuicChannel.sourceTU_fn_rxku_allowed (rxku_allowed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.SslQuicQuicChannel
