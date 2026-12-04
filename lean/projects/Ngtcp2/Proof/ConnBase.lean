import Ngtcp2.Proof.Structs

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM Ngtcp2.Spec
open Ngtcp2 Ngtcp2.Proof.PCM Ngtcp2.Proof.Leaf Ngtcp2.Proof.LoopFreeTerm

/-! # Shared Infrastructure for `ngtcp2_conn.c` Proofs (59 public APIs) -/

/-! ## 1. O(1) `Conn.sourceTU` Function, Proto, Global-Env, and Enum Lookups -/

def connFnList : List (String × FnDef) := [
  ("ngtcp2_ringbuf_len", Conn.sourceTU_fn_ngtcp2_ringbuf_len), ("ngtcp2_buf_left", Conn.sourceTU_fn_ngtcp2_buf_left), ("ngtcp2_max_long_long_int", Conn.sourceTU_fn_ngtcp2_max_long_long_int), ("ngtcp2_max_long_int", Conn.sourceTU_fn_ngtcp2_max_long_int),
  ("ngtcp2_max_int", Conn.sourceTU_fn_ngtcp2_max_int), ("ngtcp2_max_short_int", Conn.sourceTU_fn_ngtcp2_max_short_int), ("ngtcp2_max_signed_char", Conn.sourceTU_fn_ngtcp2_max_signed_char), ("ngtcp2_max_char", Conn.sourceTU_fn_ngtcp2_max_char),
  ("ngtcp2_max_unsigned_long_long_int", Conn.sourceTU_fn_ngtcp2_max_unsigned_long_long_int), ("ngtcp2_max_unsigned_long_int", Conn.sourceTU_fn_ngtcp2_max_unsigned_long_int), ("ngtcp2_max_unsigned_int", Conn.sourceTU_fn_ngtcp2_max_unsigned_int), ("ngtcp2_max_unsigned_short_int", Conn.sourceTU_fn_ngtcp2_max_unsigned_short_int),
  ("ngtcp2_max_unsigned_char", Conn.sourceTU_fn_ngtcp2_max_unsigned_char), ("ngtcp2_min_long_long_int", Conn.sourceTU_fn_ngtcp2_min_long_long_int), ("ngtcp2_min_long_int", Conn.sourceTU_fn_ngtcp2_min_long_int), ("ngtcp2_min_int", Conn.sourceTU_fn_ngtcp2_min_int),
  ("ngtcp2_min_short_int", Conn.sourceTU_fn_ngtcp2_min_short_int), ("ngtcp2_min_signed_char", Conn.sourceTU_fn_ngtcp2_min_signed_char), ("ngtcp2_min_char", Conn.sourceTU_fn_ngtcp2_min_char), ("ngtcp2_min_unsigned_long_long_int", Conn.sourceTU_fn_ngtcp2_min_unsigned_long_long_int),
  ("ngtcp2_min_unsigned_long_int", Conn.sourceTU_fn_ngtcp2_min_unsigned_long_int), ("ngtcp2_min_unsigned_int", Conn.sourceTU_fn_ngtcp2_min_unsigned_int), ("ngtcp2_min_unsigned_short_int", Conn.sourceTU_fn_ngtcp2_min_unsigned_short_int), ("ngtcp2_min_unsigned_char", Conn.sourceTU_fn_ngtcp2_min_unsigned_char),
  ("ngtcp2_objalloc_ksl_blk_init", Conn.sourceTU_fn_ngtcp2_objalloc_ksl_blk_init), ("ngtcp2_objalloc_ksl_blk_release", Conn.sourceTU_fn_ngtcp2_objalloc_ksl_blk_release), ("ngtcp2_ksl_blk_nth_key", Conn.sourceTU_fn_ngtcp2_ksl_blk_nth_key), ("ngtcp2_ksl_it_get", Conn.sourceTU_fn_ngtcp2_ksl_it_get),
  ("ngtcp2_ksl_it_next", Conn.sourceTU_fn_ngtcp2_ksl_it_next), ("ngtcp2_ksl_it_end", Conn.sourceTU_fn_ngtcp2_ksl_it_end), ("ngtcp2_ksl_it_key", Conn.sourceTU_fn_ngtcp2_ksl_it_key), ("ngtcp2_ksl_range_compar", Conn.sourceTU_fn_ngtcp2_ksl_range_compar),
  ("ngtcp2_ksl_range_exclusive_compar", Conn.sourceTU_fn_ngtcp2_ksl_range_exclusive_compar), ("ngtcp2_ksl_uint64_less", Conn.sourceTU_fn_ngtcp2_ksl_uint64_less), ("ngtcp2_ksl_int64_greater", Conn.sourceTU_fn_ngtcp2_ksl_int64_greater), ("ngtcp2_static_ringbuf_acks_init", Conn.sourceTU_fn_ngtcp2_static_ringbuf_acks_init),
  ("ngtcp2_objalloc_rtb_entry_init", Conn.sourceTU_fn_ngtcp2_objalloc_rtb_entry_init), ("ngtcp2_objalloc_rtb_entry_release", Conn.sourceTU_fn_ngtcp2_objalloc_rtb_entry_release), ("ngtcp2_fmt_hex_init", Conn.sourceTU_fn_ngtcp2_fmt_hex_init), ("ngtcp2_fmt_hex_signed_init", Conn.sourceTU_fn_ngtcp2_fmt_hex_signed_init),
  ("ngtcp2_fmt_hex_long_int_init", Conn.sourceTU_fn_ngtcp2_fmt_hex_long_int_init), ("ngtcp2_fmt_hex_int_init", Conn.sourceTU_fn_ngtcp2_fmt_hex_int_init), ("ngtcp2_fmt_hex_short_int_init", Conn.sourceTU_fn_ngtcp2_fmt_hex_short_int_init), ("ngtcp2_fmt_hex_signed_char_init", Conn.sourceTU_fn_ngtcp2_fmt_hex_signed_char_init),
  ("ngtcp2_fmt_hex_char_init", Conn.sourceTU_fn_ngtcp2_fmt_hex_char_init), ("ngtcp2_fmt_hexw_init", Conn.sourceTU_fn_ngtcp2_fmt_hexw_init), ("ngtcp2_fmt_hexw_signed_init", Conn.sourceTU_fn_ngtcp2_fmt_hexw_signed_init), ("ngtcp2_fmt_hexw_long_int_init", Conn.sourceTU_fn_ngtcp2_fmt_hexw_long_int_init),
  ("ngtcp2_fmt_hexw_int_init", Conn.sourceTU_fn_ngtcp2_fmt_hexw_int_init), ("ngtcp2_fmt_hexw_short_int_init", Conn.sourceTU_fn_ngtcp2_fmt_hexw_short_int_init), ("ngtcp2_fmt_hexw_signed_char_init", Conn.sourceTU_fn_ngtcp2_fmt_hexw_signed_char_init), ("ngtcp2_fmt_hexw_char_init", Conn.sourceTU_fn_ngtcp2_fmt_hexw_char_init),
  ("uintw", Conn.sourceTU_fn_uintw), ("bhex", Conn.sourceTU_fn_bhex), ("ascii", Conn.sourceTU_fn_ascii), ("ngtcp2_log_event_str", Conn.sourceTU_fn_ngtcp2_log_event_str),
  ("ngtcp2_static_ringbuf_pv_ents_init", Conn.sourceTU_fn_ngtcp2_static_ringbuf_pv_ents_init), ("ngtcp2_static_ringbuf_dcid_bound_init", Conn.sourceTU_fn_ngtcp2_static_ringbuf_dcid_bound_init), ("ngtcp2_static_ringbuf_dcid_unused_init", Conn.sourceTU_fn_ngtcp2_static_ringbuf_dcid_unused_init), ("ngtcp2_static_ringbuf_dcid_retired_init", Conn.sourceTU_fn_ngtcp2_static_ringbuf_dcid_retired_init),
  ("ngtcp2_static_ringbuf_path_challenge_init", Conn.sourceTU_fn_ngtcp2_static_ringbuf_path_challenge_init), ("ngtcp2_static_ringbuf_path_history_init", Conn.sourceTU_fn_ngtcp2_static_ringbuf_path_history_init), ("ngtcp2_objalloc_strm_init", Conn.sourceTU_fn_ngtcp2_objalloc_strm_init), ("ngtcp2_objalloc_strm_release", Conn.sourceTU_fn_ngtcp2_objalloc_strm_release),
  ("ngtcp2_get_varint", Conn.sourceTU_fn_ngtcp2_get_varint), ("ngtcp2_vec_end", Conn.sourceTU_fn_ngtcp2_vec_end), ("ngtcp2_vec_drop", Conn.sourceTU_fn_ngtcp2_vec_drop), ("ngtcp2_tstamp_elapsed", Conn.sourceTU_fn_ngtcp2_tstamp_elapsed),
  ("ngtcp2_tstamp_not_elapsed", Conn.sourceTU_fn_ngtcp2_tstamp_not_elapsed), ("ngtcp2_objalloc_frame_chain_init", Conn.sourceTU_fn_ngtcp2_objalloc_frame_chain_init), ("ngtcp2_objalloc_frame_chain_release", Conn.sourceTU_fn_ngtcp2_objalloc_frame_chain_release), ("ngtcp2_objalloc_strm_get", Conn.sourceTU_fn_ngtcp2_objalloc_strm_get),
  ("ngtcp2_objalloc_strm_len_get", Conn.sourceTU_fn_ngtcp2_objalloc_strm_len_get), ("conn_local_stream", Conn.sourceTU_fn_conn_local_stream), ("bidi_stream", Conn.sourceTU_fn_bidi_stream), ("conn_update_timestamp", Conn.sourceTU_fn_conn_update_timestamp),
  ("conn_is_tls_handshake_completed", Conn.sourceTU_fn_conn_is_tls_handshake_completed), ("conn_call_recv_client_initial", Conn.sourceTU_fn_conn_call_recv_client_initial), ("conn_call_handshake_completed", Conn.sourceTU_fn_conn_call_handshake_completed), ("conn_call_recv_stream_data", Conn.sourceTU_fn_conn_call_recv_stream_data),
  ("conn_call_recv_crypto_data", Conn.sourceTU_fn_conn_call_recv_crypto_data), ("conn_call_stream_open", Conn.sourceTU_fn_conn_call_stream_open), ("conn_call_stream_close", Conn.sourceTU_fn_conn_call_stream_close), ("conn_call_stream_reset", Conn.sourceTU_fn_conn_call_stream_reset),
  ("conn_call_recv_stop_sending", Conn.sourceTU_fn_conn_call_recv_stop_sending), ("conn_call_extend_max_local_streams_bidi", Conn.sourceTU_fn_conn_call_extend_max_local_streams_bidi), ("conn_call_extend_max_local_streams_uni", Conn.sourceTU_fn_conn_call_extend_max_local_streams_uni), ("conn_call_get_new_connection_id", Conn.sourceTU_fn_conn_call_get_new_connection_id),
  ("conn_call_remove_connection_id", Conn.sourceTU_fn_conn_call_remove_connection_id), ("conn_call_begin_path_validation", Conn.sourceTU_fn_conn_call_begin_path_validation), ("conn_call_path_validation", Conn.sourceTU_fn_conn_call_path_validation), ("conn_call_select_preferred_addr", Conn.sourceTU_fn_conn_call_select_preferred_addr),
  ("conn_call_extend_max_remote_streams_bidi", Conn.sourceTU_fn_conn_call_extend_max_remote_streams_bidi), ("conn_call_extend_max_remote_streams_uni", Conn.sourceTU_fn_conn_call_extend_max_remote_streams_uni), ("conn_call_extend_max_stream_data", Conn.sourceTU_fn_conn_call_extend_max_stream_data), ("conn_call_extend_max_data", Conn.sourceTU_fn_conn_call_extend_max_data),
  ("conn_call_dcid_status", Conn.sourceTU_fn_conn_call_dcid_status), ("conn_call_activate_dcid", Conn.sourceTU_fn_conn_call_activate_dcid), ("conn_call_deactivate_dcid", Conn.sourceTU_fn_conn_call_deactivate_dcid), ("ngtcp2_conn_start_dcid_status", Conn.sourceTU_fn_ngtcp2_conn_start_dcid_status),
  ("conn_call_stream_stop_sending", Conn.sourceTU_fn_conn_call_stream_stop_sending), ("conn_call_delete_crypto_aead_ctx", Conn.sourceTU_fn_conn_call_delete_crypto_aead_ctx), ("conn_call_delete_crypto_cipher_ctx", Conn.sourceTU_fn_conn_call_delete_crypto_cipher_ctx), ("conn_call_client_initial", Conn.sourceTU_fn_conn_call_client_initial),
  ("conn_call_get_path_challenge_data", Conn.sourceTU_fn_conn_call_get_path_challenge_data), ("conn_call_recv_version_negotiation", Conn.sourceTU_fn_conn_call_recv_version_negotiation), ("conn_call_recv_retry", Conn.sourceTU_fn_conn_call_recv_retry), ("conn_call_recv_stateless_reset", Conn.sourceTU_fn_conn_call_recv_stateless_reset),
  ("conn_call_recv_new_token", Conn.sourceTU_fn_conn_call_recv_new_token), ("conn_call_handshake_confirmed", Conn.sourceTU_fn_conn_call_handshake_confirmed), ("conn_call_recv_datagram", Conn.sourceTU_fn_conn_call_recv_datagram), ("conn_call_update_key", Conn.sourceTU_fn_conn_call_update_key),
  ("conn_call_version_negotiation", Conn.sourceTU_fn_conn_call_version_negotiation), ("conn_call_recv_rx_key", Conn.sourceTU_fn_conn_call_recv_rx_key), ("conn_call_recv_tx_key", Conn.sourceTU_fn_conn_call_recv_tx_key), ("pktns_init", Conn.sourceTU_fn_pktns_init),
  ("pktns_new", Conn.sourceTU_fn_pktns_new), ("cycle_less", Conn.sourceTU_fn_cycle_less), ("delete_buffed_pkts", Conn.sourceTU_fn_delete_buffed_pkts), ("delete_buf_chain", Conn.sourceTU_fn_delete_buf_chain),
  ("pktns_free", Conn.sourceTU_fn_pktns_free), ("pktns_del", Conn.sourceTU_fn_pktns_del), ("cid_less", Conn.sourceTU_fn_cid_less), ("ksl_cid_less_search", Conn.sourceTU_fn_ksl_cid_less_search),
  ("retired_ts_less", Conn.sourceTU_fn_retired_ts_less), ("conn_reset_conn_stat_cc", Conn.sourceTU_fn_conn_reset_conn_stat_cc), ("reset_conn_stat_recovery", Conn.sourceTU_fn_reset_conn_stat_recovery), ("conn_reset_conn_stat", Conn.sourceTU_fn_conn_reset_conn_stat),
  ("delete_scid", Conn.sourceTU_fn_delete_scid), ("compute_pto", Conn.sourceTU_fn_compute_pto), ("conn_compute_initial_pto", Conn.sourceTU_fn_conn_compute_initial_pto), ("ngtcp2_conn_compute_pto", Conn.sourceTU_fn_ngtcp2_conn_compute_pto),
  ("conn_compute_pv_timeout_pto", Conn.sourceTU_fn_conn_compute_pv_timeout_pto), ("conn_compute_pv_timeout", Conn.sourceTU_fn_conn_compute_pv_timeout), ("conn_handle_tx_ecn", Conn.sourceTU_fn_conn_handle_tx_ecn), ("conn_reset_ecn_validation_state", Conn.sourceTU_fn_conn_reset_ecn_validation_state),
  ("available_versions_init", Conn.sourceTU_fn_available_versions_init), ("conn_set_local_transport_params", Conn.sourceTU_fn_conn_set_local_transport_params), ("conn_has_retained_lost_pkts", Conn.sourceTU_fn_conn_has_retained_lost_pkts), ("pktns_has_pending_transmission", Conn.sourceTU_fn_pktns_has_pending_transmission),
  ("conn_update_skip_pkt", Conn.sourceTU_fn_conn_update_skip_pkt), ("conn_handle_skip_pkt", Conn.sourceTU_fn_conn_handle_skip_pkt), ("buflen_align", Conn.sourceTU_fn_buflen_align), ("buf_align", Conn.sourceTU_fn_buf_align),
  ("buf_advance", Conn.sourceTU_fn_buf_advance), ("conn_new", Conn.sourceTU_fn_conn_new), ("ngtcp2_conn_client_new_versioned", Conn.sourceTU_fn_ngtcp2_conn_client_new_versioned), ("ngtcp2_conn_server_new_versioned", Conn.sourceTU_fn_ngtcp2_conn_server_new_versioned),
  ("conn_fc_credits", Conn.sourceTU_fn_conn_fc_credits), ("conn_enforce_flow_control", Conn.sourceTU_fn_conn_enforce_flow_control), ("delete_strms_each", Conn.sourceTU_fn_delete_strms_each), ("conn_vneg_crypto_free", Conn.sourceTU_fn_conn_vneg_crypto_free),
  ("ngtcp2_conn_del", Conn.sourceTU_fn_ngtcp2_conn_del), ("conn_compute_ack_delay", Conn.sourceTU_fn_conn_compute_ack_delay), ("conn_ppe_write_frame_hd_log", Conn.sourceTU_fn_conn_ppe_write_frame_hd_log), ("conn_ppe_write_frame", Conn.sourceTU_fn_conn_ppe_write_frame),
  ("conn_on_pkt_sent", Conn.sourceTU_fn_conn_on_pkt_sent), ("pktns_select_pkt_numlen", Conn.sourceTU_fn_pktns_select_pkt_numlen), ("conn_cwnd_is_zero", Conn.sourceTU_fn_conn_cwnd_is_zero), ("conn_retry_early_payloadlen", Conn.sourceTU_fn_conn_retry_early_payloadlen),
  ("conn_verify_dcid", Conn.sourceTU_fn_conn_verify_dcid), ("conn_can_send_next_pkt", Conn.sourceTU_fn_conn_can_send_next_pkt), ("conn_should_pad_pkt", Conn.sourceTU_fn_conn_should_pad_pkt), ("conn_restart_timer_on_write", Conn.sourceTU_fn_conn_restart_timer_on_write),
  ("conn_restart_timer_on_read", Conn.sourceTU_fn_conn_restart_timer_on_read), ("conn_keep_alive_enabled", Conn.sourceTU_fn_conn_keep_alive_enabled), ("conn_keep_alive_expired", Conn.sourceTU_fn_conn_keep_alive_expired), ("conn_keep_alive_expiry", Conn.sourceTU_fn_conn_keep_alive_expiry),
  ("conn_cancel_expired_keep_alive_timer", Conn.sourceTU_fn_conn_cancel_expired_keep_alive_timer), ("conn_update_keep_alive_last_ts", Conn.sourceTU_fn_conn_update_keep_alive_last_ts), ("ngtcp2_conn_set_keep_alive_timeout", Conn.sourceTU_fn_ngtcp2_conn_set_keep_alive_timeout), ("conn_cancel_expired_pkt_tx_timer", Conn.sourceTU_fn_conn_cancel_expired_pkt_tx_timer),
  ("conn_pacing_pkt_tx_allowed", Conn.sourceTU_fn_conn_pacing_pkt_tx_allowed), ("conn_pkt_flags", Conn.sourceTU_fn_conn_pkt_flags), ("conn_pkt_flags_long", Conn.sourceTU_fn_conn_pkt_flags_long), ("conn_pkt_flags_short", Conn.sourceTU_fn_conn_pkt_flags_short),
  ("conn_cut_crypto_frame", Conn.sourceTU_fn_conn_cut_crypto_frame), ("conn_crumble_initial_crypto", Conn.sourceTU_fn_conn_crumble_initial_crypto), ("conn_dgram_padding", Conn.sourceTU_fn_conn_dgram_padding), ("conn_write_handshake_pkt", Conn.sourceTU_fn_conn_write_handshake_pkt),
  ("conn_write_ack_pkt", Conn.sourceTU_fn_conn_write_ack_pkt), ("conn_discard_pktns", Conn.sourceTU_fn_conn_discard_pktns), ("ngtcp2_conn_discard_initial_state", Conn.sourceTU_fn_ngtcp2_conn_discard_initial_state), ("ngtcp2_conn_discard_handshake_state", Conn.sourceTU_fn_ngtcp2_conn_discard_handshake_state),
  ("conn_discard_early_key", Conn.sourceTU_fn_conn_discard_early_key), ("conn_write_handshake_ack_pkts", Conn.sourceTU_fn_conn_write_handshake_ack_pkts), ("conn_write_client_initial", Conn.sourceTU_fn_conn_write_client_initial), ("dcid_tx_left", Conn.sourceTU_fn_dcid_tx_left),
  ("conn_server_tx_left", Conn.sourceTU_fn_conn_server_tx_left), ("conn_write_handshake_pkts", Conn.sourceTU_fn_conn_write_handshake_pkts), ("conn_initial_stream_rx_offset", Conn.sourceTU_fn_conn_initial_stream_rx_offset), ("conn_should_send_max_stream_data", Conn.sourceTU_fn_conn_should_send_max_stream_data),
  ("conn_should_send_max_data", Conn.sourceTU_fn_conn_should_send_max_data), ("conn_required_num_new_connection_id", Conn.sourceTU_fn_conn_required_num_new_connection_id), ("conn_enqueue_new_connection_id", Conn.sourceTU_fn_conn_enqueue_new_connection_id), ("dcidtr_on_deactivate", Conn.sourceTU_fn_dcidtr_on_deactivate),
  ("conn_remove_retired_connection_id", Conn.sourceTU_fn_conn_remove_retired_connection_id), ("conn_min_pktlen", Conn.sourceTU_fn_conn_min_pktlen), ("conn_handle_unconfirmed_key_update_from_remote", Conn.sourceTU_fn_conn_handle_unconfirmed_key_update_from_remote), ("strm_should_send_stream_data_blocked", Conn.sourceTU_fn_strm_should_send_stream_data_blocked),
  ("conn_should_send_data_blocked", Conn.sourceTU_fn_conn_should_send_data_blocked), ("conn_reset_ppe_pending", Conn.sourceTU_fn_conn_reset_ppe_pending), ("conn_write_pkt", Conn.sourceTU_fn_conn_write_pkt), ("ngtcp2_conn_write_single_frame_pkt", Conn.sourceTU_fn_ngtcp2_conn_write_single_frame_pkt),
  ("conn_process_early_rtb", Conn.sourceTU_fn_conn_process_early_rtb), ("conn_handshake_remnants_left", Conn.sourceTU_fn_conn_handshake_remnants_left), ("conn_enqueue_retire_connection_id", Conn.sourceTU_fn_conn_enqueue_retire_connection_id), ("dcidtr_on_retire", Conn.sourceTU_fn_dcidtr_on_retire),
  ("conn_retire_active_dcid", Conn.sourceTU_fn_conn_retire_active_dcid), ("conn_bind_dcid", Conn.sourceTU_fn_conn_bind_dcid), ("conn_start_pmtud", Conn.sourceTU_fn_conn_start_pmtud), ("ngtcp2_conn_start_pmtud", Conn.sourceTU_fn_ngtcp2_conn_start_pmtud),
  ("ngtcp2_conn_stop_pmtud", Conn.sourceTU_fn_ngtcp2_conn_stop_pmtud), ("conn_write_pmtud_probe", Conn.sourceTU_fn_conn_write_pmtud_probe), ("conn_stop_pv", Conn.sourceTU_fn_conn_stop_pv), ("conn_abort_pv", Conn.sourceTU_fn_conn_abort_pv),
  ("conn_shape_udp_payload", Conn.sourceTU_fn_conn_shape_udp_payload), ("conn_on_path_validation_failed", Conn.sourceTU_fn_conn_on_path_validation_failed), ("conn_write_path_challenge", Conn.sourceTU_fn_conn_write_path_challenge), ("conn_write_path_response", Conn.sourceTU_fn_conn_write_path_response),
  ("ngtcp2_conn_write_pkt_versioned", Conn.sourceTU_fn_ngtcp2_conn_write_pkt_versioned), ("conn_on_version_negotiation", Conn.sourceTU_fn_conn_on_version_negotiation), ("ngtcp2_conn_tx_strmq_first_cycle", Conn.sourceTU_fn_ngtcp2_conn_tx_strmq_first_cycle), ("conn_on_retry", Conn.sourceTU_fn_conn_on_retry),
  ("ngtcp2_conn_detect_lost_pkt", Conn.sourceTU_fn_ngtcp2_conn_detect_lost_pkt), ("conn_recv_ack", Conn.sourceTU_fn_conn_recv_ack), ("assign_recved_ack_delay_unscaled", Conn.sourceTU_fn_assign_recved_ack_delay_unscaled), ("conn_recv_max_stream_data", Conn.sourceTU_fn_conn_recv_max_stream_data),
  ("conn_recv_max_data", Conn.sourceTU_fn_conn_recv_max_data), ("should_buffer_1rtt_pkt", Conn.sourceTU_fn_should_buffer_1rtt_pkt), ("conn_buffer_pkt", Conn.sourceTU_fn_conn_buffer_pkt), ("ensure_decrypt_buffer", Conn.sourceTU_fn_ensure_decrypt_buffer),
  ("conn_ensure_decrypt_hp_buffer", Conn.sourceTU_fn_conn_ensure_decrypt_hp_buffer), ("conn_ensure_decrypt_buffer", Conn.sourceTU_fn_conn_ensure_decrypt_buffer), ("decrypt_pkt", Conn.sourceTU_fn_decrypt_pkt), ("decrypt_hp", Conn.sourceTU_fn_decrypt_hp),
  ("conn_emit_pending_crypto_data", Conn.sourceTU_fn_conn_emit_pending_crypto_data), ("conn_recv_connection_close", Conn.sourceTU_fn_conn_recv_connection_close), ("conn_recv_path_challenge", Conn.sourceTU_fn_conn_recv_path_challenge), ("conn_reset_congestion_state", Conn.sourceTU_fn_conn_reset_congestion_state),
  ("conn_server_preferred_addr_migration", Conn.sourceTU_fn_conn_server_preferred_addr_migration), ("conn_recv_path_response", Conn.sourceTU_fn_conn_recv_path_response), ("pktns_pkt_num_is_duplicate", Conn.sourceTU_fn_pktns_pkt_num_is_duplicate), ("pktns_commit_recv_pkt_num", Conn.sourceTU_fn_pktns_commit_recv_pkt_num),
  ("verify_token", Conn.sourceTU_fn_verify_token), ("vneg_available_versions_includes", Conn.sourceTU_fn_vneg_available_versions_includes), ("conn_verify_fixed_bit", Conn.sourceTU_fn_conn_verify_fixed_bit), ("conn_recv_handshake_pkt", Conn.sourceTU_fn_conn_recv_handshake_pkt),
  ("is_unrecoverable_error", Conn.sourceTU_fn_is_unrecoverable_error), ("conn_recv_handshake_cpkt", Conn.sourceTU_fn_conn_recv_handshake_cpkt), ("ngtcp2_conn_init_stream", Conn.sourceTU_fn_ngtcp2_conn_init_stream), ("conn_emit_pending_stream_data", Conn.sourceTU_fn_conn_emit_pending_stream_data),
  ("conn_recv_crypto", Conn.sourceTU_fn_conn_recv_crypto), ("conn_max_data_violated", Conn.sourceTU_fn_conn_max_data_violated), ("conn_recv_stream", Conn.sourceTU_fn_conn_recv_stream), ("conn_reset_stream", Conn.sourceTU_fn_conn_reset_stream),
  ("conn_stop_sending", Conn.sourceTU_fn_conn_stop_sending), ("handle_max_remote_streams_extension", Conn.sourceTU_fn_handle_max_remote_streams_extension), ("conn_recv_reset_stream", Conn.sourceTU_fn_conn_recv_reset_stream), ("conn_recv_stop_sending", Conn.sourceTU_fn_conn_recv_stop_sending),
  ("check_stateless_reset", Conn.sourceTU_fn_check_stateless_reset), ("conn_on_stateless_reset", Conn.sourceTU_fn_conn_on_stateless_reset), ("conn_recv_max_streams", Conn.sourceTU_fn_conn_recv_max_streams), ("conn_recv_new_connection_id", Conn.sourceTU_fn_conn_recv_new_connection_id),
  ("conn_post_process_recv_new_connection_id", Conn.sourceTU_fn_conn_post_process_recv_new_connection_id), ("conn_recv_retire_connection_id", Conn.sourceTU_fn_conn_recv_retire_connection_id), ("conn_recv_new_token", Conn.sourceTU_fn_conn_recv_new_token), ("conn_recv_streams_blocked_bidi", Conn.sourceTU_fn_conn_recv_streams_blocked_bidi),
  ("conn_recv_streams_blocked_uni", Conn.sourceTU_fn_conn_recv_streams_blocked_uni), ("conn_recv_stream_data_blocked", Conn.sourceTU_fn_conn_recv_stream_data_blocked), ("conn_recv_data_blocked", Conn.sourceTU_fn_conn_recv_data_blocked), ("conn_select_preferred_addr", Conn.sourceTU_fn_conn_select_preferred_addr),
  ("conn_recv_handshake_done", Conn.sourceTU_fn_conn_recv_handshake_done), ("conn_recv_datagram", Conn.sourceTU_fn_conn_recv_datagram), ("conn_key_phase_changed", Conn.sourceTU_fn_conn_key_phase_changed), ("conn_prepare_key_update", Conn.sourceTU_fn_conn_prepare_key_update),
  ("conn_rotate_keys", Conn.sourceTU_fn_conn_rotate_keys), ("conn_handle_unconfirmed_key_update_from_local", Conn.sourceTU_fn_conn_handle_unconfirmed_key_update_from_local), ("conn_path_validation_in_progress", Conn.sourceTU_fn_conn_path_validation_in_progress), ("conn_recv_non_probing_pkt_on_new_path", Conn.sourceTU_fn_conn_recv_non_probing_pkt_on_new_path),
  ("conn_recv_pkt_from_new_path", Conn.sourceTU_fn_conn_recv_pkt_from_new_path), ("conn_recv_delayed_handshake_pkt", Conn.sourceTU_fn_conn_recv_delayed_handshake_pkt), ("conn_recv_pkt", Conn.sourceTU_fn_conn_recv_pkt), ("conn_process_buffered_protected_pkt", Conn.sourceTU_fn_conn_process_buffered_protected_pkt),
  ("conn_process_buffered_handshake_pkt", Conn.sourceTU_fn_conn_process_buffered_handshake_pkt), ("conn_sync_stream_id_limit", Conn.sourceTU_fn_conn_sync_stream_id_limit), ("strm_set_max_offset", Conn.sourceTU_fn_strm_set_max_offset), ("conn_sync_stream_data_limit", Conn.sourceTU_fn_conn_sync_stream_data_limit),
  ("conn_handshake_completed", Conn.sourceTU_fn_conn_handshake_completed), ("conn_recv_cpkt", Conn.sourceTU_fn_conn_recv_cpkt), ("conn_enqueue_handshake_done", Conn.sourceTU_fn_conn_enqueue_handshake_done), ("conn_read_handshake", Conn.sourceTU_fn_conn_read_handshake),
  ("ngtcp2_conn_read_pkt_versioned", Conn.sourceTU_fn_ngtcp2_conn_read_pkt_versioned), ("ngtcp2_conn_continue_handshake", Conn.sourceTU_fn_ngtcp2_conn_continue_handshake), ("conn_check_pkt_num_exhausted", Conn.sourceTU_fn_conn_check_pkt_num_exhausted), ("conn_retransmit_retry_early", Conn.sourceTU_fn_conn_retransmit_retry_early),
  ("conn_handshake_probe_left", Conn.sourceTU_fn_conn_handshake_probe_left), ("conn_validate_early_transport_params_limits", Conn.sourceTU_fn_conn_validate_early_transport_params_limits), ("conn_write_handshake", Conn.sourceTU_fn_conn_write_handshake), ("conn_client_write_handshake", Conn.sourceTU_fn_conn_client_write_handshake),
  ("ngtcp2_conn_tls_handshake_completed", Conn.sourceTU_fn_ngtcp2_conn_tls_handshake_completed), ("ngtcp2_conn_get_handshake_completed", Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed), ("ngtcp2_conn_get_handshake_completed2", Conn.sourceTU_fn_ngtcp2_conn_get_handshake_completed2), ("ngtcp2_accept", Conn.sourceTU_fn_ngtcp2_accept),
  ("ngtcp2_conn_install_initial_key", Conn.sourceTU_fn_ngtcp2_conn_install_initial_key), ("ngtcp2_conn_install_vneg_initial_key", Conn.sourceTU_fn_ngtcp2_conn_install_vneg_initial_key), ("ngtcp2_conn_install_rx_handshake_key", Conn.sourceTU_fn_ngtcp2_conn_install_rx_handshake_key), ("ngtcp2_conn_install_tx_handshake_key", Conn.sourceTU_fn_ngtcp2_conn_install_tx_handshake_key),
  ("ngtcp2_conn_install_0rtt_key", Conn.sourceTU_fn_ngtcp2_conn_install_0rtt_key), ("ngtcp2_conn_install_rx_key", Conn.sourceTU_fn_ngtcp2_conn_install_rx_key), ("ngtcp2_conn_install_tx_key", Conn.sourceTU_fn_ngtcp2_conn_install_tx_key), ("conn_initiate_key_update", Conn.sourceTU_fn_conn_initiate_key_update),
  ("ngtcp2_conn_initiate_key_update", Conn.sourceTU_fn_ngtcp2_conn_initiate_key_update), ("ngtcp2_conn_loss_detection_expiry", Conn.sourceTU_fn_ngtcp2_conn_loss_detection_expiry), ("ngtcp2_conn_internal_expiry", Conn.sourceTU_fn_ngtcp2_conn_internal_expiry), ("ngtcp2_conn_ack_delay_expiry", Conn.sourceTU_fn_ngtcp2_conn_ack_delay_expiry),
  ("conn_handshake_expiry", Conn.sourceTU_fn_conn_handshake_expiry), ("ngtcp2_conn_get_expiry", Conn.sourceTU_fn_ngtcp2_conn_get_expiry), ("ngtcp2_conn_get_expiry2", Conn.sourceTU_fn_ngtcp2_conn_get_expiry2), ("ngtcp2_conn_handle_expiry", Conn.sourceTU_fn_ngtcp2_conn_handle_expiry),
  ("acktr_cancel_expired_ack_delay_timer", Conn.sourceTU_fn_acktr_cancel_expired_ack_delay_timer), ("ngtcp2_conn_cancel_expired_ack_delay_timer", Conn.sourceTU_fn_ngtcp2_conn_cancel_expired_ack_delay_timer), ("ngtcp2_conn_lost_pkt_expiry", Conn.sourceTU_fn_ngtcp2_conn_lost_pkt_expiry), ("ngtcp2_conn_remove_lost_pkt", Conn.sourceTU_fn_ngtcp2_conn_remove_lost_pkt),
  ("select_preferred_version", Conn.sourceTU_fn_select_preferred_version), ("conn_client_validate_transport_params", Conn.sourceTU_fn_conn_client_validate_transport_params), ("ngtcp2_conn_server_negotiate_version", Conn.sourceTU_fn_ngtcp2_conn_server_negotiate_version), ("ngtcp2_conn_set_remote_transport_params", Conn.sourceTU_fn_ngtcp2_conn_set_remote_transport_params),
  ("ngtcp2_conn_decode_and_set_remote_transport_params", Conn.sourceTU_fn_ngtcp2_conn_decode_and_set_remote_transport_params), ("ngtcp2_conn_get_remote_transport_params", Conn.sourceTU_fn_ngtcp2_conn_get_remote_transport_params), ("ngtcp2_conn_get_remote_transport_params2", Conn.sourceTU_fn_ngtcp2_conn_get_remote_transport_params2), ("ngtcp2_conn_encode_0rtt_transport_params", Conn.sourceTU_fn_ngtcp2_conn_encode_0rtt_transport_params),
  ("ngtcp2_conn_encode_0rtt_transport_params2", Conn.sourceTU_fn_ngtcp2_conn_encode_0rtt_transport_params2), ("ngtcp2_conn_decode_and_set_0rtt_transport_params", Conn.sourceTU_fn_ngtcp2_conn_decode_and_set_0rtt_transport_params), ("ngtcp2_conn_set_0rtt_remote_transport_params", Conn.sourceTU_fn_ngtcp2_conn_set_0rtt_remote_transport_params), ("ngtcp2_conn_set_local_transport_params_versioned", Conn.sourceTU_fn_ngtcp2_conn_set_local_transport_params_versioned),
  ("ngtcp2_conn_commit_local_transport_params", Conn.sourceTU_fn_ngtcp2_conn_commit_local_transport_params), ("ngtcp2_conn_get_local_transport_params", Conn.sourceTU_fn_ngtcp2_conn_get_local_transport_params), ("ngtcp2_conn_get_local_transport_params2", Conn.sourceTU_fn_ngtcp2_conn_get_local_transport_params2), ("ngtcp2_conn_encode_local_transport_params", Conn.sourceTU_fn_ngtcp2_conn_encode_local_transport_params),
  ("ngtcp2_conn_encode_local_transport_params2", Conn.sourceTU_fn_ngtcp2_conn_encode_local_transport_params2), ("ngtcp2_conn_open_bidi_stream", Conn.sourceTU_fn_ngtcp2_conn_open_bidi_stream), ("ngtcp2_conn_open_uni_stream", Conn.sourceTU_fn_ngtcp2_conn_open_uni_stream), ("ngtcp2_conn_find_stream", Conn.sourceTU_fn_ngtcp2_conn_find_stream),
  ("ngtcp2_conn_write_stream_versioned", Conn.sourceTU_fn_ngtcp2_conn_write_stream_versioned), ("conn_no_app_data_written", Conn.sourceTU_fn_conn_no_app_data_written), ("conn_check_app_limited", Conn.sourceTU_fn_conn_check_app_limited), ("conn_write_vmsg_wrapper", Conn.sourceTU_fn_conn_write_vmsg_wrapper),
  ("ngtcp2_conn_writev_stream_versioned", Conn.sourceTU_fn_ngtcp2_conn_writev_stream_versioned), ("ngtcp2_conn_write_datagram_versioned", Conn.sourceTU_fn_ngtcp2_conn_write_datagram_versioned), ("ngtcp2_conn_writev_datagram_versioned", Conn.sourceTU_fn_ngtcp2_conn_writev_datagram_versioned), ("ngtcp2_conn_write_vmsg", Conn.sourceTU_fn_ngtcp2_conn_write_vmsg),
  ("conn_write_connection_close", Conn.sourceTU_fn_conn_write_connection_close), ("ngtcp2_conn_write_connection_close_pkt", Conn.sourceTU_fn_ngtcp2_conn_write_connection_close_pkt), ("ngtcp2_conn_write_application_close_pkt", Conn.sourceTU_fn_ngtcp2_conn_write_application_close_pkt), ("ccerr_init", Conn.sourceTU_fn_ccerr_init),
  ("ngtcp2_ccerr_default", Conn.sourceTU_fn_ngtcp2_ccerr_default), ("ngtcp2_ccerr_set_transport_error", Conn.sourceTU_fn_ngtcp2_ccerr_set_transport_error), ("ngtcp2_ccerr_set_liberr", Conn.sourceTU_fn_ngtcp2_ccerr_set_liberr), ("ngtcp2_ccerr_set_tls_alert", Conn.sourceTU_fn_ngtcp2_ccerr_set_tls_alert),
  ("ngtcp2_ccerr_set_application_error", Conn.sourceTU_fn_ngtcp2_ccerr_set_application_error), ("ngtcp2_conn_write_connection_close_versioned", Conn.sourceTU_fn_ngtcp2_conn_write_connection_close_versioned), ("ngtcp2_conn_in_closing_period", Conn.sourceTU_fn_ngtcp2_conn_in_closing_period), ("ngtcp2_conn_in_closing_period2", Conn.sourceTU_fn_ngtcp2_conn_in_closing_period2),
  ("ngtcp2_conn_in_draining_period", Conn.sourceTU_fn_ngtcp2_conn_in_draining_period), ("ngtcp2_conn_in_draining_period2", Conn.sourceTU_fn_ngtcp2_conn_in_draining_period2), ("ngtcp2_conn_close_stream", Conn.sourceTU_fn_ngtcp2_conn_close_stream), ("ngtcp2_conn_close_stream_if_shut_rdwr", Conn.sourceTU_fn_ngtcp2_conn_close_stream_if_shut_rdwr),
  ("conn_shutdown_stream_write", Conn.sourceTU_fn_conn_shutdown_stream_write), ("conn_shutdown_stream_read", Conn.sourceTU_fn_conn_shutdown_stream_read), ("ngtcp2_conn_shutdown_stream", Conn.sourceTU_fn_ngtcp2_conn_shutdown_stream), ("ngtcp2_conn_shutdown_stream_write", Conn.sourceTU_fn_ngtcp2_conn_shutdown_stream_write),
  ("ngtcp2_conn_shutdown_stream_read", Conn.sourceTU_fn_ngtcp2_conn_shutdown_stream_read), ("conn_extend_max_stream_offset", Conn.sourceTU_fn_conn_extend_max_stream_offset), ("ngtcp2_conn_extend_max_stream_offset", Conn.sourceTU_fn_ngtcp2_conn_extend_max_stream_offset), ("ngtcp2_conn_extend_max_offset", Conn.sourceTU_fn_ngtcp2_conn_extend_max_offset),
  ("ngtcp2_conn_extend_max_streams_bidi", Conn.sourceTU_fn_ngtcp2_conn_extend_max_streams_bidi), ("ngtcp2_conn_extend_max_streams_uni", Conn.sourceTU_fn_ngtcp2_conn_extend_max_streams_uni), ("ngtcp2_conn_get_dcid", Conn.sourceTU_fn_ngtcp2_conn_get_dcid), ("ngtcp2_conn_get_dcid2", Conn.sourceTU_fn_ngtcp2_conn_get_dcid2),
  ("ngtcp2_conn_get_client_initial_dcid", Conn.sourceTU_fn_ngtcp2_conn_get_client_initial_dcid), ("ngtcp2_conn_get_client_initial_dcid2", Conn.sourceTU_fn_ngtcp2_conn_get_client_initial_dcid2), ("ngtcp2_conn_get_client_chosen_version", Conn.sourceTU_fn_ngtcp2_conn_get_client_chosen_version), ("ngtcp2_conn_get_client_chosen_version2", Conn.sourceTU_fn_ngtcp2_conn_get_client_chosen_version2),
  ("ngtcp2_conn_get_negotiated_version", Conn.sourceTU_fn_ngtcp2_conn_get_negotiated_version), ("ngtcp2_conn_get_negotiated_version2", Conn.sourceTU_fn_ngtcp2_conn_get_negotiated_version2), ("delete_strms_pq_each", Conn.sourceTU_fn_delete_strms_pq_each), ("conn_discard_early_data_state", Conn.sourceTU_fn_conn_discard_early_data_state),
  ("ngtcp2_conn_tls_early_data_rejected", Conn.sourceTU_fn_ngtcp2_conn_tls_early_data_rejected), ("ngtcp2_conn_get_tls_early_data_rejected", Conn.sourceTU_fn_ngtcp2_conn_get_tls_early_data_rejected), ("ngtcp2_conn_get_tls_early_data_rejected2", Conn.sourceTU_fn_ngtcp2_conn_get_tls_early_data_rejected2), ("ngtcp2_conn_update_rtt", Conn.sourceTU_fn_ngtcp2_conn_update_rtt),
  ("ngtcp2_conn_get_conn_info_versioned", Conn.sourceTU_fn_ngtcp2_conn_get_conn_info_versioned), ("ngtcp2_conn_get_conn_info2_versioned", Conn.sourceTU_fn_ngtcp2_conn_get_conn_info2_versioned), ("conn_get_loss_time_and_pktns", Conn.sourceTU_fn_conn_get_loss_time_and_pktns), ("conn_get_earliest_pto_expiry", Conn.sourceTU_fn_conn_get_earliest_pto_expiry),
  ("ngtcp2_conn_set_loss_detection_timer", Conn.sourceTU_fn_ngtcp2_conn_set_loss_detection_timer), ("ngtcp2_conn_cancel_loss_detection_timer", Conn.sourceTU_fn_ngtcp2_conn_cancel_loss_detection_timer), ("ngtcp2_conn_on_loss_detection_timer", Conn.sourceTU_fn_ngtcp2_conn_on_loss_detection_timer), ("conn_buffer_crypto_data", Conn.sourceTU_fn_conn_buffer_crypto_data),
  ("ngtcp2_conn_submit_crypto_data", Conn.sourceTU_fn_ngtcp2_conn_submit_crypto_data), ("ngtcp2_conn_submit_new_token", Conn.sourceTU_fn_ngtcp2_conn_submit_new_token), ("ngtcp2_conn_tx_strmq_top", Conn.sourceTU_fn_ngtcp2_conn_tx_strmq_top), ("ngtcp2_conn_tx_strmq_pop", Conn.sourceTU_fn_ngtcp2_conn_tx_strmq_pop),
  ("ngtcp2_conn_tx_strmq_push", Conn.sourceTU_fn_ngtcp2_conn_tx_strmq_push), ("ngtcp2_conn_tx_strmq_push_if_not", Conn.sourceTU_fn_ngtcp2_conn_tx_strmq_push_if_not), ("conn_has_uncommitted_preferred_addr_cid", Conn.sourceTU_fn_conn_has_uncommitted_preferred_addr_cid), ("ngtcp2_conn_get_scid", Conn.sourceTU_fn_ngtcp2_conn_get_scid),
  ("ngtcp2_conn_get_scid2", Conn.sourceTU_fn_ngtcp2_conn_get_scid2), ("conn_get_num_active_dcid", Conn.sourceTU_fn_conn_get_num_active_dcid), ("ngtcp2_conn_get_active_dcid", Conn.sourceTU_fn_ngtcp2_conn_get_active_dcid), ("ngtcp2_conn_get_active_dcid2", Conn.sourceTU_fn_ngtcp2_conn_get_active_dcid2),
  ("ngtcp2_conn_get_active_dcid3", Conn.sourceTU_fn_ngtcp2_conn_get_active_dcid3), ("ngtcp2_conn_get_active_dcid4", Conn.sourceTU_fn_ngtcp2_conn_get_active_dcid4), ("ngtcp2_conn_set_local_addr", Conn.sourceTU_fn_ngtcp2_conn_set_local_addr), ("ngtcp2_conn_set_path_user_data", Conn.sourceTU_fn_ngtcp2_conn_set_path_user_data),
  ("ngtcp2_conn_get_path", Conn.sourceTU_fn_ngtcp2_conn_get_path), ("ngtcp2_conn_get_path2", Conn.sourceTU_fn_ngtcp2_conn_get_path2), ("ngtcp2_conn_get_max_tx_udp_payload_size", Conn.sourceTU_fn_ngtcp2_conn_get_max_tx_udp_payload_size), ("ngtcp2_conn_get_max_tx_udp_payload_size2", Conn.sourceTU_fn_ngtcp2_conn_get_max_tx_udp_payload_size2),
  ("ngtcp2_conn_get_path_max_tx_udp_payload_size", Conn.sourceTU_fn_ngtcp2_conn_get_path_max_tx_udp_payload_size), ("ngtcp2_conn_get_path_max_tx_udp_payload_size2", Conn.sourceTU_fn_ngtcp2_conn_get_path_max_tx_udp_payload_size2), ("conn_initiate_migration_precheck", Conn.sourceTU_fn_conn_initiate_migration_precheck), ("ngtcp2_conn_initiate_immediate_migration", Conn.sourceTU_fn_ngtcp2_conn_initiate_immediate_migration),
  ("ngtcp2_conn_initiate_migration", Conn.sourceTU_fn_ngtcp2_conn_initiate_migration), ("ngtcp2_conn_get_max_data_left", Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left), ("ngtcp2_conn_get_max_data_left2", Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left2), ("ngtcp2_conn_get_max_data_left_write_thresh", Conn.sourceTU_fn_ngtcp2_conn_get_max_data_left_write_thresh),
  ("ngtcp2_conn_get_max_stream_data_left", Conn.sourceTU_fn_ngtcp2_conn_get_max_stream_data_left), ("ngtcp2_conn_get_max_stream_data_left2", Conn.sourceTU_fn_ngtcp2_conn_get_max_stream_data_left2), ("ngtcp2_conn_get_streams_bidi_left", Conn.sourceTU_fn_ngtcp2_conn_get_streams_bidi_left), ("ngtcp2_conn_get_streams_bidi_left2", Conn.sourceTU_fn_ngtcp2_conn_get_streams_bidi_left2),
  ("ngtcp2_conn_get_streams_uni_left", Conn.sourceTU_fn_ngtcp2_conn_get_streams_uni_left), ("ngtcp2_conn_get_streams_uni_left2", Conn.sourceTU_fn_ngtcp2_conn_get_streams_uni_left2), ("ngtcp2_conn_get_cwnd_left", Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left), ("ngtcp2_conn_get_cwnd_left2", Conn.sourceTU_fn_ngtcp2_conn_get_cwnd_left2),
  ("ngtcp2_conn_get_idle_expiry", Conn.sourceTU_fn_ngtcp2_conn_get_idle_expiry), ("ngtcp2_conn_get_pto", Conn.sourceTU_fn_ngtcp2_conn_get_pto), ("ngtcp2_conn_get_pto2", Conn.sourceTU_fn_ngtcp2_conn_get_pto2), ("ngtcp2_conn_set_initial_crypto_ctx", Conn.sourceTU_fn_ngtcp2_conn_set_initial_crypto_ctx),
  ("ngtcp2_conn_get_initial_crypto_ctx", Conn.sourceTU_fn_ngtcp2_conn_get_initial_crypto_ctx), ("ngtcp2_conn_get_initial_crypto_ctx2", Conn.sourceTU_fn_ngtcp2_conn_get_initial_crypto_ctx2), ("ngtcp2_conn_set_retry_aead", Conn.sourceTU_fn_ngtcp2_conn_set_retry_aead), ("ngtcp2_conn_set_crypto_ctx", Conn.sourceTU_fn_ngtcp2_conn_set_crypto_ctx),
  ("ngtcp2_conn_get_crypto_ctx", Conn.sourceTU_fn_ngtcp2_conn_get_crypto_ctx), ("ngtcp2_conn_get_crypto_ctx2", Conn.sourceTU_fn_ngtcp2_conn_get_crypto_ctx2), ("ngtcp2_conn_set_0rtt_crypto_ctx", Conn.sourceTU_fn_ngtcp2_conn_set_0rtt_crypto_ctx), ("ngtcp2_conn_get_0rtt_crypto_ctx", Conn.sourceTU_fn_ngtcp2_conn_get_0rtt_crypto_ctx),
  ("ngtcp2_conn_get_0rtt_crypto_ctx2", Conn.sourceTU_fn_ngtcp2_conn_get_0rtt_crypto_ctx2), ("ngtcp2_conn_get_tls_native_handle", Conn.sourceTU_fn_ngtcp2_conn_get_tls_native_handle), ("ngtcp2_conn_get_tls_native_handle2", Conn.sourceTU_fn_ngtcp2_conn_get_tls_native_handle2), ("ngtcp2_conn_set_tls_native_handle", Conn.sourceTU_fn_ngtcp2_conn_set_tls_native_handle),
  ("ngtcp2_conn_get_ccerr", Conn.sourceTU_fn_ngtcp2_conn_get_ccerr), ("ngtcp2_conn_get_ccerr2", Conn.sourceTU_fn_ngtcp2_conn_get_ccerr2), ("ngtcp2_conn_set_tls_error", Conn.sourceTU_fn_ngtcp2_conn_set_tls_error), ("ngtcp2_conn_get_tls_error", Conn.sourceTU_fn_ngtcp2_conn_get_tls_error),
  ("ngtcp2_conn_get_tls_error2", Conn.sourceTU_fn_ngtcp2_conn_get_tls_error2), ("ngtcp2_conn_set_tls_alert", Conn.sourceTU_fn_ngtcp2_conn_set_tls_alert), ("ngtcp2_conn_get_tls_alert", Conn.sourceTU_fn_ngtcp2_conn_get_tls_alert), ("ngtcp2_conn_get_tls_alert2", Conn.sourceTU_fn_ngtcp2_conn_get_tls_alert2),
  ("ngtcp2_conn_is_local_stream", Conn.sourceTU_fn_ngtcp2_conn_is_local_stream), ("ngtcp2_conn_is_local_stream2", Conn.sourceTU_fn_ngtcp2_conn_is_local_stream2), ("ngtcp2_conn_is_server", Conn.sourceTU_fn_ngtcp2_conn_is_server), ("ngtcp2_conn_is_server2", Conn.sourceTU_fn_ngtcp2_conn_is_server2),
  ("ngtcp2_conn_after_retry", Conn.sourceTU_fn_ngtcp2_conn_after_retry), ("ngtcp2_conn_after_retry2", Conn.sourceTU_fn_ngtcp2_conn_after_retry2), ("ngtcp2_conn_set_stream_user_data", Conn.sourceTU_fn_ngtcp2_conn_set_stream_user_data), ("ngtcp2_conn_get_stream_user_data", Conn.sourceTU_fn_ngtcp2_conn_get_stream_user_data),
  ("ngtcp2_conn_get_stream_user_data2", Conn.sourceTU_fn_ngtcp2_conn_get_stream_user_data2), ("ngtcp2_conn_update_pkt_tx_time", Conn.sourceTU_fn_ngtcp2_conn_update_pkt_tx_time), ("ngtcp2_conn_get_send_quantum", Conn.sourceTU_fn_ngtcp2_conn_get_send_quantum), ("ngtcp2_conn_get_send_quantum2", Conn.sourceTU_fn_ngtcp2_conn_get_send_quantum2),
  ("ngtcp2_conn_get_stream_loss_count", Conn.sourceTU_fn_ngtcp2_conn_get_stream_loss_count), ("ngtcp2_conn_get_stream_loss_count2", Conn.sourceTU_fn_ngtcp2_conn_get_stream_loss_count2), ("ngtcp2_conn_add_path_history", Conn.sourceTU_fn_ngtcp2_conn_add_path_history), ("ngtcp2_conn_write_aggregate_pkt_versioned", Conn.sourceTU_fn_ngtcp2_conn_write_aggregate_pkt_versioned),
  ("ngtcp2_conn_write_aggregate_pkt2_versioned", Conn.sourceTU_fn_ngtcp2_conn_write_aggregate_pkt2_versioned), ("ngtcp2_conn_get_timestamp", Conn.sourceTU_fn_ngtcp2_conn_get_timestamp), ("ngtcp2_conn_find_path_history", Conn.sourceTU_fn_ngtcp2_conn_find_path_history), ("ngtcp2_path_challenge_entry_init", Conn.sourceTU_fn_ngtcp2_path_challenge_entry_init),
  ("ngtcp2_pkt_write_connection_close", Conn.sourceTU_fn_ngtcp2_pkt_write_connection_close), ("ngtcp2_is_bidi_stream", Conn.sourceTU_fn_ngtcp2_is_bidi_stream), ("ngtcp2_select_version", Conn.sourceTU_fn_ngtcp2_select_version)
]

theorem conn_tuFnDefs_eq : tuFnDefs Conn.sourceTU = connFnList := rfl

/-- The connection TU includes every alias source except the log TU's byte-swap helper. -/
private def aliasSources : List String := "__bswap_16" :: (Linkage.aliases 18).map Prod.fst

private theorem coveredSources :
    Linkage.allAliases.all (fun sc => sc.all (fun e => aliasSources.contains e.1)) = true := by decide

private theorem noAliasSources {key : String} (absent : (!aliasSources.contains key) = true) :
    Linkage.allAliases.all (fun sc => (sc.lookup key).isNone) = true := by
  apply List.all_eq_true.mpr
  intro sc hsc
  apply Option.isNone_iff_eq_none.mpr
  cases he : sc.lookup key with
  | none => rfl
  | some slot =>
    obtain ⟨before, after, split, _⟩ := List.lookup_eq_some_iff.mp he
    have covered := List.all_eq_true.mp (List.all_eq_true.mp coveredSources sc hsc)
    have hs : aliasSources.contains key = true := covered (key, slot) (by simp [split])
    exact False.elim (by rw [hs] at absent; contradiction)

/-- Check both the source names and the prefix reserved for translation-unit targets. -/
def stableConnName (key : String) : Bool :=
  key.toList.head? != some '#' && !aliasSources.contains key

private theorem stableConnName_sound {key : String} (h : stableConnName key = true) : Linkage.Stable key := by
  obtain ⟨plain, absent⟩ := Bool.and_eq_true_iff.mp h
  apply List.all_eq_true.mpr
  intro sc hsc
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mp (noAliasSources absent) sc hsc, ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hsc
  apply List.all_eq_true.mpr
  intro entry he
  obtain ⟨name, _, rfl⟩ := List.mem_map.mp he
  apply bne_iff_ne.mpr
  intro eq
  subst key
  apply bne_iff_ne.mp plain
  simp [String.toList_append]
  exact Or.inl rfl

theorem lookup_conn_fn {k : String} {fn : FnDef}
    (hnot : preFnKeys18.all (· != k) = true)
    (hmem : connFnList.lookup k = some fn)
    (hstable : stableConnName k = true := by decide) :
    baseProg.fns k = some fn :=
  lookup_fns_by_keys (xs := pre18) (x := Conn.sourceTU) (rest := []) rfl preFnKeys18_eq hnot
    (by rw [conn_tuFnDefs_eq]; exact hmem) (stableConnName_sound hstable)

theorem lookup_conn_proto {k : String} {sig : FnSig}
    (hnot : prePrKeys18.all (· != k) = true)
    (hsome : (tuProtos Conn.sourceTU).lookup k = some sig)
    (hstable : stableConnName k = true := by decide) :
    baseProg.fnProtos k = some sig :=
  lookup_protos_by_keys (xs := pre18) (x := Conn.sourceTU) (rest := []) rfl prePrKeys18_eq hnot hsome (stableConnName_sound hstable)

/-! ### Global Environment Non-Membership -/

private def tuGlobNames (tu : TU) : List String :=
  (tuOwnGlobals tu.items).map (·.2.name)

private theorem map_name_globals (tus : List TU) (scopes : Option (List (TU × Env))) :
    (progOfScopedTUs tus scopes).globals.map (·.2.name) = tus.flatMap tuGlobNames := by
  change (tus.flatMap (fun tu => tuOwnGlobals tu.items)).map (·.2.name) = _
  rw [List.map_flatMap]; rfl

private theorem baseProg_global_names :
    baseProg.globals.map (·.2.name) =
      ["version", "mem_default", "pmtud_default_probes", "null_blk", "server_default_available_versions"] := by
  rw [map_name_globals]
  have g0 : tuGlobNames Version.versionABI = [] := rfl
  have g1 : tuGlobNames Version.versionTU = ["version"] := rfl
  have g2 : tuGlobNames Err.sourceTU = [] := rfl
  have g3 : tuGlobNames Mem.sourceTU = ["mem_default"] := rfl
  have g4 : tuGlobNames Conv.sourceTU = [] := rfl
  have g5 : tuGlobNames Pkt.sourceTU = [] := rfl
  have g6 : tuGlobNames Range.sourceTU = [] := rfl
  have g7 : tuGlobNames Buf.sourceTU = [] := rfl
  have g8 : tuGlobNames Addr.sourceTU = [] := rfl
  have g9 : tuGlobNames Cid.sourceTU = [] := rfl
  have g10 : tuGlobNames Pq.sourceTU = [] := rfl
  have g11 : tuGlobNames Pv.sourceTU = [] := rfl
  have g12 : tuGlobNames Pmtud.sourceTU = ["pmtud_default_probes"] := rfl
  have g13 : tuGlobNames Ringbuf.sourceTU = [] := rfl
  have g14 : tuGlobNames Map.sourceTU = [] := rfl
  have g15 : tuGlobNames Ksl.sourceTU = ["null_blk"] := rfl
  have g16 : tuGlobNames Log.sourceTU = [] := rfl
  have g17 : tuGlobNames Opl.sourceTU = [] := rfl
  have g18 : tuGlobNames Conn.sourceTU = ["server_default_available_versions"] := rfl
  simp only [Ngtcp2.contractedFiles, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
    List.nil_append, List.cons_append]

private abbrev initialObjectNames := ["errno", "version", "mem_default", "pmtud_default_probes", "null_blk",
  "server_default_available_versions"]

theorem init_globalEnv_lookup_none {gb sb str eb prog env m0 os0} {k : String}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (hk : initialObjectNames.all (· != k) = true) :
    prog.globalEnv.lookup k = none := by
  obtain ⟨he, hg⟩ := Bool.and_eq_true_iff.mp hk
  apply initProg_globalEnv_lookup_none hi (Ne.symm (bne_iff_ne.mp he))
  rw [Linkage.prog_checked]
  have hnames : (baseProg.globals.map (·.2.name)).all (· != k) = true := by
    rw [baseProg_global_names]
    exact hg
  simpa only [List.all_map, Function.comp_def] using hnames

/-- A name with neither an initialized global object nor a translation-unit binding. -/
def unshadowedInitialName (k : String) : Bool :=
  initialObjectNames.all (· != k) && !aliasSources.contains k

theorem init_callEnv_lookup_none {gb sb str eb prog env m0 os0} {fn k : String}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (hk : unshadowedInitialName k = true) :
    (prog.fnStatics fn ++ prog.globalEnv).lookup k = none := by
  obtain ⟨hn, ha⟩ := Bool.and_eq_true_iff.mp hk
  have hs := fnStatics_lookup_none_of_scopes (files := Ngtcp2.contractedFiles) (name := k) (fn := fn) (by
    rw [Linkage.scopes_checked]
    exact noAliasSources ha)
  rw [Linkage.prog_checked] at hs
  obtain ⟨_, _, _, _, _, hstat⟩ := init_prog_fields hi
  rw [List.lookup_append, hstat, hs, init_globalEnv_lookup_none hi hn]
  rfl

/-! ### Computable Enum Constant Finder & O(1) `enumConst?` Lemmas -/

def findEnumScan (name : String) : Int → List (String × Option Int) → Option Int
  | _, [] => none
  | nextVal, (k, v?) :: tl =>
    let v := v?.getD nextVal
    if k == name then some v else findEnumScan name (v + 1) tl

def findEnumConst (name : String) : TypeEnv → Option Int
  | [] => none
  | (_, .enumDef items _) :: rest =>
    match findEnumScan name 0 items with
    | some v => some v
    | none => findEnumConst name rest
  | _ :: rest => findEnumConst name rest

private theorem enumConst_scan_eq (rest : TypeEnv) (name : String) :
    ∀ (nv : Int) (items : List (String × Option Int)),
      enumConst?.scan rest name nv items =
        match findEnumScan name nv items with
        | some v => some v
        | none => enumConst? rest name
  | _, [] => by simp [enumConst?.scan, findEnumScan]
  | nv, (k, v?) :: tl => by
    simp only [enumConst?.scan, findEnumScan]
    split
    · rfl
    · exact enumConst_scan_eq rest name _ tl

theorem enumConst?_eq_findEnumConst (env : TypeEnv) (name : String) :
    enumConst? env name = findEnumConst name env := by
  induction env with
  | nil => simp [enumConst?, findEnumConst]
  | cons hd tl ih =>
    rcases hd with ⟨_, td⟩
    cases td with
    | structDef _ _ => simpa [enumConst?, findEnumConst] using ih
    | unionDef _ _ => simpa [enumConst?, findEnumConst] using ih
    | enumDef items _ =>
      simp only [enumConst?, findEnumConst]
      rw [enumConst_scan_eq, ih]

def tagEnumNames (env : TypeEnv) : List String :=
  env.flatMap fun | (_, .enumDef items _) => items.map Prod.fst | _ => []

private theorem findEnumScan_none_of_all {name : String} :
    ∀ {nv : Int} {items : List (String × Option Int)},
      (items.map Prod.fst).all (· != name) = true → findEnumScan name nv items = none
  | _, [], _ => rfl
  | nv, (k, v?) :: tl, h => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    simp only [findEnumScan, beq_eq_false_iff_ne.mpr h.1, Bool.false_eq_true, ↓reduceIte]
    exact findEnumScan_none_of_all h.2

theorem enumConst?_none_of_tagEnumNames {env : TypeEnv} {ks : List String} {name : String}
    (hkeys : tagEnumNames env = ks) (hnot : ks.all (· != name) = true) :
    enumConst? env name = none := by
  rw [enumConst?_eq_findEnumConst]
  subst hkeys
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, td⟩
    cases td with
    | structDef _ _ => exact ih (by simpa [tagEnumNames] using hnot)
    | unionDef _ _ => exact ih (by simpa [tagEnumNames] using hnot)
    | enumDef items _ =>
      simp only [tagEnumNames, List.flatMap_cons, List.all_append, Bool.and_eq_true] at hnot
      simp only [findEnumConst, findEnumScan_none_of_all hnot.1]
      exact ih hnot.2

private theorem enumConst?_append_of_none {t1 t2 : TypeEnv} {name : String}
    (h1 : enumConst? t1 name = none) :
    enumConst? (t1 ++ t2) name = enumConst? t2 name := by
  rw [enumConst?_eq_findEnumConst] at h1 ⊢
  rw [enumConst?_eq_findEnumConst]
  induction t1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨_, td⟩
    cases td with
    | structDef _ _ => exact ih (by simpa [findEnumConst] using h1)
    | unionDef _ _ => exact ih (by simpa [findEnumConst] using h1)
    | enumDef items _ =>
      simp only [List.cons_append, findEnumConst] at h1 ⊢
      cases hs : findEnumScan name 0 items with
      | some v => rw [hs] at h1; cases h1
      | none => simp only [hs] at h1 ⊢; exact ih h1

private def enKeys_t5 : List String :=
  ["NGTCP2_PKT_VERSION_NEGOTIATION", "NGTCP2_PKT_STATELESS_RESET", "NGTCP2_PKT_INITIAL",
   "NGTCP2_PKT_0RTT", "NGTCP2_PKT_HANDSHAKE", "NGTCP2_PKT_RETRY", "NGTCP2_PKT_1RTT"]
private def enKeys_t11 : List String :=
  ["NGTCP2_LOG_EVENT_NONE", "NGTCP2_LOG_EVENT_CON", "NGTCP2_LOG_EVENT_PKT",
   "NGTCP2_LOG_EVENT_FRM", "NGTCP2_LOG_EVENT_LDC", "NGTCP2_LOG_EVENT_CRY",
   "NGTCP2_LOG_EVENT_PTV", "NGTCP2_LOG_EVENT_CCA"]
private def enKeys_t16 : List String := enKeys_t5 ++ enKeys_t11
private def enKeys_t18 : List String :=
  ["NGTCP2_PKT_VERSION_NEGOTIATION", "NGTCP2_PKT_STATELESS_RESET", "NGTCP2_PKT_INITIAL",
   "NGTCP2_PKT_0RTT", "NGTCP2_PKT_HANDSHAKE", "NGTCP2_PKT_RETRY", "NGTCP2_PKT_1RTT",
   "NGTCP2_PATH_VALIDATION_RESULT_SUCCESS", "NGTCP2_PATH_VALIDATION_RESULT_FAILURE",
   "NGTCP2_PATH_VALIDATION_RESULT_ABORTED", "NGTCP2_CC_ALGO_RENO", "NGTCP2_CC_ALGO_CUBIC",
   "NGTCP2_CC_ALGO_BBR", "NGTCP2_TOKEN_TYPE_UNKNOWN", "NGTCP2_TOKEN_TYPE_RETRY",
   "NGTCP2_TOKEN_TYPE_NEW_TOKEN", "NGTCP2_ENCRYPTION_LEVEL_INITIAL",
   "NGTCP2_ENCRYPTION_LEVEL_HANDSHAKE", "NGTCP2_ENCRYPTION_LEVEL_1RTT",
   "NGTCP2_ENCRYPTION_LEVEL_0RTT", "NGTCP2_CONNECTION_ID_STATUS_TYPE_ACTIVATE",
   "NGTCP2_CONNECTION_ID_STATUS_TYPE_DEACTIVATE", "NGTCP2_CCERR_TYPE_TRANSPORT",
   "NGTCP2_CCERR_TYPE_APPLICATION", "NGTCP2_CCERR_TYPE_VERSION_NEGOTIATION",
   "NGTCP2_CCERR_TYPE_IDLE_CLOSE", "NGTCP2_CCERR_TYPE_DROP_CONN", "NGTCP2_CCERR_TYPE_RETRY",
   "NGTCP2_PKTNS_ID_INITIAL", "NGTCP2_PKTNS_ID_HANDSHAKE", "NGTCP2_PKTNS_ID_APPLICATION",
   "NGTCP2_PKTNS_ID_MAX", "NGTCP2_LOG_EVENT_NONE", "NGTCP2_LOG_EVENT_CON",
   "NGTCP2_LOG_EVENT_PKT", "NGTCP2_LOG_EVENT_FRM", "NGTCP2_LOG_EVENT_LDC",
   "NGTCP2_LOG_EVENT_CRY", "NGTCP2_LOG_EVENT_PTV", "NGTCP2_LOG_EVENT_CCA",
   "NGTCP2_BBR_STATE_NONE", "NGTCP2_BBR_STATE_STARTUP", "NGTCP2_BBR_STATE_DRAIN",
   "NGTCP2_BBR_STATE_PROBE_BW_DOWN", "NGTCP2_BBR_STATE_PROBE_BW_CRUISE",
   "NGTCP2_BBR_STATE_PROBE_BW_REFILL", "NGTCP2_BBR_STATE_PROBE_BW_UP",
   "NGTCP2_BBR_STATE_PROBE_RTT", "NGTCP2_QLOG_INITIATOR_LOCAL",
   "NGTCP2_QLOG_INITIATOR_REMOTE", "NGTCP2_CS_CLIENT_INITIAL",
   "NGTCP2_CS_CLIENT_WAIT_HANDSHAKE", "NGTCP2_CS_SERVER_INITIAL",
   "NGTCP2_CS_SERVER_WAIT_HANDSHAKE", "NGTCP2_CS_POST_HANDSHAKE",
   "NGTCP2_CS_CLOSING", "NGTCP2_CS_DRAINING", "NGTCP2_ECN_STATE_TESTING",
   "NGTCP2_ECN_STATE_UNKNOWN", "NGTCP2_ECN_STATE_FAILED", "NGTCP2_ECN_STATE_CAPABLE",
   "NGTCP2_VMSG_TYPE_STREAM", "NGTCP2_VMSG_TYPE_DATAGRAM"]

private def pre18EnumNames : List String := enKeys_t5 ++ enKeys_t11 ++ enKeys_t16
def allEnumNames : List String := pre18EnumNames ++ enKeys_t18

private theorem tagEnumNames_append (a b : TypeEnv) :
    tagEnumNames (a ++ b) = tagEnumNames a ++ tagEnumNames b := List.flatMap_append

private theorem pre18_tagEnumNames :
    tagEnumNames (pre18.flatMap fun tu => collectTagEnv tu.items) = pre18EnumNames := by
  have e0 : tagEnumNames (collectTagEnv Version.versionABI.items) = [] := rfl
  have e1 : tagEnumNames (collectTagEnv Version.versionTU.items) = [] := rfl
  have e2 : tagEnumNames (collectTagEnv Err.sourceTU.items) = [] := rfl
  have e3 : tagEnumNames (collectTagEnv Mem.sourceTU.items) = [] := rfl
  have e4 : tagEnumNames (collectTagEnv Conv.sourceTU.items) = [] := rfl
  have e5 : tagEnumNames (collectTagEnv Pkt.sourceTU.items) = enKeys_t5 := rfl
  have e6 : tagEnumNames (collectTagEnv Range.sourceTU.items) = [] := rfl
  have e7 : tagEnumNames (collectTagEnv Buf.sourceTU.items) = [] := rfl
  have e8 : tagEnumNames (collectTagEnv Addr.sourceTU.items) = [] := rfl
  have e9 : tagEnumNames (collectTagEnv Cid.sourceTU.items) = [] := rfl
  have e10 : tagEnumNames (collectTagEnv Pq.sourceTU.items) = [] := rfl
  have e11 : tagEnumNames (collectTagEnv Pv.sourceTU.items) = enKeys_t11 := rfl
  have e12 : tagEnumNames (collectTagEnv Pmtud.sourceTU.items) = [] := rfl
  have e13 : tagEnumNames (collectTagEnv Ringbuf.sourceTU.items) = [] := rfl
  have e14 : tagEnumNames (collectTagEnv Map.sourceTU.items) = [] := rfl
  have e15 : tagEnumNames (collectTagEnv Ksl.sourceTU.items) = [] := rfl
  have e16 : tagEnumNames (collectTagEnv Log.sourceTU.items) = enKeys_t16 := rfl
  have e17 : tagEnumNames (collectTagEnv Opl.sourceTU.items) = [] := rfl
  simp only [pre18, pre18EnumNames, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    tagEnumNames_append, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
    List.nil_append, List.append_assoc]

private theorem baseProg_tags_split :
    baseProg.tags = (pre18.flatMap fun tu => collectTagEnv tu.items) ++ collectTagEnv Conn.sourceTU.items := by
  have hcf : Ngtcp2.contractedFiles = pre18 ++ [Conn.sourceTU] := rfl
  rw [baseProg_tags_eq, hcf, List.flatMap_append]
  simp

theorem enumConst?_baseProg_none {k : String} (h : allEnumNames.all (· != k) = true) :
    enumConst? baseProg.tags k = none := by
  have hall : tagEnumNames baseProg.tags = allEnumNames := by
    rw [baseProg_tags_split, tagEnumNames_append, pre18_tagEnumNames]
    have e18 : tagEnumNames (collectTagEnv Conn.sourceTU.items) = enKeys_t18 := rfl
    rw [e18]; rfl
  exact enumConst?_none_of_tagEnumNames hall h

theorem enumConst?_baseProg_closing :
    enumConst? baseProg.tags "NGTCP2_CS_CLOSING" = some 5 := by
  rw [baseProg_tags_split]
  rw [enumConst?_append_of_none (enumConst?_none_of_tagEnumNames pre18_tagEnumNames (by decide))]
  rw [enumConst?_eq_findEnumConst]; decide

theorem enumConst?_baseProg_draining :
    enumConst? baseProg.tags "NGTCP2_CS_DRAINING" = some 6 := by
  rw [baseProg_tags_split]
  rw [enumConst?_append_of_none (enumConst?_none_of_tagEnumNames pre18_tagEnumNames (by decide))]
  rw [enumConst?_eq_findEnumConst]; decide

/-! ## 2. `WP` Rules for `.memberF`, `.addrOfF`, Enum Constants, and Function Pointers -/

theorem WP.member_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b o foff : Nat} {ty fty : CTy} {fld : String}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags ty fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) fty) fs) ctx mods)
        env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) ty) (.memberF .lval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure
  have hadd : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (foff : Int)) = Int64.ofInt ((o + foff : Nat) : Int) := by
    rw [int64_ofNat_toInt ho]; congr 1
  simp only [hfl, hadd, readPlace, bind, Option.bind, pure]

theorem WP.member_read_pointsTo {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b o foff : Nat} {q : Frac} {ty fty ptyF : CTy} {fld : String}
    {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hfl : fieldLayout? prog.tags ty fld = some (foff, fty))
    (ho : o < ptrDiffLimit)
    (hu : fty.unqual = ptyF.unqual)
    (hsk : scalarKind? fty = some sk)
    (hmods : mods.conflicts b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hs : PCMSt m (PointsTo prog.tags b (o + foff) q ptyF v ∗ R) F)
    (hk : Canon sk v →
      WP prog cfg ext n (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) ty) (.memberF .rval fld :: fs))
        ctx mods) env blks m os k) Φ := by
  have hrd : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readVal_unqual hu hs
  refine WP.of_exprPure ?_ (hk (readVal_canon hsk hrd))
  unfold stepExprPure
  have hadd : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (foff : Int)) = Int64.ofInt ((o + foff : Nat) : Int) := by
    rw [int64_ofNat_toInt ho]; congr 1
  simp only [hfl, hadd, readPlace_scalar hsk hmods hrd, bind, Option.bind, pure]

theorem WP.addrOf_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {off : Int64} {ty : CTy}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hobj : ty.unqual ≠ .void)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.ptr b off) (.ptr ty)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.ret (.lval b off ty) (.addrOfF :: fs)) ctx mods) env blks m os k) Φ := by
  have hb : bindingFn? prog.fnProtos ty = none := by
    unfold bindingFn?
    split
    · exact (hobj rfl).elim
    · rfl
  exact WP.of_exprPure (by simp [stepExprPure, addressOf, hb]) hk

theorem WP.var_enumConst {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {x : String} {ev : Int}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (henv : env.lookup x = none)
    (henum : enumConst? prog.tags x = some ev)
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (ofIntCast .i32 ev) (.int .i32)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure; simp [henv, henum]

theorem WP.var_fnPtr {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {x : String} {r : CTy} {ps : List CTy} {vr : Bool}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (henv : env.lookup x = none)
    (henum : enumConst? prog.tags x = none)
    (hproto : prog.fnProtos x = some (r, ps, vr))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.rval (.fnPtr x) (.fnPtr r ps vr)) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (.var x) fs) ctx mods) env blks m os k) Φ := by
  refine WP.of_exprPure ?_ hk
  unfold stepExprPure; simp [henv, henum, hproto]

/-! ## 3. Symbolic Field Ordering Lemma (`findStructField_le_of_before`) -/

private theorem alignUp_ge (off al : Nat) : off ≤ alignUp off al := by
  unfold alignUp
  split
  · exact Nat.le_refl _
  · next h =>
    have hal : 0 < al := by omega
    have hdiv := Nat.div_add_mod (off + al - 1) al
    have hmod := Nat.mod_lt (off + al - 1) hal
    have hmul : (off + al - 1) / al * al = al * ((off + al - 1) / al) := Nat.mul_comm _ _
    omega

private theorem memberBit_ge (bo fsz fa : Nat) (bw : Option Nat) : bo ≤ memberBit bo fsz fa bw := by
  have hbyte : bo ≤ 8 * alignUp ((bo + 7) / 8) fa := by
    have h1 := alignUp_ge ((bo + 7) / 8) fa
    omega
  cases bw with
  | none => exact hbyte
  | some w =>
    cases w with
    | zero => exact hbyte
    | succ w' =>
      dsimp only [memberBit]
      split
      · exact Nat.le_refl _
      · exact hbyte

private theorem findStructField_ge_bo (env : TypeEnv) (target : String) :
    ∀ (flds : List (String × CTy)) (bo off : Nat) (ty : CTy),
      findStructField env bo target flds = some (off, ty) → bo / 8 ≤ off
  | [], _, _, _, h => by cases h
  | (fname, fty) :: rest, bo, off, ty, h => by
    unfold findStructField at h
    dsimp only at h
    have hmb := memberBit_ge bo (if fty.bitWidth?.isSome then max 1 (alignofTy env fty) else sizeofTy env fty)
      (max 1 (alignofTy env fty)) fty.bitWidth?
    by_cases hfn : (fname == target) = true
    · simp only [hfn, ↓reduceIte] at h
      injection h with hpair; obtain ⟨rfl, _⟩ := Prod.mk.inj hpair; omega
    · simp only [hfn] at h
      have ih := findStructField_ge_bo env target rest _ off ty h; omega

theorem findStructField_le_of_before (env : TypeEnv) (f1 f2 : String) (ty1 ty2 : CTy)
    (hnb1 : ty1.bitWidth? = none) (hne : f1 ≠ f2) :
    ∀ (flds : List (String × CTy)) (bo o1 o2 : Nat),
      findStructField env bo f1 flds = some (o1, ty1) →
      findStructField env bo f2 flds = some (o2, ty2) →
      flds.findIdx (fun p => p.1 == f1) < flds.findIdx (fun p => p.1 == f2) →
      o1 + sizeofTy env ty1 ≤ o2
  | [], _, _, _, h1, _, _ => by cases h1
  | (fname, fty) :: rest, bo, o1, o2, h1, h2, hidx => by
    unfold findStructField at h1 h2
    dsimp only at h1 h2
    simp only [List.findIdx_cons] at hidx
    by_cases he1 : (fname == f1) = true
    · have hfn1 : fname = f1 := beq_iff_eq.mp he1
      subst hfn1
      have he2 : (fname == f2) = false := beq_eq_false_iff_ne.mpr hne
      simp only [he1, ↓reduceIte] at h1
      simp only [he2, Bool.false_eq_true, ↓reduceIte] at h2
      have htyEq : fty = ty1 := by
        injection h1 with hpair
        have := (Prod.mk.inj hpair).2
        cases fty with
        | bitField _ _ _ =>
          cases hty1 : ty1 <;> simp_all [CTy.bitWidth?]
        | _ => exact this
      subst htyEq
      injection h1 with hpair
      have ho1 : memberBit bo (if fty.bitWidth?.isSome then max 1 (alignofTy env fty) else sizeofTy env fty)
          (max 1 (alignofTy env fty)) fty.bitWidth? / 8 = o1 := (Prod.mk.inj hpair).1
      rw [hnb1] at ho1
      simp only [memberBit] at ho1
      have hge := findStructField_ge_bo env f2 rest _ o2 ty2 h2
      rw [hnb1, Option.getD_none] at hge
      simp only [memberBit] at hge
      omega
    · have he1f : (fname == f1) = false := Bool.eq_false_iff.mpr he1
      simp only [he1f, Bool.false_eq_true, ↓reduceIte] at h1 hidx
      by_cases he2 : (fname == f2) = true
      · simp only [he2, ↓reduceIte] at hidx; omega
      · have he2f : (fname == f2) = false := Bool.eq_false_iff.mpr he2
        simp only [he2f, Bool.false_eq_true, ↓reduceIte] at h2 hidx
        exact findStructField_le_of_before env f1 f2 ty1 ty2 hnb1 hne rest _ o1 o2 h1 h2 (by omega)

/-! ## 4. Generic DAG Runner & 1-Arg Forwarding Wrapper Proof (handles 23/59 Conn APIs!) -/

/-- Generic runner for a non-void, loop-free DAG function with empty `modSet`. -/
theorem run_dag_nonvoid_empty {prog : Prog} {env : Env} {m0 m : Mem} {os0 os : OSState}
    {c : FnContract Unit} {fn : FnDef} {args : List Val}
    {S : PCMFnSpec} {g : S.ghost} {R : PProp}
    (ok : String → Bool)
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hnv : fn.retTy.isVoid = false)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true ∨ (∃ r ps vr, fn.retTy.unqual = .fnPtr r ps vr))
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, S.paramTys, false))
    (hSret : S.retTy = fn.retTy) (hSvar : S.variadic = false)
    (hco : coerceCallArgs m S.paramTys false (args.map (·, .void)) = some args)
    (hlf : stmtOk ok fn.body = true)
    (hparOk : ∀ p ∈ fn.params, ok p.name = false)
    (henv : envOk ok (prog.fnStatics fn.name ++ prog.globalEnv))
    (henum : ∀ f, ok f = true → enumConst? prog.tags f = none)
    (hcallees : ∀ f, ok f = true → CalleeTerminates prog strict Libc.ExtStep f)
    (hValid : ∀ n, PCMFnValid prog strict noExt n fn.name S)
    (hsInit : PCMSt m (S.pre g args ∗ R) (frameHalfPCM m (writes [])))
    (hpreOS : S.preOS g args os)
    (hPost : ∀ rv m' os', PCMSt m' (S.post g args rv ∗ R) (frameHalfPCM m (writes [])) →
      S.postOS g args os rv os' →
      PCMRetCanon fn.retTy rv ∧
      (FramePreserved m m' (writes []) → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' ())) :
    SafetyOblig prog env m0 os0 c m os args := by
  unfold SafetyOblig
  obtain ⟨s, hcall, hd⟩ := stepDet_callState_eq (prog := prog) (cfg := strict) (env := env)
    (m := m) (os := os) (args := args) hp
  rw [hname]
  refine ⟨s, hcall, ?_⟩
  have hwp_all : ∀ n, WP prog strict noExt n s
      (fun rv m' _ => PCMSt m' pemp (frameHalfPCM m (writes [])) ∧
        ValHasCTy fn.retTy rv ∧
        (FramePreserved m m' (writes []) → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' ())) := by
    intro n
    have hsig : (CTy.fnPtr fn.retTy S.paramTys false).unqual = .fnPtr S.retTy S.paramTys S.variadic := by
      simp [CTy.unqual, hSret, hSvar]
    refine WP.call g hd (hValid n) hsig (hSvar ▸ hco) hsInit hpreOS ?_
    intro rv m' os' hsPost hpostOS
    obtain ⟨hrc, hcp⟩ := hPost rv m' os' hsPost hpostOS
    have hcv := castVal_self_of_retCanon (m := m') hretScal hrc
    have hretOk : fn.retTy.isVoid = true ∨ (scalarKind? fn.retTy).isSome = true := by
      right; rw [← scalarKind?_unqual]
      rcases hretScal with hint | hptr | ⟨r, ps, vr, hfn⟩
      · unfold CTy.isIntLike at hint; cases hu : fn.retTy.unqual <;> simp [hu] at hint ⊢
        · rfl
        · rename_i isU; cases isU <;> rfl
      · unfold CTy.isPtr at hptr; cases hu : fn.retTy.unqual <;> simp [hu] at hptr ⊢; rfl
      · rw [hfn]; rfl
    have hfs : m'.freeStack [] = m' := freeStack_nil m'
    refine WP.of_det (s' := .returned rv m' os') ?_ (WP.ret ⟨hsPost.pemp_of_any, valHasCTy_of_retCanon hretOk hrc, hcp⟩)
    unfold stepDet; simp [Cont.topRetTy, hnv, hcv, unwindReturn, hfs]
  obtain ⟨hsafe, hpost⟩ := adequacy_frameHalf_call hd hwp_all
  have hterm := terminatesSafely_of_safe_call ok hd hf hlf hparOk henv henum hcallees hsafe
  refine ⟨hsafe, hterm, ?_⟩
  intro rv m' os' hstar
  obtain ⟨_, ⟨hty, hcp⟩, hfr⟩ := hpost rv m' os' hstar
  refine ⟨fun h => (hnotVer (hname ▸ h)).elim, hretEq ▸ hty, hcp hfr,
    framePreserved_of_empty hfr, kept_of_empty kept hfr⟩

/-- Generic `PCMBodyValid` for ANY 1-arg forwarding wrapper `ret foo(T *conn) { return foo2(conn); }`! -/
def forward1Spec (fn : FnDef) (S2 : PCMFnSpec) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := S2.ghost
  pre := S2.pre
  post := S2.post
  preOS := S2.preOS
  postOS := S2.postOS

theorem forward1_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {f2 : String} {S2 : PCMFnSpec}
    {p1Ty p2Ty : CTy} {p1Name : String}
    (hparams : fn.params = [⟨p1Name, p1Ty⟩])
    (hbody : fn.body = .block [.returnStmt (some (.call (.var f2) [.var p1Name]))])
    (hvar : S2.variadic = false)
    (hp1Ptr : p1Ty.isPtr = true) (hp2Ty : S2.paramTys = [p2Ty]) (hp2Ptr : p2Ty.isPtr = true)
    (hretNv : fn.retTy.isVoid = false)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true ∨ (∃ r ps vr, fn.retTy.unqual = .fnPtr r ps vr))
    (hpostCan : ∀ g args rv h, S2.post g args rv h → PCMRetCanon fn.retTy rv)
    (hneParam : f2 ≠ p1Name)
    (hgenv : (prog.fnStatics fn.name ++ prog.globalEnv).lookup f2 = none)
    (henum : enumConst? prog.tags f2 = none)
    (hproto2 : prog.fnProtos f2 = some (S2.retTy, S2.paramTys, false))
    (hValid2 : PCMFnValid prog cfg ext n f2 S2) :
    PCMBodyValid prog cfg ext n fn.name fn (forward1Spec fn S2) := by
  intro args argVals g F m os env blks fs ctx k Φ hco hsPre hpreOS hk
  have hsk1 : scalarKind? p1Ty = some .ptr := by
    rw [← scalarKind?_unqual]; unfold CTy.isPtr at hp1Ptr; cases hu : p1Ty.unqual <;> simp [hu] at hp1Ptr ⊢; rfl
  have ⟨arg, hargsEq, hcanArg⟩ : ∃ arg, args = [arg] ∧ Canon .ptr arg := by
    unfold forward1Spec at hco; rw [hparams] at hco
    unfold coerceCallArgs at hco
    cases argVals with
    | nil => simp [guard, Alternative.failure, Option.bind] at hco
    | cons av rest =>
      cases rest with
      | cons _ _ => simp [guard, Alternative.failure, Option.bind] at hco
      | nil =>
        simp only [List.map_singleton, List.length_singleton, Bool.false_eq_true, ↓reduceIte,
          guard, pure, Pure.pure, bind, Option.bind, beq_self_eq_true, List.zip_cons_cons,
          List.zip_nil_right, List.mapM_cons, List.mapM_nil] at hco
        cases hc : castVal m p1Ty av.1 with
        | none => rw [hc] at hco; cases hco
        | some cv =>
          rw [hc] at hco
          simp only [Option.some.injEq] at hco
          refine ⟨cv, hco.symm, ?_⟩
          unfold castVal at hc; unfold CTy.isPtr at hp1Ptr
          cases hu : p1Ty.unqual <;> simp [hu] at hp1Ptr hc
          simp only [CTy.isVoid, CTy.intKind?, CTy.unqual, Bool.false_eq_true, ↓reduceIte] at hc
          cases hv : av.1 <;> simp [hv] at hc
          · obtain ⟨_, rfl⟩ := hc; trivial
          · subst hc; trivial
          · subst hc; trivial
  subst hargsEq
  have hencArg : ∃ bs, encodeTyped? p1Ty.stripConst arg = some bs := by
    rw [← encodeTyped?_unqual, stripConst_unqual]
    unfold CTy.isPtr at hp1Ptr; cases hu : p1Ty.unqual <;> simp [hu] at hp1Ptr
    unfold Canon at hcanArg
    cases arg with
    | ptr b off => exact ⟨Mem.encodePtr b off, by simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?]⟩
    | null => exact ⟨Mem.encodeNull, by simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?]⟩
    | _ => simp at hcanArg
  obtain ⟨bsArg, hencArg⟩ := hencArg
  have hsz1 : sizeofTy prog.tags p1Ty = 8 := by
    rw [← sizeofTy_unqual]; unfold CTy.isPtr at hp1Ptr; cases hu : p1Ty.unqual <;> simp [hu] at hp1Ptr; simp [sizeofTy, sizeofAux]
  have hal1 : alignofTy prog.tags p1Ty = 8 := by
    rw [← alignofTy_unqual]; unfold CTy.isPtr at hp1Ptr; cases hu : p1Ty.unqual <;> simp [hu] at hp1Ptr; simp [alignofTy, alignofAux]
  have hszLt : max 1 (sizeofTy prog.tags p1Ty) < ptrDiffLimit := by rw [hsz1]; decide
  have halPos : 0 < max 1 (alignofTy prog.tags p1Ty) := by rw [hal1]; decide
  have hbaZ : (0 : UInt64).toNat % max 1 (alignofTy prog.tags p1Ty) = 0 := by rw [hal1]; decide
  refine ⟨?_, ?_⟩
  · have hsU0 := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := p1Ty) (base := 0) hsPre
      hszLt halPos hbaZ (by rw [hal1]; decide)
    cases ha0 : m.alloc (max 1 (sizeofTy prog.tags p1Ty)) (max 1 (alignofTy prog.tags p1Ty))
        .rw .stack 0 (fun _ => .undef) hszLt halPos hbaZ with
    | mk bid0 mA0 =>
      simp only [ha0] at hsU0
      obtain ⟨mW0, hwr0, _⟩ := PCMSt.write_stackSlotUninit hsU0 (stripConst_unqual p1Ty)
        (isConst_stripConst p1Ty) hencArg
      refine ⟨(p1Name, bid0, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv), [bid0], mW0, ?_⟩
      simp only [hparams, List.length_singleton, List.take_succ_cons, List.take_zero,
        List.zip_cons_cons, List.zip_nil_right, pushCallParams, hszLt, halPos, hbaZ, ↓reduceDIte,
        ha0, hwr0, Option.bind]
  · intro base callEnv callBlks m1 hpush
    simp only [hparams, List.length_singleton, List.take_succ_cons, List.take_zero,
      List.zip_cons_cons, List.zip_nil_right, pushCallParams, hszLt, halPos, ↓reduceDIte] at hpush
    split at hpush
    · rename_i hba
      cases ha : m.alloc (max 1 (sizeofTy prog.tags p1Ty)) (max 1 (alignofTy prog.tags p1Ty))
          .rw .stack (base 0) (fun _ => .undef) hszLt halPos hba with
      | mk bid mA =>
        simp only [ha, Option.bind] at hpush
        cases hw : Sem.writeVal mA bid 0 p1Ty.stripConst arg with
        | none => simp [hw] at hpush
        | some mW =>
          simp only [hw, Option.some.injEq, Prod.mk.injEq] at hpush
          obtain ⟨rfl, rfl, rfl⟩ := hpush
          have hsU := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := p1Ty) hsPre
            hszLt halPos hba (by rw [hal1]; decide)
          simp only [ha] at hsU
          obtain ⟨mW', hwr', hsW⟩ := PCMSt.write_stackSlotUninit hsU (stripConst_unqual p1Ty)
            (isConst_stripConst p1Ty) hencArg
          have hmEq : mW = mW' := by rw [hw] at hwr'; exact Option.some.inj hwr'
          subst hmEq
          rw [hbody]
          -- Step: block -> returnStmt -> call -> var f2 -> callFnF -> var p1Name -> callArgF -> callFn!
          refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
          have henvF2 : ((p1Name, bid, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup f2 = none := by
            simp only [List.lookup, beq_eq_false_iff_ne.mpr hneParam]; exact hgenv
          refine WP.var_fnPtr henvF2 henum hproto2 ?_
          refine WP.of_det rfl ?_
          have hreadArg : Sem.readVal prog.tags mW bid 0 p1Ty = some arg :=
            PCMSt.read_stackSlot rfl hsW
          refine WP.of_exprPure (m' := mW) (mods' := [])
            (es' := .ret (.rval arg p1Ty.decay) [.callArgF f2 (.fnPtr S2.retTy S2.paramTys false) [] []]) ?_ ?_
          · unfold stepExprPure
            have hlkP : ((p1Name, bid, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup p1Name = some (bid, p1Ty) := by
              simp [List.lookup]
            have hnomod : ModSet.conflicts [] bid 0 (sizeofTy prog.tags p1Ty) = false := rfl
            simp only [hlkP, readPlace_scalar hsk1 hnomod hreadArg, Option.orElse, Option.map]
          · have hco2 : coerceCallArgs mW S2.paramTys S2.variadic [(arg, p1Ty.decay)] = some [arg] := by
              rw [hvar, hp2Ty]
              unfold coerceCallArgs
              have hcast2 : castVal mW p2Ty arg = some arg := by
                unfold castVal; unfold CTy.isPtr at hp2Ptr
                cases hu : p2Ty.unqual <;> simp [hu] at hp2Ptr ⊢
                unfold Canon at hcanArg; cases arg <;> simp [CTy.isVoid, CTy.intKind?, CTy.unqual] at hcanArg ⊢
              simp [guard, List.mapM, List.mapM.loop, hcast2]
            have hsig2 : (CTy.fnPtr S2.retTy S2.paramTys false).unqual = .fnPtr S2.retTy S2.paramTys S2.variadic := by
              simp [CTy.unqual, hvar]
            have hd2 : stepDet prog cfg (.running (.expr (.ret (.rval arg p1Ty.decay)
                [.callArgF f2 (.fnPtr S2.retTy S2.paramTys false) [] []]) .returnVal [])
                ((p1Name, bid, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)) [] mW os
                (.blockEnd ((p1Name, bid, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)) [bid]
                  (.callFrame env blks fn.retTy (.block [.returnStmt (some (.call (.var f2) [.var p1Name]))]) fs ctx k))) =
                some (.callFn f2 (.fnPtr S2.retTy S2.paramTys false) [(arg, p1Ty.decay)] [] .returnVal
                  ((p1Name, bid, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)) [] mW os
                  (.blockEnd ((p1Name, bid, p1Ty) :: (prog.fnStatics fn.name ++ prog.globalEnv)) [bid]
                    (.callFrame env blks fn.retTy (.block [.returnStmt (some (.call (.var f2) [.var p1Name]))]) fs ctx k))) := by
              cases arg <;> rfl
            refine WP.call (S := S2) g hd2 hValid2 hsig2 hco2 (hsW.conseq (psep_comm _ _).mp) hpreOS ?_
            intro rv m' os' hsPost hpostOS
            have hrc : PCMRetCanon fn.retTy rv := by
              obtain ⟨h, hP, _, _⟩ := hsPost.drop_right
              exact hpostCan g [arg] rv h hP
            have hcv := castVal_self_of_retCanon (m := m') hretScal hrc
            have hsFree := PCMSt.free_stackSlot (hsPost.conseq (psep_comm _ _).mp)
            refine WP.return_val_pcm (v := rv) (cv := rv) rfl hretNv hcv rfl hsFree (fun hP => ?_)
            exact hk rv _ os' hP hpostOS
    · cases hpush

/-! ## 5. Struct Field Type Helpers for `ngtcp2_conn` and Nested Structs -/

def connFieldTy (fld : String) : CTy :=
  match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn" with
  | some (.structDef flds _) => (flds.lookup fld).getD .void
  | _ => .void

def pktnsFieldTy (fld : String) : CTy :=
  match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_pktns" with
  | some (.structDef flds _) => (flds.lookup fld).getD .void
  | _ => .void

def anonFieldTy (ty : CTy) (fld : String) : CTy :=
  match ty.unqual with
  | .anonStruct flds => (flds.lookup fld).getD .void
  | _ => .void

theorem fieldLayout?_anon {env : TypeEnv} {ty fty : CTy} {fld : String}
    (h : match ty.unqual with
      | .anonStruct flds => flds.lookup fld = some fty
      | _ => False)
    (hnb : fty.bitWidth? = none) :
    ∃ foff, fieldLayout? env ty fld = some (foff, fty) := by
  cases hu : ty.unqual <;> simp only [hu] at h
  all_goals try exact h.elim
  rename_i flds
  have hfl := fieldLayout?_exists_of_anonStruct (env := env) h hnb
  unfold fieldLayout? at hfl ⊢
  simp only [hu] at hfl ⊢
  exact hfl

end Ngtcp2.Proof
