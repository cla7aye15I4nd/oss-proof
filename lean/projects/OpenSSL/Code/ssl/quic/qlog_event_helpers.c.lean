import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QlogEventHelpers

open C99

c_tu_begin sourceTU "ssl/quic/qlog_event_helpers.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef uint64_t QUIC_PN;

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_typedef struct {
  unsigned char token[16];
} QUIC_STATELESS_RESET_TOKEN;

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_time2ticks(OSSL_TIME t) {
  return t.t;
}

c_fwd struct qlog_st;

c_typedef struct qlog_st QLOG;

c_enum {
  QLOG_EVENT_TYPE_NONE,
  QLOG_EVENT_TYPE_connectivity_connection_started,
  QLOG_EVENT_TYPE_connectivity_connection_state_updated,
  QLOG_EVENT_TYPE_connectivity_connection_closed,
  QLOG_EVENT_TYPE_transport_parameters_set,
  QLOG_EVENT_TYPE_transport_packet_sent,
  QLOG_EVENT_TYPE_transport_packet_received,
  QLOG_EVENT_TYPE_recovery_packet_lost,
  QLOG_EVENT_TYPE_NUM
};

c_proto int ossl_qlog_event_try_begin(QLOG * qlog, uint32_t event_type, const char * event_cat, const char * event_name, const char * event_combined_name);

c_proto void ossl_qlog_event_end(QLOG * qlog);

c_proto void ossl_qlog_group_begin(QLOG * qlog, const char * name);

c_proto void ossl_qlog_group_end(QLOG * qlog);

c_proto void ossl_qlog_array_begin(QLOG * qlog, const char * name);

c_proto void ossl_qlog_array_end(QLOG * qlog);

c_proto void ossl_qlog_str(QLOG * qlog, const char * name, const char * value);

c_proto void ossl_qlog_str_len(QLOG * qlog, const char * name, const char * value, size_t value_len);

c_proto void ossl_qlog_u64(QLOG * qlog, const char * name, uint64_t value);

c_proto void ossl_qlog_bool(QLOG * qlog, const char * name, _Bool value);

c_proto void ossl_qlog_bin(QLOG * qlog, const char * name, const void * value, size_t value_len);

c_typedef struct {
  const unsigned char * curr;
  const unsigned char * msgstart;
  size_t remaining;
} PACKET;

c_fn static inline void packet_forward(PACKET * pkt, size_t len) {
  pkt->curr += len;
  pkt->remaining -= len;
}

c_fn static inline size_t PACKET_remaining(const PACKET * pkt) {
  return pkt->remaining;
}

c_fn static inline const unsigned char * PACKET_data(const PACKET * pkt) {
  return pkt->curr;
}

c_fn static inline int PACKET_buf_init(PACKET * pkt, const unsigned char * buf, size_t len) {
  if (len > (size_t)((18446744073709551615UL) / 2))
    return 0;
  pkt->curr = pkt->msgstart = buf;
  pkt->remaining = len;
  return 1;
}

c_fn static inline int PACKET_forward(PACKET * pkt, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_pkt_type_is_encrypted(uint32_t pkt_type) {
  switch (pkt_type) {
  case 4:
  case 6:
    return 0;
  default:
    return 1;
  }
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_pkt_type_has_pn(uint32_t pkt_type) {
  return ossl_quic_pkt_type_is_encrypted(pkt_type);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_pkt_type_has_scid(uint32_t pkt_type) {
  return pkt_type != 5;
}

c_struct quic_pkt_hdr_st {
  unsigned int type : 8;
  unsigned int spin_bit : 1;
  unsigned int key_phase : 1;
  unsigned int pn_len : 4;
  unsigned int partial : 1;
  unsigned int fixed : 1;
  unsigned int unused : 4;
  unsigned int reserved : 2;
  uint32_t version;
  QUIC_CONN_ID dst_conn_id;
  QUIC_CONN_ID src_conn_id;
  unsigned char pn[4];
  const unsigned char * token;
  size_t token_len;
  size_t len;
  const unsigned char * data;
};

c_typedef struct quic_pkt_hdr_st QUIC_PKT_HDR;

c_fwd struct quic_fifd_st;

c_typedef struct quic_fifd_st QUIC_FIFD;

c_struct ossl_qtx_iovec_st {
  const unsigned char * buf;
  size_t buf_len;
};

c_typedef struct ossl_qtx_iovec_st OSSL_QTX_IOVEC;

c_struct ossl_quic_ack_range_st {
  QUIC_PN start;
  QUIC_PN end;
};

c_typedef struct ossl_quic_ack_range_st OSSL_QUIC_ACK_RANGE;

c_struct ossl_quic_frame_ack_st {
  OSSL_QUIC_ACK_RANGE * ack_ranges;
  size_t num_ack_ranges;
  OSSL_TIME delay_time;
  uint64_t ect0;
  uint64_t ect1;
  uint64_t ecnce;
  unsigned int ecn_present : 1;
};

c_typedef struct ossl_quic_frame_ack_st OSSL_QUIC_FRAME_ACK;

c_struct ossl_quic_frame_stream_st {
  uint64_t stream_id;
  uint64_t offset;
  uint64_t len;
  const unsigned char * data;
  unsigned int has_explicit_len : 1;
  unsigned int is_fin : 1;
};

c_typedef struct ossl_quic_frame_stream_st OSSL_QUIC_FRAME_STREAM;

c_struct ossl_quic_frame_crypto_st {
  uint64_t offset;
  uint64_t len;
  const unsigned char * data;
};

c_typedef struct ossl_quic_frame_crypto_st OSSL_QUIC_FRAME_CRYPTO;

c_struct ossl_quic_frame_reset_stream_st {
  uint64_t stream_id;
  uint64_t app_error_code;
  uint64_t final_size;
};

c_typedef struct ossl_quic_frame_reset_stream_st OSSL_QUIC_FRAME_RESET_STREAM;

c_struct ossl_quic_frame_stop_sending_st {
  uint64_t stream_id;
  uint64_t app_error_code;
};

c_typedef struct ossl_quic_frame_stop_sending_st OSSL_QUIC_FRAME_STOP_SENDING;

c_struct ossl_quic_frame_new_conn_id_st {
  uint64_t seq_num;
  uint64_t retire_prior_to;
  QUIC_CONN_ID conn_id;
  QUIC_STATELESS_RESET_TOKEN stateless_reset;
};

c_typedef struct ossl_quic_frame_new_conn_id_st OSSL_QUIC_FRAME_NEW_CONN_ID;

c_struct ossl_quic_frame_conn_close_st {
  unsigned int is_app : 1;
  uint64_t error_code;
  uint64_t frame_type;
  char * reason;
  size_t reason_len;
};

c_typedef struct ossl_quic_frame_conn_close_st OSSL_QUIC_FRAME_CONN_CLOSE;

c_proto int ossl_quic_wire_peek_frame_header(PACKET * pkt, uint64_t * type, int * was_minimal);

c_proto int ossl_quic_wire_peek_frame_ack_num_ranges(const PACKET * pkt, uint64_t * total_ranges);

c_proto int ossl_quic_wire_decode_frame_ack(PACKET * pkt, uint32_t ack_delay_exponent, OSSL_QUIC_FRAME_ACK * ack, uint64_t * total_ranges);

c_proto int ossl_quic_wire_decode_frame_reset_stream(PACKET * pkt, OSSL_QUIC_FRAME_RESET_STREAM * f);

c_proto int ossl_quic_wire_decode_frame_stop_sending(PACKET * pkt, OSSL_QUIC_FRAME_STOP_SENDING * f);

c_proto int ossl_quic_wire_decode_frame_crypto(PACKET * pkt, int nodata, OSSL_QUIC_FRAME_CRYPTO * f);

c_proto int ossl_quic_wire_decode_frame_new_token(PACKET * pkt, const unsigned char * * token, size_t * token_len);

c_proto int ossl_quic_wire_decode_frame_stream(PACKET * pkt, int nodata, OSSL_QUIC_FRAME_STREAM * f);

c_proto int ossl_quic_wire_decode_frame_max_data(PACKET * pkt, uint64_t * max_data);

c_proto int ossl_quic_wire_decode_frame_max_stream_data(PACKET * pkt, uint64_t * stream_id, uint64_t * max_stream_data);

c_proto int ossl_quic_wire_decode_frame_max_streams(PACKET * pkt, uint64_t * max_streams);

c_proto int ossl_quic_wire_decode_frame_data_blocked(PACKET * pkt, uint64_t * max_data);

c_proto int ossl_quic_wire_decode_frame_stream_data_blocked(PACKET * pkt, uint64_t * stream_id, uint64_t * max_stream_data);

c_proto int ossl_quic_wire_decode_frame_streams_blocked(PACKET * pkt, uint64_t * max_streams);

c_proto int ossl_quic_wire_decode_frame_new_conn_id(PACKET * pkt, OSSL_QUIC_FRAME_NEW_CONN_ID * f);

c_proto int ossl_quic_wire_decode_frame_retire_conn_id(PACKET * pkt, uint64_t * seq_num);

c_proto int ossl_quic_wire_decode_frame_path_challenge(PACKET * pkt, uint64_t * data);

c_proto int ossl_quic_wire_decode_frame_path_response(PACKET * pkt, uint64_t * data);

c_proto int ossl_quic_wire_decode_frame_conn_close(PACKET * pkt, OSSL_QUIC_FRAME_CONN_CLOSE * f);

c_proto size_t ossl_quic_wire_decode_padding(PACKET * pkt);

c_proto int ossl_quic_wire_decode_frame_ping(PACKET * pkt);

c_proto int ossl_quic_wire_decode_frame_handshake_done(PACKET * pkt);

c_struct quic_terminate_cause_st {
  uint64_t error_code;
  uint64_t frame_type;
  const char * reason;
  size_t reason_len;
  unsigned int app : 1;
  unsigned int remote : 1;
};

c_typedef struct quic_terminate_cause_st QUIC_TERMINATE_CAUSE;

c_fwd struct quic_cfq_item_st;

c_typedef struct quic_cfq_item_st QUIC_CFQ_ITEM;

c_struct quic_cfq_item_st {
  QUIC_CFQ_ITEM * pkt_prev;
  QUIC_CFQ_ITEM * pkt_next;
};

c_fwd struct ossl_ackm_tx_pkt_st;

c_typedef struct ossl_ackm_tx_pkt_st OSSL_ACKM_TX_PKT;

c_struct ossl_ackm_tx_pkt_st {
  QUIC_PN pkt_num;
  size_t num_bytes;
  OSSL_TIME time;
  QUIC_PN largest_acked;
  unsigned int pkt_space : 2;
  unsigned int is_inflight : 1;
  unsigned int is_ack_eliciting : 1;
  unsigned int is_pto_probe : 1;
  unsigned int is_mtu_probe : 1;
  void (*on_lost)(void *);
  void (*on_acked)(void *);
  void (*on_discarded)(void *);
  void * cb_arg;
  struct {
    OSSL_ACKM_TX_PKT * next;
    OSSL_ACKM_TX_PKT * prev;
  } ossl_list_tx_history;
  struct ossl_ackm_tx_pkt_st * anext;
  struct ossl_ackm_tx_pkt_st * lnext;
};

c_struct quic_txpim_pkt_st {
  OSSL_ACKM_TX_PKT ackm_pkt;
  QUIC_CFQ_ITEM * retx_head;
  QUIC_FIFD * fifd;
  unsigned char pkt_type;
  unsigned int had_handshake_done_frame : 1;
  unsigned int had_max_data_frame : 1;
  unsigned int had_max_streams_bidi_frame : 1;
  unsigned int had_max_streams_uni_frame : 1;
  unsigned int had_ack_frame : 1;
  unsigned int had_conn_close : 1;
};

c_typedef struct quic_txpim_pkt_st QUIC_TXPIM_PKT;

c_fn void ossl_qlog_event_connectivity_connection_started(QLOG * qlog, const QUIC_CONN_ID * init_dcid) {
  {
    QLOG * qlog_instance = (qlog);
    uint32_t qlog_event_type = QLOG_EVENT_TYPE_connectivity_connection_started;
    if (ossl_qlog_event_try_begin(qlog_instance, qlog_event_type, "connectivity", "connection_started", "connectivity:connection_started")) {
      ossl_qlog_str(qlog_instance, ("protocol"), ("quic"));
      ossl_qlog_bin(qlog_instance, (("dst_cid")), ((init_dcid)->id), ((init_dcid)->id_len));
      ossl_qlog_event_end(qlog_instance);
    }
  }
}

c_fn static const char * map_state_to_qlog(uint32_t state, int handshake_complete, int handshake_confirmed) {
  switch (state) {
  default:
  case 0:
    return ((void *)0);
  case 1:
    if (handshake_confirmed)
      return "handshake_confirmed";
    else
      if (handshake_complete)
        return "handshake_complete";
      else
        return "attempted";
  case 2:
    return "closing";
  case 3:
    return "draining";
  case 4:
    return "closed";
  }
}

c_fn void ossl_qlog_event_connectivity_connection_state_updated(QLOG * qlog, uint32_t old_state, uint32_t new_state, int handshake_complete, int handshake_confirmed) {
  const char * state_s;
  {
    QLOG * qlog_instance = (qlog);
    uint32_t qlog_event_type = QLOG_EVENT_TYPE_connectivity_connection_state_updated;
    if (ossl_qlog_event_try_begin(qlog_instance, qlog_event_type, "connectivity", "connection_state_updated", "connectivity:connection_state_updated")) {
      state_s = map_state_to_qlog(new_state, handshake_complete, handshake_confirmed);
      if (state_s != ((void *)0))
        ossl_qlog_str(qlog_instance, ("state"), (state_s));
      ossl_qlog_event_end(qlog_instance);
    }
  }
}

c_fn static const char * quic_err_to_qlog(uint64_t error_code) {
  switch (error_code) {
  case 1:
    return "internal_error";
  case 2:
    return "connection_refused";
  case 3:
    return "flow_control_error";
  case 4:
    return "stream_limit_error";
  case 5:
    return "stream_state_error";
  case 6:
    return "final_size_error";
  case 7:
    return "frame_encoding_error";
  case 8:
    return "transport_parameter_error";
  case 9:
    return "connection_id_limit_error";
  case 10:
    return "protocol_violation";
  case 11:
    return "invalid_token";
  case 12:
    return "application_error";
  case 13:
    return "crypto_buffer_exceeded";
  case 14:
    return "key_update_error";
  case 15:
    return "aead_limit_reached";
  case 16:
    return "no_viable_path";
  default:
    return ((void *)0);
  }
}

c_fn void ossl_qlog_event_connectivity_connection_closed(QLOG * qlog, const QUIC_TERMINATE_CAUSE * tcause) {
  {
    QLOG * qlog_instance = (qlog);
    uint32_t qlog_event_type = QLOG_EVENT_TYPE_connectivity_connection_closed;
    if (ossl_qlog_event_try_begin(qlog_instance, qlog_event_type, "connectivity", "connection_closed", "connectivity:connection_closed")) {
      ossl_qlog_str(qlog_instance, ("owner"), (tcause->remote ? "remote" : "local"));
      if (tcause->app) {
        ossl_qlog_u64(qlog_instance, ("application_code"), (tcause->error_code));
      } else {
        const char * m = quic_err_to_qlog(tcause->error_code);
        char ce[32];
        if (tcause->error_code >= 256 && tcause->error_code <= 511) {
          snprintf(ce, (sizeof((ce))), "crypto_error_0x%03llx", (unsigned long long)tcause->error_code);
          m = ce;
        }
        if (m != ((void *)0))
          ossl_qlog_str(qlog_instance, ("connection_code"), (m));
        else
          ossl_qlog_u64(qlog_instance, ("connection_code"), (tcause->error_code));
      }
      ossl_qlog_str_len(qlog_instance, ("reason"), (tcause->reason), (tcause->reason_len));
      ossl_qlog_event_end(qlog_instance);
    }
  }
}

c_fn static const char * quic_pkt_type_to_qlog(uint32_t pkt_type) {
  switch (pkt_type) {
  case 1:
    return "initial";
  case 3:
    return "handshake";
  case 2:
    return "0RTT";
  case 5:
    return "1RTT";
  case 6:
    return "version_negotiation";
  case 4:
    return "retry";
  default:
    return "unknown";
  }
}

c_fn void ossl_qlog_event_recovery_packet_lost(QLOG * qlog, const QUIC_TXPIM_PKT * tpkt) {
  {
    QLOG * qlog_instance = (qlog);
    uint32_t qlog_event_type = QLOG_EVENT_TYPE_recovery_packet_lost;
    if (ossl_qlog_event_try_begin(qlog_instance, qlog_event_type, "recovery", "packet_lost", "recovery:packet_lost")) {
      {
        ossl_qlog_group_begin(qlog_instance, ("header"));
        ossl_qlog_str(qlog_instance, ("packet_type"), (quic_pkt_type_to_qlog(tpkt->pkt_type)));
        if (ossl_quic_pkt_type_has_pn(tpkt->pkt_type))
          ossl_qlog_u64(qlog_instance, ("packet_number"), (tpkt->ackm_pkt.pkt_num));
        ossl_qlog_group_end(qlog_instance);
      }
      ossl_qlog_event_end(qlog_instance);
    }
  }
}

c_fn static void ignore_res(int x) {
}

c_fn static int log_frame_actual(QLOG * qlog_instance, PACKET * pkt, size_t * need_skip) {
  uint64_t frame_type;
  OSSL_QUIC_FRAME_ACK ack;
  OSSL_QUIC_ACK_RANGE ack_ranges[32];
  uint64_t num_ranges;
  uint64_t total_ranges;
  size_t i;
  PACKET orig_pkt = *pkt;
  if (!ossl_quic_wire_peek_frame_header(pkt, &frame_type, ((void *)0))) {
    *need_skip = (18446744073709551615UL);
    return 0;
  }
  switch (frame_type) {
  case 0:
    ossl_qlog_str(qlog_instance, ("frame_type"), ("padding"));
  ossl_qlog_u64(qlog_instance, ("payload_length"), (ossl_quic_wire_decode_padding(pkt)));
  break;
  case 1:
    if (!ossl_quic_wire_decode_frame_ping(pkt))
      goto unknown;
  ossl_qlog_str(qlog_instance, ("frame_type"), ("ping"));
  break;
  case 2:
  case 3:
    if (!ossl_quic_wire_peek_frame_ack_num_ranges(pkt, &num_ranges))
      goto unknown;
  ack.ack_ranges = ack_ranges;
  ack.num_ack_ranges = ((sizeof((ack_ranges))) / (sizeof(((ack_ranges)[0]))));
  if (!ossl_quic_wire_decode_frame_ack(pkt, 3, &ack, &total_ranges))
    goto unknown;
  ossl_qlog_str(qlog_instance, ("frame_type"), ("ack"));
  ossl_qlog_u64(qlog_instance, ("ack_delay"), ((ossl_time2ticks(ack.delay_time) / (((uint64_t)1000000000) / 1000))));
  if (ack.ecn_present) {
    ossl_qlog_u64(qlog_instance, ("ect1"), (ack.ect0));
    ossl_qlog_u64(qlog_instance, ("ect0"), (ack.ect1));
    ossl_qlog_u64(qlog_instance, ("ce"), (ack.ecnce));
  }
  {
    ossl_qlog_array_begin(qlog_instance, ("acked_ranges"));
    ;
    for (i = 0; i < ack.num_ack_ranges; ++i) {
      {
        ossl_qlog_array_begin(qlog_instance, (((void *)0)));
        ossl_qlog_u64(qlog_instance, (((void *)0)), (ack.ack_ranges[i].start));
        if (ack.ack_ranges[i].end != ack.ack_ranges[i].start)
          ossl_qlog_u64(qlog_instance, (((void *)0)), (ack.ack_ranges[i].end));
        ossl_qlog_array_end(qlog_instance);
      }
    }
    ossl_qlog_array_end(qlog_instance);
  }
  break;
  case 4:
    {
      OSSL_QUIC_FRAME_RESET_STREAM f;
      if (!ossl_quic_wire_decode_frame_reset_stream(pkt, &f))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("reset_stream"));
      ossl_qlog_u64(qlog_instance, ("stream_id"), (f.stream_id));
      ossl_qlog_u64(qlog_instance, ("error_code"), (f.app_error_code));
      ossl_qlog_u64(qlog_instance, ("final_size"), (f.final_size));
    }
  break;
  case 5:
    {
      OSSL_QUIC_FRAME_STOP_SENDING f;
      if (!ossl_quic_wire_decode_frame_stop_sending(pkt, &f))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("stop_sending"));
      ossl_qlog_u64(qlog_instance, ("stream_id"), (f.stream_id));
      ossl_qlog_u64(qlog_instance, ("error_code"), (f.app_error_code));
    }
  break;
  case 6:
    {
      OSSL_QUIC_FRAME_CRYPTO f;
      if (!ossl_quic_wire_decode_frame_crypto(pkt, 1, &f))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("crypto"));
      ossl_qlog_u64(qlog_instance, ("offset"), (f.offset));
      ossl_qlog_u64(qlog_instance, ("payload_length"), (f.len));
      *need_skip += (size_t)f.len;
    }
  break;
  case 8:
  case (8 | 1):
  case (8 | 2):
  case (8 | 2 | 1):
  case (8 | 4):
  case (8 | 4 | 1):
  case (8 | 4 | 2):
  case (8 | 4 | 2 | 1):
    {
      OSSL_QUIC_FRAME_STREAM f;
      if (!ossl_quic_wire_decode_frame_stream(pkt, 1, &f))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("stream"));
      ossl_qlog_u64(qlog_instance, ("stream_id"), (f.stream_id));
      ossl_qlog_u64(qlog_instance, ("offset"), (f.offset));
      ossl_qlog_u64(qlog_instance, ("payload_length"), (f.len));
      ossl_qlog_bool(qlog_instance, ("explicit_length"), (f.has_explicit_len));
      if (f.is_fin)
        ossl_qlog_bool(qlog_instance, ("fin"), (1));
      *need_skip = f.has_explicit_len ? *need_skip + (size_t)f.len : (18446744073709551615UL);
    }
  break;
  case 16:
    {
      uint64_t x;
      if (!ossl_quic_wire_decode_frame_max_data(pkt, &x))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("max_data"));
      ossl_qlog_u64(qlog_instance, ("maximum"), (x));
    }
  break;
  case 18:
  case 19:
    {
      uint64_t x;
      if (!ossl_quic_wire_decode_frame_max_streams(pkt, &x))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("max_streams"));
      ossl_qlog_str(qlog_instance, ("stream_type"), (frame_type == 18 ? "bidirectional" : "unidirectional"));
      ossl_qlog_u64(qlog_instance, ("maximum"), (x));
    }
  break;
  case 17:
    {
      uint64_t stream_id;
      uint64_t max_data;
      if (!ossl_quic_wire_decode_frame_max_stream_data(pkt, &stream_id, &max_data))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("max_stream_data"));
      ossl_qlog_u64(qlog_instance, ("stream_id"), (stream_id));
      ossl_qlog_u64(qlog_instance, ("maximum"), (max_data));
    }
  break;
  case 26:
    {
      uint64_t challenge;
      if (!ossl_quic_wire_decode_frame_path_challenge(pkt, &challenge))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("path_challenge"));
    }
  break;
  case 27:
    {
      uint64_t challenge;
      if (!ossl_quic_wire_decode_frame_path_response(pkt, &challenge))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("path_response"));
    }
  break;
  case 29:
  case 28:
    {
      OSSL_QUIC_FRAME_CONN_CLOSE f;
      if (!ossl_quic_wire_decode_frame_conn_close(pkt, &f))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("connection_close"));
      ossl_qlog_str(qlog_instance, ("error_space"), (f.is_app ? "application" : "transport"));
      ossl_qlog_u64(qlog_instance, ("error_code_value"), (f.error_code));
      if (f.is_app)
        ossl_qlog_u64(qlog_instance, ("error_code"), (f.error_code));
      if (!f.is_app && f.frame_type != 0)
        ossl_qlog_u64(qlog_instance, ("trigger_frame_type"), (f.frame_type));
      ossl_qlog_str_len(qlog_instance, ("reason"), (f.reason), (f.reason_len));
    }
  break;
  case 30:
    {
      if (!ossl_quic_wire_decode_frame_handshake_done(pkt))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("handshake_done"));
    }
  break;
  case 24:
    {
      OSSL_QUIC_FRAME_NEW_CONN_ID f;
      if (!ossl_quic_wire_decode_frame_new_conn_id(pkt, &f))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("new_connection_id"));
      ossl_qlog_u64(qlog_instance, ("sequence_number"), (f.seq_num));
      ossl_qlog_u64(qlog_instance, ("retire_prior_to"), (f.retire_prior_to));
      ossl_qlog_bin(qlog_instance, (("connection_id")), ((&f.conn_id)->id), ((&f.conn_id)->id_len));
      ossl_qlog_bin(qlog_instance, ("stateless_reset_token"), (f.stateless_reset.token), ((sizeof((f.stateless_reset.token)))));
    }
  break;
  case 25:
    {
      uint64_t seq_num;
      if (!ossl_quic_wire_decode_frame_retire_conn_id(pkt, &seq_num))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("retire_connection_id"));
      ossl_qlog_u64(qlog_instance, ("sequence_number"), (seq_num));
    }
  break;
  case 20:
    {
      uint64_t x;
      if (!ossl_quic_wire_decode_frame_data_blocked(pkt, &x))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("data_blocked"));
      ossl_qlog_u64(qlog_instance, ("limit"), (x));
    }
  break;
  case 21:
    {
      uint64_t stream_id;
      uint64_t x;
      if (!ossl_quic_wire_decode_frame_stream_data_blocked(pkt, &stream_id, &x))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("stream_data_blocked"));
      ossl_qlog_u64(qlog_instance, ("stream_id"), (stream_id));
      ossl_qlog_u64(qlog_instance, ("limit"), (x));
    }
  break;
  case 22:
  case 23:
    {
      uint64_t x;
      if (!ossl_quic_wire_decode_frame_streams_blocked(pkt, &x))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("streams_blocked"));
      ossl_qlog_str(qlog_instance, ("stream_type"), (frame_type == 22 ? "bidirectional" : "unidirectional"));
      ossl_qlog_u64(qlog_instance, ("limit"), (x));
    }
  break;
  case 7:
    {
      const unsigned char * token;
      size_t token_len;
      if (!ossl_quic_wire_decode_frame_new_token(pkt, &token, &token_len))
        goto unknown;
      ossl_qlog_str(qlog_instance, ("frame_type"), ("new_token"));
      {
        ossl_qlog_group_begin(qlog_instance, ("token"));
        ;
        {
          ossl_qlog_group_begin(qlog_instance, ("raw"));
          ;
          ossl_qlog_bin(qlog_instance, ("data"), (token), (token_len));
          ossl_qlog_group_end(qlog_instance);
        }
        ;
        ossl_qlog_group_end(qlog_instance);
      }
      ;
    }
  break;
  default:
    unknown:
    ossl_qlog_str(qlog_instance, ("frame_type"), ("unknown"));
  ossl_qlog_u64(qlog_instance, ("frame_type_value"), (frame_type));
  {
    ossl_qlog_group_begin(qlog_instance, ("raw"));
    ;
    ossl_qlog_bin(qlog_instance, ("data"), (PACKET_data(&orig_pkt)), (PACKET_remaining(&orig_pkt)));
    ossl_qlog_group_end(qlog_instance);
  }
  ;
  ignore_res(PACKET_forward(pkt, PACKET_remaining(pkt)));
  break;
  }
  return 1;
}

c_fn static void log_frame(QLOG * qlog_instance, PACKET * pkt, size_t * need_skip) {
  size_t rem_before;
  size_t rem_after;
  rem_before = PACKET_remaining(pkt);
  if (!log_frame_actual(qlog_instance, pkt, need_skip))
    return;
  rem_after = PACKET_remaining(pkt);
  ossl_qlog_u64(qlog_instance, ("length"), (rem_before - rem_after));
}

c_fn static int log_frames(QLOG * qlog_instance, const OSSL_QTX_IOVEC * iovec, size_t num_iovec) {
  size_t i;
  PACKET pkt;
  size_t need_skip = 0;
  for (i = 0; i < num_iovec; ++i) {
    if (!PACKET_buf_init(&pkt, iovec[i].buf, iovec[i].buf_len))
      return 0;
    while (PACKET_remaining(&pkt) > 0) {
      if (need_skip > 0) {
        size_t adv = need_skip;
        if (adv > PACKET_remaining(&pkt))
          adv = PACKET_remaining(&pkt);
        if (!PACKET_forward(&pkt, adv))
          return 0;
        need_skip -= adv;
        continue;
      }
      {
        ossl_qlog_group_begin(qlog_instance, (((void *)0)));
        {
          log_frame(qlog_instance, &pkt, &need_skip);
        }
        ossl_qlog_group_end(qlog_instance);
      }
    }
  }
  return 1;
}

c_fn static void log_packet(QLOG * qlog_instance, const QUIC_PKT_HDR * hdr, QUIC_PN pn, const OSSL_QTX_IOVEC * iovec, size_t num_iovec, uint64_t datagram_id) {
  const char * type_s;
  {
    ossl_qlog_group_begin(qlog_instance, ("header"));
    type_s = quic_pkt_type_to_qlog(hdr->type);
    if (type_s == ((void *)0))
      type_s = "unknown";
    ossl_qlog_str(qlog_instance, ("packet_type"), (type_s));
    if (ossl_quic_pkt_type_has_pn(hdr->type))
      ossl_qlog_u64(qlog_instance, ("packet_number"), (pn));
    ossl_qlog_bin(qlog_instance, (("dcid")), ((&hdr->dst_conn_id)->id), ((&hdr->dst_conn_id)->id_len));
    if (ossl_quic_pkt_type_has_scid(hdr->type))
      ossl_qlog_bin(qlog_instance, (("scid")), ((&hdr->src_conn_id)->id), ((&hdr->src_conn_id)->id_len));
    if (hdr->token_len > 0) {
      {
        ossl_qlog_group_begin(qlog_instance, ("token"));
        {
          ossl_qlog_group_begin(qlog_instance, ("raw"));
          ossl_qlog_bin(qlog_instance, ("data"), (hdr->token), (hdr->token_len));
          ossl_qlog_group_end(qlog_instance);
        }
        ossl_qlog_group_end(qlog_instance);
      }
    }
    ossl_qlog_group_end(qlog_instance);
  }
  ossl_qlog_u64(qlog_instance, ("datagram_id"), (datagram_id));
  if (ossl_quic_pkt_type_is_encrypted(hdr->type)) {
    {
      ossl_qlog_array_begin(qlog_instance, ("frames"));
      log_frames(qlog_instance, iovec, num_iovec);
      ossl_qlog_array_end(qlog_instance);
    }
  }
}

c_fn void ossl_qlog_event_transport_packet_sent(QLOG * qlog, const QUIC_PKT_HDR * hdr, QUIC_PN pn, const OSSL_QTX_IOVEC * iovec, size_t num_iovec, uint64_t datagram_id) {
  {
    QLOG * qlog_instance = (qlog);
    uint32_t qlog_event_type = QLOG_EVENT_TYPE_transport_packet_sent;
    if (ossl_qlog_event_try_begin(qlog_instance, qlog_event_type, "transport", "packet_sent", "transport:packet_sent")) {
      log_packet(qlog, hdr, pn, iovec, num_iovec, datagram_id);
      ossl_qlog_event_end(qlog_instance);
    }
  }
}

c_fn void ossl_qlog_event_transport_packet_received(QLOG * qlog, const QUIC_PKT_HDR * hdr, QUIC_PN pn, const OSSL_QTX_IOVEC * iovec, size_t num_iovec, uint64_t datagram_id) {
  {
    QLOG * qlog_instance = (qlog);
    uint32_t qlog_event_type = QLOG_EVENT_TYPE_transport_packet_received;
    if (ossl_qlog_event_try_begin(qlog_instance, qlog_event_type, "transport", "packet_received", "transport:packet_received")) {
      log_packet(qlog, hdr, pn, iovec, num_iovec, datagram_id);
      ossl_qlog_event_end(qlog_instance);
    }
  }
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QlogEventHelpers
