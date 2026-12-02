import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicWire

open C99

c_tu_begin sourceTU "ssl/quic/quic_wire.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_quic_vlint_encode_len(uint64_t v) {
  if (v < 64)
    return 1;
  if (v < 16384)
    return 2;
  if (v < 1073741824)
    return 4;
  if (v <= (((uint64_t)1 << 62) - 1))
    return 8;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_quic_vlint_decode_len(uint8_t first_byte) {
  return (size_t)(1U << ((first_byte & 192) >> 6));
}

c_proto uint64_t ossl_quic_vlint_decode_unchecked(const unsigned char * buf);

c_fwd struct wpacket_sub;

c_typedef struct wpacket_sub WPACKET_SUB;

c_struct wpacket_sub {
  WPACKET_SUB * parent;
  size_t packet_len;
  size_t lenbytes;
  size_t pwritten;
  unsigned int flags;
};

c_fwd struct wpacket_st;

c_typedef struct wpacket_st WPACKET;

c_struct wpacket_st {
  BUF_MEM * buf;
  unsigned char * staticbuf;
  size_t curr;
  size_t written;
  size_t maxsize;
  WPACKET_SUB * subs;
  WPACKET_SUB inline_subs[6];
  unsigned int nsubs;
  unsigned int endfirst : 1;
};

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * WPACKET_get_curr_int(WPACKET * pkt) {
  unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
  if (buf == ((void *)0))
    return ((void *)0);
  if (pkt->endfirst)
    return buf + pkt->maxsize - pkt->curr;
  return buf + pkt->curr;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_reserve_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != 0) != 0), 1))
    return 0;
  if (pkt->maxsize - pkt->written < len)
    return 0;
  if (pkt->buf != ((void *)0) && (pkt->buf->length - pkt->written < len)) {
    size_t newlen;
    size_t reflen;
    reflen = (len > pkt->buf->length) ? len : pkt->buf->length;
    if (reflen > (18446744073709551615UL) / 2) {
      newlen = (18446744073709551615UL);
    } else {
      newlen = reflen * 2;
      if (newlen < 256)
        newlen = 256;
    }
    if (BUF_MEM_grow(pkt->buf, newlen) == 0)
      return 0;
  }
  if (allocbytes != ((void *)0)) {
    *allocbytes = WPACKET_get_curr_int(pkt);
    if (pkt->endfirst && *allocbytes != ((void *)0))
      *allocbytes -= len;
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_allocate_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!WPACKET_reserve_bytes_int(pkt, len, allocbytes))
    return 0;
  pkt->written += len;
  pkt->curr += len;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_memset_int(WPACKET * pkt, int ch, size_t len) {
  unsigned char * dest;
  if (len == 0)
    return 1;
  if (!WPACKET_allocate_bytes_int(pkt, len, &dest))
    return 0;
  if (dest != ((void *)0))
    memset(dest, ch, len);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int put_value(unsigned char * data, uint64_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  for (data += len - 1; len > 0; len.-) {
    *data = (unsigned char)(value & 255);
    data.-;
    value >>= 8;
  }
  if (value > 0)
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_put_bytes___int(WPACKET * pkt, uint64_t val, size_t size) {
  unsigned char * data;
  if (!__builtin_expect(!!((size <= (sizeof(uint64_t))) != 0), 1) || !WPACKET_allocate_bytes_int(pkt, size, &data) || !put_value(data, val, size))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_memcpy_int(WPACKET * pkt, const void * src, size_t len) {
  unsigned char * dest;
  if (len == 0)
    return 1;
  if (!WPACKET_allocate_bytes_int(pkt, len, &dest))
    return 0;
  if (dest != ((void *)0))
    memcpy(dest, src, len);
  return 1;
}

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

c_fn static inline const unsigned char * PACKET_end(const PACKET * pkt) {
  return pkt->curr + pkt->remaining;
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

c_fn static inline int PACKET_peek_net_2(const PACKET * pkt, unsigned int * data) {
  if (PACKET_remaining(pkt) < 2)
    return 0;
  *data = ((unsigned int)(*pkt->curr)) << 8;
  *data |= *(pkt->curr + 1);
  return 1;
}

c_fn static inline int PACKET_get_net_2(PACKET * pkt, unsigned int * data) {
  if (!PACKET_peek_net_2(pkt, data))
    return 0;
  packet_forward(pkt, 2);
  return 1;
}

c_fn static inline int PACKET_peek_net_8(const PACKET * pkt, uint64_t * data) {
  if (PACKET_remaining(pkt) < 8)
    return 0;
  *data = ((uint64_t)(*pkt->curr)) << 56;
  *data |= ((uint64_t)(*(pkt->curr + 1))) << 48;
  *data |= ((uint64_t)(*(pkt->curr + 2))) << 40;
  *data |= ((uint64_t)(*(pkt->curr + 3))) << 32;
  *data |= ((uint64_t)(*(pkt->curr + 4))) << 24;
  *data |= ((uint64_t)(*(pkt->curr + 5))) << 16;
  *data |= ((uint64_t)(*(pkt->curr + 6))) << 8;
  *data |= *(pkt->curr + 7);
  return 1;
}

c_fn static inline int PACKET_get_net_8(PACKET * pkt, uint64_t * data) {
  if (!PACKET_peek_net_8(pkt, data))
    return 0;
  packet_forward(pkt, 8);
  return 1;
}

c_fn static inline int PACKET_peek_1(const PACKET * pkt, unsigned int * data) {
  if (!PACKET_remaining(pkt))
    return 0;
  *data = *pkt->curr;
  return 1;
}

c_fn static inline int PACKET_get_1(PACKET * pkt, unsigned int * data) {
  if (!PACKET_peek_1(pkt, data))
    return 0;
  packet_forward(pkt, 1);
  return 1;
}

c_fn static inline int PACKET_peek_bytes(const PACKET * pkt, const unsigned char * * data, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  *data = pkt->curr;
  return 1;
}

c_fn static inline int PACKET_get_bytes(PACKET * pkt, const unsigned char * * data, size_t len) {
  if (!PACKET_peek_bytes(pkt, data, len))
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int PACKET_peek_copy_bytes(const PACKET * pkt, unsigned char * data, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  memcpy(data, pkt->curr, len);
  return 1;
}

c_fn static inline int PACKET_copy_bytes(PACKET * pkt, unsigned char * data, size_t len) {
  if (!PACKET_peek_copy_bytes(pkt, data, len))
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int PACKET_forward(PACKET * pkt, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int WPACKET_allocate_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_allocate_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_memset(WPACKET * pkt, int ch, size_t len) {
  return WPACKET_memset_int(pkt, ch, len);
}

c_fn static inline unsigned char * WPACKET_get_curr(WPACKET * pkt) {
  return WPACKET_get_curr_int(pkt);
}

c_fn static inline int PACKET_get_quic_vlint(PACKET * pkt, uint64_t * data) {
  size_t enclen;
  if (PACKET_remaining(pkt) < 1)
    return 0;
  enclen = ossl_quic_vlint_decode_len(*pkt->curr);
  if (PACKET_remaining(pkt) < enclen)
    return 0;
  *data = ossl_quic_vlint_decode_unchecked(pkt->curr);
  packet_forward(pkt, enclen);
  return 1;
}

c_fn static inline int PACKET_peek_quic_vlint_ex(PACKET * pkt, uint64_t * data, int * was_minimal) {
  size_t enclen;
  if (PACKET_remaining(pkt) < 1)
    return 0;
  enclen = ossl_quic_vlint_decode_len(*pkt->curr);
  if (PACKET_remaining(pkt) < enclen)
    return 0;
  *data = ossl_quic_vlint_decode_unchecked(pkt->curr);
  if (was_minimal != ((void *)0))
    *was_minimal = (enclen == ossl_quic_vlint_encode_len(*data));
  return 1;
}

c_fn static inline int PACKET_peek_quic_vlint(PACKET * pkt, uint64_t * data) {
  return PACKET_peek_quic_vlint_ex(pkt, data, ((void *)0));
}

c_fn static inline int PACKET_skip_quic_vlint(PACKET * pkt) {
  size_t enclen;
  if (PACKET_remaining(pkt) < 1)
    return 0;
  enclen = ossl_quic_vlint_decode_len(*pkt->curr);
  if (PACKET_remaining(pkt) < enclen)
    return 0;
  packet_forward(pkt, enclen);
  return 1;
}

c_proto int WPACKET_quic_write_vlint(WPACKET * pkt, uint64_t v);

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
c_fn static inline uint64_t safe_mul_time(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_time(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_time2ticks(OSSL_TIME t) {
  return t.t;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_zero(void) {
  return ossl_ticks2time(0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_infinite(void) {
  return ossl_ticks2time(~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_multiply(OSSL_TIME a, uint64_t b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_mul_time(a.t, b, &err);
  return err ? ossl_time_infinite() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_divide(OSSL_TIME a, uint64_t b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_div_time(a.t, b, &err);
  return err ? ossl_time_zero() : r;
}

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

c_proto int ossl_quic_wire_encode_frame_crypto_hdr(WPACKET * hdr, const OSSL_QUIC_FRAME_CRYPTO * f);

c_proto int ossl_quic_wire_encode_frame_stream_hdr(WPACKET * pkt, const OSSL_QUIC_FRAME_STREAM * f);

c_proto unsigned char * ossl_quic_wire_encode_transport_param_bytes(WPACKET * pkt, uint64_t id, const unsigned char * value, size_t value_len);

c_proto int ossl_quic_wire_skip_frame_header(PACKET * pkt, uint64_t * type);

c_proto const unsigned char * ossl_quic_wire_decode_transport_param_bytes(PACKET * pkt, uint64_t * id, size_t * len);

c_struct quic_preferred_addr_st {
  uint16_t ipv4_port;
  uint16_t ipv6_port;
  unsigned char ipv4[4];
  unsigned char ipv6[16];
  QUIC_STATELESS_RESET_TOKEN stateless_reset;
  QUIC_CONN_ID cid;
};

c_typedef struct quic_preferred_addr_st QUIC_PREFERRED_ADDR;

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_uint64_t(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_sub_uint64_t(uint64_t a, uint64_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_mul_uint64_t(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_uint64_t(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_mod_uint64_t(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a % b;
  *err |= 1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_round_up_uint64_t(uint64_t a, uint64_t b, int * errp) {
  uint64_t x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((uint64_t)~(uint64_t)0) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((uint64_t)~(uint64_t)0);
  }
  if (a == 0)
    return 0;
  x = safe_mod_uint64_t(a, b, err);
  return safe_add_uint64_t(safe_div_uint64_t(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_muldiv_uint64_t(uint64_t a, uint64_t b, uint64_t c, int * err) {
  int e2 = 0;
  uint64_t q;
  uint64_t r;
  uint64_t x;
  uint64_t y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((uint64_t)~(uint64_t)0);
  }
  x = safe_mul_uint64_t(a, b, &e2);
  if (!e2)
    return x / c;
  x = a / c;
  y = a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_uint64_t(q, x, &e2);
      if (r >= c - y) {
        r -= c - y;
        q = safe_add_uint64_t(q, 1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_uint64_t(x, x, &e2);
    if (y >= c - y) {
      y -= c - y;
      x = safe_add_uint64_t(x, 1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return q;
  overflow:
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_neg_uint64_t(uint64_t a, int * err) {
  if (a == 0)
    return a;
  *err |= 1;
  return 1 + ~a;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_abs_uint64_t(uint64_t a, int * err) {
  return a;
}

c_fn int ossl_quic_frame_ack_contains_pn(const OSSL_QUIC_FRAME_ACK * ack, QUIC_PN pn) {
  size_t i;
  for (i = 0; i < ack->num_ack_ranges; ++i)
    if (pn >= ack->ack_ranges[i].start && pn <= ack->ack_ranges[i].end)
      return 1;
  return 0;
}

c_fn int ossl_quic_wire_encode_padding(WPACKET * pkt, size_t num_bytes) {
  return WPACKET_memset(pkt, 0, num_bytes);
}

c_fn static int encode_frame_hdr(WPACKET * pkt, uint64_t frame_type) {
  return WPACKET_quic_write_vlint(pkt, frame_type);
}

c_fn int ossl_quic_wire_encode_frame_ping(WPACKET * pkt) {
  return encode_frame_hdr(pkt, 1);
}

c_fn int ossl_quic_wire_encode_frame_ack(WPACKET * pkt, uint32_t ack_delay_exponent, const OSSL_QUIC_FRAME_ACK * ack) {
  uint64_t frame_type = ack->ecn_present ? 3 : 2;
  uint64_t largest_ackd;
  uint64_t first_ack_range;
  uint64_t ack_delay_enc;
  uint64_t i;
  uint64_t num_ack_ranges = ack->num_ack_ranges;
  OSSL_TIME delay;
  if (num_ack_ranges == 0)
    return 0;
  delay = ossl_time_divide(ossl_time_divide(ack->delay_time, ((((uint64_t)1000000000) / 1000) / 1000)), (uint64_t)1 << ack_delay_exponent);
  ack_delay_enc = ossl_time2ticks(delay);
  largest_ackd = ack->ack_ranges[0].end;
  first_ack_range = ack->ack_ranges[0].end - ack->ack_ranges[0].start;
  if (!encode_frame_hdr(pkt, frame_type) || !WPACKET_quic_write_vlint(pkt, largest_ackd) || !WPACKET_quic_write_vlint(pkt, ack_delay_enc) || !WPACKET_quic_write_vlint(pkt, num_ack_ranges - 1) || !WPACKET_quic_write_vlint(pkt, first_ack_range))
    return 0;
  for (i = 1; i < num_ack_ranges; ++i) {
    uint64_t gap;
    uint64_t range_len;
    gap = ack->ack_ranges[i - 1].start - ack->ack_ranges[i].end - 2;
    range_len = ack->ack_ranges[i].end - ack->ack_ranges[i].start;
    if (!WPACKET_quic_write_vlint(pkt, gap) || !WPACKET_quic_write_vlint(pkt, range_len))
      return 0;
  }
  if (ack->ecn_present)
    if (!WPACKET_quic_write_vlint(pkt, ack->ect0) || !WPACKET_quic_write_vlint(pkt, ack->ect1) || !WPACKET_quic_write_vlint(pkt, ack->ecnce))
      return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_reset_stream(WPACKET * pkt, const OSSL_QUIC_FRAME_RESET_STREAM * f) {
  if (!encode_frame_hdr(pkt, 4) || !WPACKET_quic_write_vlint(pkt, f->stream_id) || !WPACKET_quic_write_vlint(pkt, f->app_error_code) || !WPACKET_quic_write_vlint(pkt, f->final_size))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_stop_sending(WPACKET * pkt, const OSSL_QUIC_FRAME_STOP_SENDING * f) {
  if (!encode_frame_hdr(pkt, 5) || !WPACKET_quic_write_vlint(pkt, f->stream_id) || !WPACKET_quic_write_vlint(pkt, f->app_error_code))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_crypto_hdr(WPACKET * pkt, const OSSL_QUIC_FRAME_CRYPTO * f) {
  if (!encode_frame_hdr(pkt, 6) || !WPACKET_quic_write_vlint(pkt, f->offset) || !WPACKET_quic_write_vlint(pkt, f->len))
    return 0;
  return 1;
}

c_fn size_t ossl_quic_wire_get_encoded_frame_len_crypto_hdr(const OSSL_QUIC_FRAME_CRYPTO * f) {
  size_t a;
  size_t b;
  size_t c;
  a = ossl_quic_vlint_encode_len(6);
  b = ossl_quic_vlint_encode_len(f->offset);
  c = ossl_quic_vlint_encode_len(f->len);
  if (a == 0 || b == 0 || c == 0)
    return 0;
  return a + b + c;
}

c_fn void * ossl_quic_wire_encode_frame_crypto(WPACKET * pkt, const OSSL_QUIC_FRAME_CRYPTO * f) {
  unsigned char * p = ((void *)0);
  if (!ossl_quic_wire_encode_frame_crypto_hdr(pkt, f) || f->len > (18446744073709551615UL) || !WPACKET_allocate_bytes(pkt, (size_t)f->len, &p))
    return ((void *)0);
  if (f->data != ((void *)0))
    memcpy(p, f->data, (size_t)f->len);
  return p;
}

c_fn int ossl_quic_wire_encode_frame_new_token(WPACKET * pkt, const unsigned char * token, size_t token_len) {
  if (!encode_frame_hdr(pkt, 7) || !WPACKET_quic_write_vlint(pkt, token_len) || !WPACKET_memcpy(pkt, token, token_len))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_stream_hdr(WPACKET * pkt, const OSSL_QUIC_FRAME_STREAM * f) {
  uint64_t frame_type = 8;
  if (f->offset != 0)
    frame_type |= 4;
  if (f->has_explicit_len)
    frame_type |= 2;
  if (f->is_fin)
    frame_type |= 1;
  if (!encode_frame_hdr(pkt, frame_type) || !WPACKET_quic_write_vlint(pkt, f->stream_id))
    return 0;
  if (f->offset != 0 && !WPACKET_quic_write_vlint(pkt, f->offset))
    return 0;
  if (f->has_explicit_len && !WPACKET_quic_write_vlint(pkt, f->len))
    return 0;
  return 1;
}

c_fn size_t ossl_quic_wire_get_encoded_frame_len_stream_hdr(const OSSL_QUIC_FRAME_STREAM * f) {
  size_t a;
  size_t b;
  size_t c;
  size_t d;
  a = ossl_quic_vlint_encode_len(8);
  b = ossl_quic_vlint_encode_len(f->stream_id);
  if (a == 0 || b == 0)
    return 0;
  if (f->offset > 0) {
    c = ossl_quic_vlint_encode_len(f->offset);
    if (c == 0)
      return 0;
  } else {
    c = 0;
  }
  if (f->has_explicit_len) {
    d = ossl_quic_vlint_encode_len(f->len);
    if (d == 0)
      return 0;
  } else {
    d = 0;
  }
  return a + b + c + d;
}

c_fn void * ossl_quic_wire_encode_frame_stream(WPACKET * pkt, const OSSL_QUIC_FRAME_STREAM * f) {
  unsigned char * p = ((void *)0);
  if (!ossl_quic_wire_encode_frame_stream_hdr(pkt, f) || f->len > (18446744073709551615UL))
    return ((void *)0);
  if (!WPACKET_allocate_bytes(pkt, (size_t)f->len, &p))
    return ((void *)0);
  if (f->data != ((void *)0))
    memcpy(p, f->data, (size_t)f->len);
  return p;
}

c_fn int ossl_quic_wire_encode_frame_max_data(WPACKET * pkt, uint64_t max_data) {
  if (!encode_frame_hdr(pkt, 16) || !WPACKET_quic_write_vlint(pkt, max_data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_max_stream_data(WPACKET * pkt, uint64_t stream_id, uint64_t max_data) {
  if (!encode_frame_hdr(pkt, 17) || !WPACKET_quic_write_vlint(pkt, stream_id) || !WPACKET_quic_write_vlint(pkt, max_data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_max_streams(WPACKET * pkt, char is_uni, uint64_t max_streams) {
  if (!encode_frame_hdr(pkt, is_uni ? 19 : 18) || !WPACKET_quic_write_vlint(pkt, max_streams))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_data_blocked(WPACKET * pkt, uint64_t max_data) {
  if (!encode_frame_hdr(pkt, 20) || !WPACKET_quic_write_vlint(pkt, max_data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_stream_data_blocked(WPACKET * pkt, uint64_t stream_id, uint64_t max_stream_data) {
  if (!encode_frame_hdr(pkt, 21) || !WPACKET_quic_write_vlint(pkt, stream_id) || !WPACKET_quic_write_vlint(pkt, max_stream_data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_streams_blocked(WPACKET * pkt, char is_uni, uint64_t max_streams) {
  if (!encode_frame_hdr(pkt, is_uni ? 23 : 22) || !WPACKET_quic_write_vlint(pkt, max_streams))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_new_conn_id(WPACKET * pkt, const OSSL_QUIC_FRAME_NEW_CONN_ID * f) {
  if (f->conn_id.id_len < 1 || f->conn_id.id_len > 20)
    return 0;
  if (!encode_frame_hdr(pkt, 24) || !WPACKET_quic_write_vlint(pkt, f->seq_num) || !WPACKET_quic_write_vlint(pkt, f->retire_prior_to) || !WPACKET_put_bytes__((pkt), (f->conn_id.id_len), 1) || !WPACKET_memcpy(pkt, f->conn_id.id, f->conn_id.id_len) || !WPACKET_memcpy(pkt, f->stateless_reset.token, (sizeof((f->stateless_reset.token)))))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_retire_conn_id(WPACKET * pkt, uint64_t seq_num) {
  if (!encode_frame_hdr(pkt, 25) || !WPACKET_quic_write_vlint(pkt, seq_num))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_path_challenge(WPACKET * pkt, uint64_t data) {
  if (!encode_frame_hdr(pkt, 26) || !WPACKET_put_bytes__((pkt), (data), 8))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_path_response(WPACKET * pkt, uint64_t data) {
  if (!encode_frame_hdr(pkt, 27) || !WPACKET_put_bytes__((pkt), (data), 8))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_conn_close(WPACKET * pkt, const OSSL_QUIC_FRAME_CONN_CLOSE * f) {
  if (!encode_frame_hdr(pkt, f->is_app ? 29 : 28) || !WPACKET_quic_write_vlint(pkt, f->error_code))
    return 0;
  if (!f->is_app && !WPACKET_quic_write_vlint(pkt, f->frame_type))
    return 0;
  if (!WPACKET_quic_write_vlint(pkt, f->reason_len) || !WPACKET_memcpy(pkt, f->reason, f->reason_len))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_frame_handshake_done(WPACKET * pkt) {
  return encode_frame_hdr(pkt, 30);
}

c_fn unsigned char * ossl_quic_wire_encode_transport_param_bytes(WPACKET * pkt, uint64_t id, const unsigned char * value, size_t value_len) {
  unsigned char * b = ((void *)0);
  if (!WPACKET_quic_write_vlint(pkt, id) || !WPACKET_quic_write_vlint(pkt, value_len))
    return ((void *)0);
  if (value_len == 0)
    b = WPACKET_get_curr(pkt);
  else
    if (!WPACKET_allocate_bytes(pkt, value_len, (unsigned char * *)&b))
      return ((void *)0);
  if (value != ((void *)0))
    memcpy(b, value, value_len);
  return b;
}

c_fn int ossl_quic_wire_encode_transport_param_int(WPACKET * pkt, uint64_t id, uint64_t value) {
  if (!WPACKET_quic_write_vlint(pkt, id) || !WPACKET_quic_write_vlint(pkt, ossl_quic_vlint_encode_len(value)) || !WPACKET_quic_write_vlint(pkt, value))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_encode_transport_param_cid(WPACKET * wpkt, uint64_t id, const QUIC_CONN_ID * cid) {
  if (cid->id_len > 20)
    return 0;
  if (ossl_quic_wire_encode_transport_param_bytes(wpkt, id, cid->id, cid->id_len) == ((void *)0))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_peek_frame_header(PACKET * pkt, uint64_t * type, int * was_minimal) {
  return PACKET_peek_quic_vlint_ex(pkt, type, was_minimal);
}

c_fn int ossl_quic_wire_skip_frame_header(PACKET * pkt, uint64_t * type) {
  return PACKET_get_quic_vlint(pkt, type);
}

c_fn static int expect_frame_header_mask(PACKET * pkt, uint64_t expected_frame_type, uint64_t mask_bits, uint64_t * actual_frame_type) {
  uint64_t actual_frame_type_;
  if (!ossl_quic_wire_skip_frame_header(pkt, &actual_frame_type_) || (actual_frame_type_ & ~mask_bits) != expected_frame_type)
    return 0;
  if (actual_frame_type != ((void *)0))
    *actual_frame_type = actual_frame_type_;
  return 1;
}

c_fn static int expect_frame_header(PACKET * pkt, uint64_t expected_frame_type) {
  uint64_t actual_frame_type;
  if (!ossl_quic_wire_skip_frame_header(pkt, &actual_frame_type) || actual_frame_type != expected_frame_type)
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_peek_frame_ack_num_ranges(const PACKET * orig_pkt, uint64_t * total_ranges) {
  PACKET pkt = *orig_pkt;
  uint64_t ack_range_count;
  uint64_t i;
  if (!expect_frame_header_mask(&pkt, 2, 1, ((void *)0)) || !PACKET_skip_quic_vlint(&pkt) || !PACKET_skip_quic_vlint(&pkt) || !PACKET_get_quic_vlint(&pkt, &ack_range_count))
    return 0;
  for (i = 0; i < ack_range_count; ++i)
    if (!PACKET_skip_quic_vlint(&pkt) || !PACKET_skip_quic_vlint(&pkt))
      return 0;
  *total_ranges = ack_range_count + 1;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_ack(PACKET * pkt, uint32_t ack_delay_exponent, OSSL_QUIC_FRAME_ACK * ack, uint64_t * total_ranges) {
  uint64_t frame_type;
  uint64_t largest_ackd;
  uint64_t ack_delay_raw;
  uint64_t ack_range_count;
  uint64_t first_ack_range;
  uint64_t start;
  uint64_t end;
  uint64_t i;
  if (!expect_frame_header_mask(pkt, 2, 1, &frame_type) || !PACKET_get_quic_vlint(pkt, &largest_ackd) || !PACKET_get_quic_vlint(pkt, &ack_delay_raw) || !PACKET_get_quic_vlint(pkt, &ack_range_count) || !PACKET_get_quic_vlint(pkt, &first_ack_range))
    return 0;
  if (first_ack_range > largest_ackd)
    return 0;
  if (ack_range_count > (18446744073709551615UL))
    return 0;
  start = largest_ackd - first_ack_range;
  if (ack != ((void *)0)) {
    int err = 0;
    ack->delay_time = ossl_time_multiply(ossl_ticks2time(((((uint64_t)1000000000) / 1000) / 1000)), safe_mul_uint64_t(ack_delay_raw, (uint64_t)1 << ack_delay_exponent, &err));
    if (err)
      ack->delay_time = ossl_time_infinite();
    if (ack->num_ack_ranges > 0) {
      ack->ack_ranges[0].end = largest_ackd;
      ack->ack_ranges[0].start = start;
    }
  }
  for (i = 0; i < ack_range_count; ++i) {
    uint64_t gap;
    uint64_t len;
    if (!PACKET_get_quic_vlint(pkt, &gap) || !PACKET_get_quic_vlint(pkt, &len))
      return 0;
    end = start - gap - 2;
    if (start < gap + 2 || len > end)
      return 0;
    if (ack != ((void *)0) && i + 1 < ack->num_ack_ranges) {
      ack->ack_ranges[i + 1].start = start = end - len;
      ack->ack_ranges[i + 1].end = end;
    }
  }
  if (ack != ((void *)0) && ack_range_count + 1 < ack->num_ack_ranges)
    ack->num_ack_ranges = (size_t)ack_range_count + 1;
  if (total_ranges != ((void *)0))
    *total_ranges = ack_range_count + 1;
  if (frame_type == 3) {
    uint64_t ect0;
    uint64_t ect1;
    uint64_t ecnce;
    if (!PACKET_get_quic_vlint(pkt, &ect0) || !PACKET_get_quic_vlint(pkt, &ect1) || !PACKET_get_quic_vlint(pkt, &ecnce))
      return 0;
    if (ack != ((void *)0)) {
      ack->ect0 = ect0;
      ack->ect1 = ect1;
      ack->ecnce = ecnce;
      ack->ecn_present = 1;
    }
  } else
    if (ack != ((void *)0)) {
      ack->ecn_present = 0;
    }
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_reset_stream(PACKET * pkt, OSSL_QUIC_FRAME_RESET_STREAM * f) {
  if (!expect_frame_header(pkt, 4) || !PACKET_get_quic_vlint(pkt, &f->stream_id) || !PACKET_get_quic_vlint(pkt, &f->app_error_code) || !PACKET_get_quic_vlint(pkt, &f->final_size))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_stop_sending(PACKET * pkt, OSSL_QUIC_FRAME_STOP_SENDING * f) {
  if (!expect_frame_header(pkt, 5) || !PACKET_get_quic_vlint(pkt, &f->stream_id) || !PACKET_get_quic_vlint(pkt, &f->app_error_code))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_crypto(PACKET * pkt, int nodata, OSSL_QUIC_FRAME_CRYPTO * f) {
  if (!expect_frame_header(pkt, 6) || !PACKET_get_quic_vlint(pkt, &f->offset) || !PACKET_get_quic_vlint(pkt, &f->len) || f->len > (18446744073709551615UL))
    return 0;
  if (f->offset + f->len > (((uint64_t)1) << 62) - 1)
    return 0;
  if (nodata) {
    f->data = ((void *)0);
  } else {
    if (PACKET_remaining(pkt) < f->len)
      return 0;
    f->data = PACKET_data(pkt);
    if (!PACKET_forward(pkt, (size_t)f->len))
      return 0;
  }
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_new_token(PACKET * pkt, const unsigned char * * token, size_t * token_len) {
  uint64_t token_len_;
  if (!expect_frame_header(pkt, 7) || !PACKET_get_quic_vlint(pkt, &token_len_))
    return 0;
  if (token_len_ > (18446744073709551615UL))
    return 0;
  *token = PACKET_data(pkt);
  *token_len = (size_t)token_len_;
  if (!PACKET_forward(pkt, (size_t)token_len_))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_stream(PACKET * pkt, int nodata, OSSL_QUIC_FRAME_STREAM * f) {
  uint64_t frame_type;
  if (!expect_frame_header_mask(pkt, 8, ((uint64_t)7), &frame_type) || !PACKET_get_quic_vlint(pkt, &f->stream_id))
    return 0;
  if ((frame_type & 4) != 0) {
    if (!PACKET_get_quic_vlint(pkt, &f->offset))
      return 0;
  } else {
    f->offset = 0;
  }
  f->has_explicit_len = ((frame_type & 2) != 0);
  f->is_fin = ((frame_type & 1) != 0);
  if (f->has_explicit_len) {
    if (!PACKET_get_quic_vlint(pkt, &f->len))
      return 0;
  } else {
    if (nodata)
      f->len = 0;
    else
      f->len = PACKET_remaining(pkt);
  }
  if (f->offset + f->len > (((uint64_t)1) << 62) - 1)
    return 0;
  if (nodata) {
    f->data = ((void *)0);
  } else {
    f->data = PACKET_data(pkt);
    if (f->len > (18446744073709551615UL) || !PACKET_forward(pkt, (size_t)f->len))
      return 0;
  }
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_max_data(PACKET * pkt, uint64_t * max_data) {
  if (!expect_frame_header(pkt, 16) || !PACKET_get_quic_vlint(pkt, max_data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_max_stream_data(PACKET * pkt, uint64_t * stream_id, uint64_t * max_stream_data) {
  if (!expect_frame_header(pkt, 17) || !PACKET_get_quic_vlint(pkt, stream_id) || !PACKET_get_quic_vlint(pkt, max_stream_data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_max_streams(PACKET * pkt, uint64_t * max_streams) {
  if (!expect_frame_header_mask(pkt, 18, 1, ((void *)0)) || !PACKET_get_quic_vlint(pkt, max_streams))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_data_blocked(PACKET * pkt, uint64_t * max_data) {
  if (!expect_frame_header(pkt, 20) || !PACKET_get_quic_vlint(pkt, max_data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_stream_data_blocked(PACKET * pkt, uint64_t * stream_id, uint64_t * max_stream_data) {
  if (!expect_frame_header(pkt, 21) || !PACKET_get_quic_vlint(pkt, stream_id) || !PACKET_get_quic_vlint(pkt, max_stream_data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_streams_blocked(PACKET * pkt, uint64_t * max_streams) {
  if (!expect_frame_header_mask(pkt, 22, 1, ((void *)0)) || !PACKET_get_quic_vlint(pkt, max_streams))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_new_conn_id(PACKET * pkt, OSSL_QUIC_FRAME_NEW_CONN_ID * f) {
  unsigned int len;
  if (!expect_frame_header(pkt, 24) || !PACKET_get_quic_vlint(pkt, &f->seq_num) || !PACKET_get_quic_vlint(pkt, &f->retire_prior_to) || f->seq_num < f->retire_prior_to || !PACKET_get_1(pkt, &len) || len < 1 || len > 20)
    return 0;
  f->conn_id.id_len = (unsigned char)len;
  if (!PACKET_copy_bytes(pkt, f->conn_id.id, len))
    return 0;
  if (len < 20)
    memset(f->conn_id.id + len, 0, 20 - len);
  if (!PACKET_copy_bytes(pkt, f->stateless_reset.token, (sizeof((f->stateless_reset.token)))))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_retire_conn_id(PACKET * pkt, uint64_t * seq_num) {
  if (!expect_frame_header(pkt, 25) || !PACKET_get_quic_vlint(pkt, seq_num))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_path_challenge(PACKET * pkt, uint64_t * data) {
  if (!expect_frame_header(pkt, 26) || !PACKET_get_net_8(pkt, data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_path_response(PACKET * pkt, uint64_t * data) {
  if (!expect_frame_header(pkt, 27) || !PACKET_get_net_8(pkt, data))
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_frame_conn_close(PACKET * pkt, OSSL_QUIC_FRAME_CONN_CLOSE * f) {
  uint64_t frame_type;
  uint64_t reason_len;
  if (!expect_frame_header_mask(pkt, 28, 1, &frame_type) || !PACKET_get_quic_vlint(pkt, &f->error_code))
    return 0;
  f->is_app = ((frame_type & 1) != 0);
  if (!f->is_app) {
    if (!PACKET_get_quic_vlint(pkt, &f->frame_type))
      return 0;
  } else {
    f->frame_type = 0;
  }
  if (!PACKET_get_quic_vlint(pkt, &reason_len) || reason_len > (18446744073709551615UL))
    return 0;
  if (!PACKET_get_bytes(pkt, (const unsigned char * *)&f->reason, (size_t)reason_len))
    return 0;
  f->reason_len = (size_t)reason_len;
  return 1;
}

c_fn size_t ossl_quic_wire_decode_padding(PACKET * pkt) {
  const unsigned char * start = PACKET_data(pkt);
  const unsigned char * end = PACKET_end(pkt);
  const unsigned char * p = start;
  while (p < end && *p == 0)
    ++p;
  if (!PACKET_forward(pkt, p - start))
    return 0;
  return p - start;
}

c_fn int ossl_quic_wire_decode_frame_ping(PACKET * pkt) {
  return expect_frame_header(pkt, 1);
}

c_fn int ossl_quic_wire_decode_frame_handshake_done(PACKET * pkt) {
  return expect_frame_header(pkt, 30);
}

c_fn int ossl_quic_wire_peek_transport_param(PACKET * pkt, uint64_t * id) {
  return PACKET_peek_quic_vlint(pkt, id);
}

c_fn const unsigned char * ossl_quic_wire_decode_transport_param_bytes(PACKET * pkt, uint64_t * id, size_t * len) {
  uint64_t len_;
  const unsigned char * b = ((void *)0);
  uint64_t id_;
  if (!PACKET_get_quic_vlint(pkt, &id_) || !PACKET_get_quic_vlint(pkt, &len_))
    return ((void *)0);
  if (len_ > (18446744073709551615UL) || !PACKET_get_bytes(pkt, (const unsigned char * *)&b, (size_t)len_))
    return ((void *)0);
  *len = (size_t)len_;
  if (id != ((void *)0))
    *id = id_;
  return b;
}

c_fn int ossl_quic_wire_decode_transport_param_int(PACKET * pkt, uint64_t * id, uint64_t * value) {
  PACKET sub;
  const unsigned char * body;
  size_t len = 0;
  body = ossl_quic_wire_decode_transport_param_bytes(pkt, id, &len);
  if (body == ((void *)0))
    return 0;
  if (!PACKET_buf_init(&sub, body, len))
    return 0;
  if (!PACKET_get_quic_vlint(&sub, value))
    return 0;
  if (PACKET_remaining(&sub) > 0)
    return 0;
  return 1;
}

c_fn int ossl_quic_wire_decode_transport_param_cid(PACKET * pkt, uint64_t * id, QUIC_CONN_ID * cid) {
  const unsigned char * body;
  size_t len = 0;
  body = ossl_quic_wire_decode_transport_param_bytes(pkt, id, &len);
  if (body == ((void *)0) || len > 20)
    return 0;
  cid->id_len = (unsigned char)len;
  memcpy(cid->id, body, cid->id_len);
  return 1;
}

c_fn int ossl_quic_wire_decode_transport_param_preferred_addr(PACKET * pkt, QUIC_PREFERRED_ADDR * p) {
  const unsigned char * body;
  uint64_t id;
  size_t len = 0;
  PACKET pkt2;
  unsigned int ipv4_port;
  unsigned int ipv6_port;
  unsigned int cidl;
  body = ossl_quic_wire_decode_transport_param_bytes(pkt, &id, &len);
  if (body == ((void *)0) || len < 41 || len > 61 || id != 13)
    return 0;
  if (!PACKET_buf_init(&pkt2, body, len))
    return 0;
  if (!PACKET_copy_bytes(&pkt2, p->ipv4, (sizeof((p->ipv4)))) || !PACKET_get_net_2(&pkt2, &ipv4_port) || !PACKET_copy_bytes(&pkt2, p->ipv6, (sizeof((p->ipv6)))) || !PACKET_get_net_2(&pkt2, &ipv6_port) || !PACKET_get_1(&pkt2, &cidl) || cidl > 20 || !PACKET_copy_bytes(&pkt2, p->cid.id, cidl) || !PACKET_copy_bytes(&pkt2, p->stateless_reset.token, (sizeof((p->stateless_reset.token)))))
    return 0;
  p->ipv4_port = (uint16_t)ipv4_port;
  p->ipv6_port = (uint16_t)ipv6_port;
  p->cid.id_len = (unsigned char)cidl;
  return 1;
}

c_fn const char * ossl_quic_frame_type_to_string(uint64_t frame_type) {
  switch (frame_type) {
  case 0:
    return "PADDING";
  case 1:
    return "PING";
  case 2:
    return "ACK_WITHOUT_ECN";
  case 3:
    return "ACK_WITH_ECN";
  case 4:
    return "RESET_STREAM";
  case 5:
    return "STOP_SENDING";
  case 6:
    return "CRYPTO";
  case 7:
    return "NEW_TOKEN";
  case 16:
    return "MAX_DATA";
  case 17:
    return "MAX_STREAM_DATA";
  case 18:
    return "MAX_STREAMS_BIDI";
  case 19:
    return "MAX_STREAMS_UNI";
  case 20:
    return "DATA_BLOCKED";
  case 21:
    return "STREAM_DATA_BLOCKED";
  case 22:
    return "STREAMS_BLOCKED_BIDI";
  case 23:
    return "STREAMS_BLOCKED_UNI";
  case 24:
    return "NEW_CONN_ID";
  case 25:
    return "RETIRE_CONN_ID";
  case 26:
    return "PATH_CHALLENGE";
  case 27:
    return "PATH_RESPONSE";
  case 28:
    return "CONN_CLOSE_TRANSPORT";
  case 29:
    return "CONN_CLOSE_APP";
  case 30:
    return "HANDSHAKE_DONE";
  case 8:
    return "STREAM";
  case (8 | 1):
    return "STREAM_FIN";
  case (8 | 2):
    return "STREAM_LEN";
  case (8 | 2 | 1):
    return "STREAM_LEN_FIN";
  case (8 | 4):
    return "STREAM_OFF";
  case (8 | 4 | 1):
    return "STREAM_OFF_FIN";
  case (8 | 4 | 2):
    return "STREAM_OFF_LEN";
  case (8 | 4 | 2 | 1):
    return "STREAM_OFF_LEN_FIN";
  default:
    return ((void *)0);
  }
}

c_fn const char * ossl_quic_err_to_string(uint64_t error_code) {
  switch (error_code) {
  case 0:
    return "NO_ERROR";
  case 1:
    return "INTERNAL_ERROR";
  case 2:
    return "CONNECTION_REFUSED";
  case 3:
    return "FLOW_CONTROL_ERROR";
  case 4:
    return "STREAM_LIMIT_ERROR";
  case 5:
    return "STREAM_STATE_ERROR";
  case 6:
    return "FINAL_SIZE_ERROR";
  case 7:
    return "FRAME_ENCODING_ERROR";
  case 8:
    return "TRANSPORT_PARAMETER_ERROR";
  case 9:
    return "CONNECTION_ID_LIMIT_ERROR";
  case 10:
    return "PROTOCOL_VIOLATION";
  case 11:
    return "INVALID_TOKEN";
  case 12:
    return "APPLICATION_ERROR";
  case 13:
    return "CRYPTO_BUFFER_EXCEEDED";
  case 14:
    return "KEY_UPDATE_ERROR";
  case 15:
    return "AEAD_LIMIT_REACHED";
  case 16:
    return "NO_VIABLE_PATH";
  default:
    return ((void *)0);
  }
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicWire
