import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Ppe

open C99

c_tu_begin sourceTU "lib/ngtcp2_ppe.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef long ptrdiff_t;

c_typedef ptrdiff_t ngtcp2_ssize;

c_enum ngtcp2_pkt_type {
  NGTCP2_PKT_VERSION_NEGOTIATION = 128,
  NGTCP2_PKT_STATELESS_RESET = 129,
  NGTCP2_PKT_INITIAL = 16,
  NGTCP2_PKT_0RTT = 17,
  NGTCP2_PKT_HANDSHAKE = 18,
  NGTCP2_PKT_RETRY = 19,
  NGTCP2_PKT_1RTT = 64
};

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_struct ngtcp2_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct ngtcp2_vec ngtcp2_vec;

c_struct ngtcp2_pkt_hd {
  ngtcp2_cid dcid;
  ngtcp2_cid scid;
  int64_t pkt_num;
  const uint8_t * token;
  size_t tokenlen;
  size_t pkt_numlen;
  size_t len;
  uint32_t version;
  uint8_t type;
  uint8_t flags;
};

c_typedef struct ngtcp2_pkt_hd ngtcp2_pkt_hd;

c_struct ngtcp2_stateless_reset_token {
  uint8_t data[16];
};

c_typedef struct ngtcp2_stateless_reset_token ngtcp2_stateless_reset_token;

c_struct ngtcp2_crypto_aead {
  void * native_handle;
  size_t max_overhead;
};

c_typedef struct ngtcp2_crypto_aead ngtcp2_crypto_aead;

c_struct ngtcp2_crypto_cipher {
  void * native_handle;
};

c_typedef struct ngtcp2_crypto_cipher ngtcp2_crypto_cipher;

c_struct ngtcp2_crypto_aead_ctx {
  void * native_handle;
};

c_typedef struct ngtcp2_crypto_aead_ctx ngtcp2_crypto_aead_ctx;

c_struct ngtcp2_crypto_cipher_ctx {
  void * native_handle;
};

c_typedef struct ngtcp2_crypto_cipher_ctx ngtcp2_crypto_cipher_ctx;

c_typedef int (*ngtcp2_encrypt)(uint8_t *, const ngtcp2_crypto_aead *, const ngtcp2_crypto_aead_ctx *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t);

c_typedef int (*ngtcp2_decrypt)(uint8_t *, const ngtcp2_crypto_aead *, const ngtcp2_crypto_aead_ctx *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t);

c_typedef int (*ngtcp2_hp_mask)(uint8_t *, const ngtcp2_crypto_cipher *, const ngtcp2_crypto_cipher_ctx *, const uint8_t *);

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

c_struct ngtcp2_frame_hd {
  uint64_t type;
};

c_typedef struct ngtcp2_frame_hd ngtcp2_frame_hd;

c_struct ngtcp2_stream {
  uint64_t type;
  uint8_t flags;
  int fin;
  int64_t stream_id;
  uint64_t offset;
  size_t datacnt;
  ngtcp2_vec * data;
};

c_typedef struct ngtcp2_stream ngtcp2_stream;

c_struct ngtcp2_ack_range {
  uint64_t gap;
  uint64_t len;
};

c_typedef struct ngtcp2_ack_range ngtcp2_ack_range;

c_struct ngtcp2_ack {
  uint64_t type;
  int64_t largest_ack;
  uint64_t ack_delay;
  ngtcp2_duration ack_delay_unscaled;
  struct {
    uint64_t ect0;
    uint64_t ect1;
    uint64_t ce;
  } ecn;
  uint64_t first_ack_range;
  size_t rangecnt;
  ngtcp2_ack_range * ranges;
};

c_typedef struct ngtcp2_ack ngtcp2_ack;

c_struct ngtcp2_padding {
  uint64_t type;
  size_t len;
};

c_typedef struct ngtcp2_padding ngtcp2_padding;

c_struct ngtcp2_reset_stream {
  uint64_t type;
  int64_t stream_id;
  uint64_t app_error_code;
  uint64_t final_size;
};

c_typedef struct ngtcp2_reset_stream ngtcp2_reset_stream;

c_struct ngtcp2_connection_close {
  uint64_t type;
  uint64_t error_code;
  uint64_t frame_type;
  size_t reasonlen;
  uint8_t * reason;
};

c_typedef struct ngtcp2_connection_close ngtcp2_connection_close;

c_struct ngtcp2_max_data {
  uint64_t type;
  uint64_t max_data;
};

c_typedef struct ngtcp2_max_data ngtcp2_max_data;

c_struct ngtcp2_max_stream_data {
  uint64_t type;
  int64_t stream_id;
  uint64_t max_stream_data;
};

c_typedef struct ngtcp2_max_stream_data ngtcp2_max_stream_data;

c_struct ngtcp2_max_streams {
  uint64_t type;
  uint64_t max_streams;
};

c_typedef struct ngtcp2_max_streams ngtcp2_max_streams;

c_struct ngtcp2_ping {
  uint64_t type;
};

c_typedef struct ngtcp2_ping ngtcp2_ping;

c_struct ngtcp2_data_blocked {
  uint64_t type;
  uint64_t max_data;
};

c_typedef struct ngtcp2_data_blocked ngtcp2_data_blocked;

c_struct ngtcp2_stream_data_blocked {
  uint64_t type;
  int64_t stream_id;
  uint64_t max_stream_data;
};

c_typedef struct ngtcp2_stream_data_blocked ngtcp2_stream_data_blocked;

c_struct ngtcp2_streams_blocked {
  uint64_t type;
  uint64_t max_streams;
};

c_typedef struct ngtcp2_streams_blocked ngtcp2_streams_blocked;

c_struct ngtcp2_new_connection_id {
  uint64_t type;
  uint64_t seq;
  uint64_t retire_prior_to;
  ngtcp2_cid cid;
  ngtcp2_stateless_reset_token token;
};

c_typedef struct ngtcp2_new_connection_id ngtcp2_new_connection_id;

c_struct ngtcp2_stop_sending {
  uint64_t type;
  int64_t stream_id;
  uint64_t app_error_code;
};

c_typedef struct ngtcp2_stop_sending ngtcp2_stop_sending;

c_struct ngtcp2_path_challenge {
  uint64_t type;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_challenge ngtcp2_path_challenge;

c_struct ngtcp2_path_response {
  uint64_t type;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_response ngtcp2_path_response;

c_struct ngtcp2_new_token {
  uint64_t type;
  uint64_t seq;
  uint8_t * token;
  size_t tokenlen;
};

c_typedef struct ngtcp2_new_token ngtcp2_new_token;

c_struct ngtcp2_retire_connection_id {
  uint64_t type;
  uint64_t seq;
};

c_typedef struct ngtcp2_retire_connection_id ngtcp2_retire_connection_id;

c_struct ngtcp2_handshake_done {
  uint64_t type;
};

c_typedef struct ngtcp2_handshake_done ngtcp2_handshake_done;

c_struct ngtcp2_datagram {
  uint64_t type;
  uint64_t dgram_id;
  size_t datacnt;
  ngtcp2_vec * data;
};

c_typedef struct ngtcp2_datagram ngtcp2_datagram;

c_union ngtcp2_frame {
  ngtcp2_frame_hd hd;
  ngtcp2_stream stream;
  ngtcp2_ack ack;
  ngtcp2_padding padding;
  ngtcp2_reset_stream reset_stream;
  ngtcp2_connection_close connection_close;
  ngtcp2_max_data max_data;
  ngtcp2_max_stream_data max_stream_data;
  ngtcp2_max_streams max_streams;
  ngtcp2_ping ping;
  ngtcp2_data_blocked data_blocked;
  ngtcp2_stream_data_blocked stream_data_blocked;
  ngtcp2_streams_blocked streams_blocked;
  ngtcp2_new_connection_id new_connection_id;
  ngtcp2_stop_sending stop_sending;
  ngtcp2_path_challenge path_challenge;
  ngtcp2_path_response path_response;
  ngtcp2_new_token new_token;
  ngtcp2_retire_connection_id retire_connection_id;
  ngtcp2_handshake_done handshake_done;
  ngtcp2_datagram datagram;
};

c_typedef union ngtcp2_frame ngtcp2_frame;

c_proto ngtcp2_ssize ngtcp2_pkt_encode_hd_long(uint8_t * out, size_t outlen, const ngtcp2_pkt_hd * hd);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_hd_short(uint8_t * out, size_t outlen, const ngtcp2_pkt_hd * hd);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_frame(uint8_t * out, size_t outlen, ngtcp2_frame * fr);

c_struct ngtcp2_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct ngtcp2_buf ngtcp2_buf;

c_proto void ngtcp2_buf_init(ngtcp2_buf * buf, uint8_t * begin, size_t len);

c_fn static inline size_t ngtcp2_buf_left(const ngtcp2_buf * buf) {
  return (size_t)(buf->end - buf->last);
}

c_proto size_t ngtcp2_buf_cap(const ngtcp2_buf * buf);

c_struct ngtcp2_crypto_km {
  ngtcp2_vec secret;
  ngtcp2_crypto_aead_ctx aead_ctx;
  ngtcp2_vec iv;
  int64_t pkt_num;
  uint64_t use_count;
  uint8_t flags;
};

c_typedef struct ngtcp2_crypto_km ngtcp2_crypto_km;

c_struct ngtcp2_crypto_cc {
  ngtcp2_crypto_aead aead;
  ngtcp2_crypto_cipher hp;
  ngtcp2_crypto_km * ckm;
  ngtcp2_crypto_cipher_ctx hp_ctx;
  ngtcp2_encrypt encrypt;
  ngtcp2_decrypt decrypt;
  ngtcp2_hp_mask hp_mask;
};

c_typedef struct ngtcp2_crypto_cc ngtcp2_crypto_cc;

c_proto void ngtcp2_crypto_create_nonce(uint8_t * dest, const uint8_t * iv, size_t ivlen, int64_t pkt_num);

c_struct ngtcp2_ppe {
  ngtcp2_buf buf;
  ngtcp2_crypto_cc * cc;
  size_t dgram_offset;
  size_t hdlen;
  size_t len_offset;
  size_t pkt_num_offset;
  size_t pkt_numlen;
  int64_t pkt_num;
  uint8_t nonce[32];
};

c_typedef struct ngtcp2_ppe ngtcp2_ppe;

c_proto void ngtcp2_ppe_init(ngtcp2_ppe * ppe, uint8_t * out, size_t outlen, size_t dgram_offset, ngtcp2_crypto_cc * cc);

c_proto int ngtcp2_ppe_encode_hd(ngtcp2_ppe * ppe, const ngtcp2_pkt_hd * hd);

c_proto int ngtcp2_ppe_encode_frame(ngtcp2_ppe * ppe, ngtcp2_frame * fr);

c_proto ngtcp2_ssize ngtcp2_ppe_final(ngtcp2_ppe * ppe, const uint8_t * * ppkt);

c_proto size_t ngtcp2_ppe_left(const ngtcp2_ppe * ppe);

c_proto size_t ngtcp2_ppe_dgram_padding(ngtcp2_ppe * ppe);

c_proto size_t ngtcp2_ppe_dgram_padding_size(ngtcp2_ppe * ppe, size_t n);

c_proto size_t ngtcp2_ppe_padding_size(ngtcp2_ppe * ppe, size_t n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto uint8_t * ngtcp2_setmem(uint8_t * dest, uint8_t b, size_t n);

c_proto const uint8_t * ngtcp2_get_uvarint(uint64_t * dest, const uint8_t * p);

c_fn static inline const uint8_t * ngtcp2_get_varint(int64_t * dest, const uint8_t * p) {
  uint64_t n;
  p = ngtcp2_get_uvarint(&n, p);
  *dest = (int64_t)n;
  return p;
}

c_proto uint8_t * ngtcp2_put_uvarint30(uint8_t * p, uint32_t n);

c_proto size_t ngtcp2_put_uvarintlen(uint64_t n);

c_fn static inline long long ngtcp2_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long ngtcp2_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int ngtcp2_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short ngtcp2_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char ngtcp2_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char ngtcp2_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long ngtcp2_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long ngtcp2_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int ngtcp2_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short ngtcp2_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char ngtcp2_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long ngtcp2_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long ngtcp2_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int ngtcp2_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short ngtcp2_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char ngtcp2_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char ngtcp2_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long ngtcp2_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long ngtcp2_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int ngtcp2_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short ngtcp2_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char ngtcp2_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_fn void ngtcp2_ppe_init(ngtcp2_ppe * ppe, uint8_t * out, size_t outlen, size_t dgram_offset, ngtcp2_crypto_cc * cc) {
  ngtcp2_buf_init(&ppe->buf, out, outlen);
  ppe->dgram_offset = dgram_offset;
  ppe->hdlen = 0;
  ppe->len_offset = 0;
  ppe->pkt_num_offset = 0;
  ppe->pkt_numlen = 0;
  ppe->pkt_num = 0;
  ppe->cc = cc;
}

c_fn static size_t ppe_sample_offset(ngtcp2_ppe * ppe) {
  return ppe->pkt_num_offset + 4;
}

c_fn int ngtcp2_ppe_encode_hd(ngtcp2_ppe * ppe, const ngtcp2_pkt_hd * hd) {
  ngtcp2_ssize rv;
  ngtcp2_buf * buf = &ppe->buf;
  size_t buf_left = ngtcp2_buf_left(buf);
  ngtcp2_crypto_cc * cc = ppe->cc;
  if (buf_left <= cc->aead.max_overhead) {
    return -202;
  }
  if (hd->flags & 1U) {
    ppe->len_offset = 1 + 4 + 1 + hd->dcid.datalen + 1 + hd->scid.datalen;
    if (hd->type == NGTCP2_PKT_INITIAL) {
      ppe->len_offset += ngtcp2_put_uvarintlen(hd->tokenlen) + hd->tokenlen;
    }
    ppe->pkt_num_offset = ppe->len_offset + 4;
    rv = ngtcp2_pkt_encode_hd_long(buf->last, buf_left - cc->aead.max_overhead, hd);
  } else {
    ppe->pkt_num_offset = 1 + hd->dcid.datalen;
    rv = ngtcp2_pkt_encode_hd_short(buf->last, buf_left - cc->aead.max_overhead, hd);
  }
  if (rv < 0) {
    return (int)rv;
  }
  buf->last += rv;
  if (ngtcp2_buf_cap(buf) < ppe_sample_offset(ppe) + 16 || ngtcp2_ppe_left(ppe) == 0) {
    return -202;
  }
  ppe->pkt_numlen = hd->pkt_numlen;
  ppe->hdlen = (size_t)rv;
  ppe->pkt_num = hd->pkt_num;
  return 0;
}

c_fn int ngtcp2_ppe_encode_frame(ngtcp2_ppe * ppe, ngtcp2_frame * fr) {
  ngtcp2_ssize rv;
  ngtcp2_buf * buf = &ppe->buf;
  size_t buf_left = ngtcp2_buf_left(buf);
  ngtcp2_crypto_cc * cc = ppe->cc;
  if (buf_left <= cc->aead.max_overhead) {
    return -202;
  }
  rv = ngtcp2_pkt_encode_frame(buf->last, buf_left - cc->aead.max_overhead, fr);
  if (rv < 0) {
    return (int)rv;
  }
  buf->last += rv;
  return 0;
}

c_fn ngtcp2_ssize ngtcp2_ppe_final(ngtcp2_ppe * ppe, const uint8_t * * ppkt) {
  ngtcp2_buf * buf = &ppe->buf;
  ngtcp2_crypto_cc * cc = ppe->cc;
  uint8_t * payload = buf->begin + ppe->hdlen;
  size_t payloadlen = (size_t)((buf)->last - (buf)->pos) - ppe->hdlen;
  uint8_t mask[16];
  uint8_t * p;
  size_t i;
  int rv;
  ((void)(sizeof(((cc->encrypt) ? 1 : 0))), __c_stmt_expr({ if (cc->encrypt) { } else __assert_fail("cc->encrypt", __FILE__, 135, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((cc->hp_mask) ? 1 : 0))), __c_stmt_expr({ if (cc->hp_mask) { } else __assert_fail("cc->hp_mask", __FILE__, 136, __PRETTY_FUNCTION__); }));
  if (ppe->len_offset) {
    ngtcp2_put_uvarint30(buf->begin + ppe->len_offset, (uint16_t)(payloadlen + ppe->pkt_numlen + cc->aead.max_overhead));
  }
  ngtcp2_crypto_create_nonce(ppe->nonce, cc->ckm->iv.base, cc->ckm->iv.len, ppe->pkt_num);
  rv = cc->encrypt(payload, &cc->aead, &cc->ckm->aead_ctx, payload, payloadlen, ppe->nonce, cc->ckm->iv.len, buf->begin, ppe->hdlen);
  if (rv != 0) {
    return -502;
  }
  buf->last = payload + payloadlen + cc->aead.max_overhead;
  ((void)(sizeof(((ppe_sample_offset(ppe) + 16 <= (size_t)((buf)->last - (buf)->pos)) ? 1 : 0))), __c_stmt_expr({ if (ppe_sample_offset(ppe) + 16 <= (size_t)((buf)->last - (buf)->pos)) { } else __assert_fail("ppe_sample_offset(ppe) + NGTCP2_HP_SAMPLELEN <= ngtcp2_buf_len(buf)", __FILE__, 156, __PRETTY_FUNCTION__); }));
  rv = cc->hp_mask(mask, &cc->hp, &cc->hp_ctx, buf->begin + ppe_sample_offset(ppe));
  if (rv != 0) {
    return -502;
  }
  p = buf->begin;
  if (*p & 128U) {
    *p = (uint8_t)(*p ^ (mask[0] & 15U));
  } else {
    *p = (uint8_t)(*p ^ (mask[0] & 31U));
  }
  p = buf->begin + ppe->pkt_num_offset;
  for (i = 0; i < ppe->pkt_numlen; ++i) {
    *(p + i) ^= mask[i + 1];
  }
  if (ppkt != ((void *)0)) {
    *ppkt = buf->begin;
  }
  return (ngtcp2_ssize)(size_t)((buf)->last - (buf)->pos);
}

c_fn size_t ngtcp2_ppe_left(const ngtcp2_ppe * ppe) {
  ngtcp2_crypto_cc * cc = ppe->cc;
  size_t buf_left = ngtcp2_buf_left(&ppe->buf);
  if (buf_left <= cc->aead.max_overhead) {
    return 0;
  }
  return buf_left - cc->aead.max_overhead;
}

c_fn size_t ngtcp2_ppe_padding_size(ngtcp2_ppe * ppe, size_t n) {
  ngtcp2_crypto_cc * cc = ppe->cc;
  ngtcp2_buf * buf = &ppe->buf;
  size_t pktlen = (size_t)((buf)->last - (buf)->pos) + cc->aead.max_overhead;
  size_t len = 0;
  size_t min_pktlen;
  n = ngtcp2_min_unsigned_long_int((n), (ngtcp2_buf_cap(buf)));
  if (pktlen < n) {
    len = n - pktlen;
  }
  min_pktlen = ppe_sample_offset(ppe) + 16;
  if (pktlen < min_pktlen) {
    len = ngtcp2_max_unsigned_long_int((len), (min_pktlen - pktlen));
  }
  ((void)(sizeof(((ngtcp2_buf_left(buf) >= len + cc->aead.max_overhead) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_buf_left(buf) >= len + cc->aead.max_overhead) { } else __assert_fail("ngtcp2_buf_left(buf) >= len + cc->aead.max_overhead", __FILE__, 214, __PRETTY_FUNCTION__); }));
  if (len == 0) {
    return 0;
  }
  buf->last = ngtcp2_setmem(buf->last, 0, len);
  return len;
}

c_fn size_t ngtcp2_ppe_dgram_padding(ngtcp2_ppe * ppe) {
  return ngtcp2_ppe_dgram_padding_size(ppe, 1200);
}

c_fn size_t ngtcp2_ppe_dgram_padding_size(ngtcp2_ppe * ppe, size_t n) {
  ngtcp2_crypto_cc * cc = ppe->cc;
  ngtcp2_buf * buf = &ppe->buf;
  size_t pktlen = (size_t)((buf)->last - (buf)->pos) + cc->aead.max_overhead;
  size_t dgramlen = ppe->dgram_offset + pktlen;
  size_t len;
  size_t min_pktlen;
  n = ngtcp2_min_unsigned_long_int((n), (ppe->dgram_offset + ngtcp2_buf_cap(buf)));
  if (dgramlen < n) {
    len = n - dgramlen;
  } else {
    len = 0;
  }
  min_pktlen = ppe_sample_offset(ppe) + 16;
  if (pktlen < min_pktlen) {
    len = ngtcp2_max_unsigned_long_int((len), (min_pktlen - pktlen));
  }
  ((void)(sizeof(((ngtcp2_buf_left(buf) >= len + cc->aead.max_overhead) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_buf_left(buf) >= len + cc->aead.max_overhead) { } else __assert_fail("ngtcp2_buf_left(buf) >= len + cc->aead.max_overhead", __FILE__, 253, __PRETTY_FUNCTION__); }));
  if (len == 0) {
    return 0;
  }
  buf->last = ngtcp2_setmem(buf->last, 0, len);
  return len;
}

c_tu_end sourceTU

end Ngtcp2.Ppe
