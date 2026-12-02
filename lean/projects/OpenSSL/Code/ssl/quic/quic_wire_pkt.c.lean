import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicWirePkt

open C99

c_tu_begin sourceTU "ssl/quic/quic_wire_pkt.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_CipherFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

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

c_proto void ossl_quic_vlint_encode_n(unsigned char * buf, uint64_t v, int n);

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
c_fn static inline size_t maxmaxsize(size_t lenbytes) {
  if (lenbytes >= (sizeof(size_t)) || lenbytes == 0)
    return (18446744073709551615UL);
  return ((size_t)1 << (lenbytes * 8)) - 1 + lenbytes;
}

c_pp "__attribute__((unused))"
c_fn static inline WPACKET_SUB * wpacket_sub_new(WPACKET * pkt) {
  WPACKET_SUB * sub;
  uint32_t idx;
  if (pkt->nsubs != 0) {
    idx = __builtin_ffs(pkt->nsubs) - 1;
    pkt->nsubs &= (~(1 << idx));
    sub = &pkt->inline_subs[idx];
    memset(sub, 0, (sizeof((*sub))));
    sub->flags = 8;
  } else {
    sub = CRYPTO_zalloc((sizeof((*sub))), "include/internal/packet_inline.h", 143);
    if (sub == ((void *)0))
      return ((void *)0);
  }
  return sub;
}

c_pp "__attribute__((unused))"
c_fn static inline void wpacket_sub_free(WPACKET * pkt, WPACKET_SUB * sub) {
  if (sub == ((void *)0))
    return;
  if (sub->flags & 8) {
    uintptr_t idx = ((uintptr_t)sub - (uintptr_t)pkt->inline_subs) / (sizeof(WPACKET_SUB));
    pkt->nsubs |= (1 << idx);
    return;
  }
  CRYPTO_free(sub, "include/internal/packet_inline.h", 160);
}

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
c_fn static inline int wpacket_intern_init_len(WPACKET * pkt, size_t lenbytes) {
  unsigned char * lenchars;
  pkt->curr = 0;
  pkt->written = 0;
  pkt->nsubs = (1 << 6) - 1;
  if ((pkt->subs = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  if (lenbytes == 0)
    return 1;
  pkt->subs->pwritten = lenbytes;
  pkt->subs->lenbytes = lenbytes;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars)) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
    return 0;
  }
  pkt->subs->packet_len = 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_static_len_int(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  size_t max = maxmaxsize(lenbytes);
  pkt->staticbuf = buf;
  pkt->buf = ((void *)0);
  pkt->maxsize = (max < len) ? max : len;
  pkt->endfirst = 0;
  pkt->subs = ((void *)0);
  if (!__builtin_expect(!!((buf != ((void *)0) && len > 0) != 0), 1))
    return 0;
  return wpacket_intern_init_len(pkt, lenbytes);
}

c_pp "__attribute__((unused))"
c_fn static inline int put_quic_value(unsigned char * data, size_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  if (ossl_quic_vlint_encode_len(value) > len)
    return 0;
  ossl_quic_vlint_encode_n(data, value, (int)len);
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
c_fn static inline int wpacket_intern_close(WPACKET * pkt, WPACKET_SUB * sub, int doclose) {
  size_t packlen = pkt->written - sub->pwritten;
  if (packlen == 0 && (sub->flags & 1) != 0)
    return 0;
  if (packlen == 0 && sub->flags & 2) {
    if (!doclose)
      return 0;
    if ((pkt->curr - sub->lenbytes) == sub->packet_len) {
      pkt->written -= sub->lenbytes;
      pkt->curr -= sub->lenbytes;
    }
    sub->packet_len = 0;
    sub->lenbytes = 0;
  }
  if (sub->lenbytes > 0) {
    unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
    if (buf != ((void *)0)) {
      if ((sub->flags & 4) == 0) {
        if (!put_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      } else {
        if (!put_quic_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      }
    }
  } else
    if (pkt->endfirst && sub->parent != ((void *)0) && (packlen != 0 || (sub->flags & 2) == 0)) {
      size_t tmplen = packlen;
      size_t numlenbytes = 1;
      while ((tmplen = tmplen >> 8) > 0)
        numlenbytes++;
      if (!WPACKET_put_bytes___int(pkt, packlen, numlenbytes))
        return 0;
      if (packlen > 127) {
        numlenbytes |= 128;
        if (!WPACKET_put_bytes___int(pkt, numlenbytes, 1))
          return 0;
      }
    }
  if (doclose) {
    pkt->subs = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_finish_int(WPACKET * pkt) {
  int ret;
  if (pkt->subs == ((void *)0) || pkt->subs->parent != ((void *)0))
    return 0;
  ret = wpacket_intern_close(pkt, pkt->subs, 1);
  if (ret) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
  }
  return ret;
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

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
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

c_fn static inline int PACKET_peek_net_4(const PACKET * pkt, unsigned long * data) {
  if (PACKET_remaining(pkt) < 4)
    return 0;
  *data = ((unsigned long)(*pkt->curr)) << 24;
  *data |= ((unsigned long)(*(pkt->curr + 1))) << 16;
  *data |= ((unsigned long)(*(pkt->curr + 2))) << 8;
  *data |= *(pkt->curr + 3);
  return 1;
}

c_fn static inline int PACKET_get_net_4(PACKET * pkt, unsigned long * data) {
  if (!PACKET_peek_net_4(pkt, data))
    return 0;
  packet_forward(pkt, 4);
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

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_reserve_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_reserve_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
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

c_proto int WPACKET_quic_write_vlint(WPACKET * pkt, uint64_t v);

c_typedef uint64_t QUIC_PN;

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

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
c_fn static inline int ossl_quic_pkt_type_can_share_dgram(uint32_t pkt_type) {
  return ossl_quic_pkt_type_is_encrypted(pkt_type);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_pkt_type_must_be_last(uint32_t pkt_type) {
  return !ossl_quic_pkt_type_can_share_dgram(pkt_type) || pkt_type == 5;
}

c_fwd struct quic_pkt_hdr_ptrs_st;

c_typedef struct quic_pkt_hdr_ptrs_st QUIC_PKT_HDR_PTRS;

c_struct quic_hdr_protector_st {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  EVP_CIPHER_CTX * cipher_ctx;
  EVP_CIPHER * cipher;
  uint32_t cipher_id;
};

c_typedef struct quic_hdr_protector_st QUIC_HDR_PROTECTOR;

c_proto void ossl_quic_hdr_protector_cleanup(QUIC_HDR_PROTECTOR * hpr);

c_proto int ossl_quic_hdr_protector_decrypt_fields(QUIC_HDR_PROTECTOR * hpr, const unsigned char * sample, size_t sample_len, unsigned char * first_byte, unsigned char * pn_bytes);

c_proto int ossl_quic_hdr_protector_encrypt_fields(QUIC_HDR_PROTECTOR * hpr, const unsigned char * sample, size_t sample_len, unsigned char * first_byte, unsigned char * pn_bytes);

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

c_struct quic_pkt_hdr_ptrs_st {
  unsigned char * raw_start;
  unsigned char * raw_sample;
  size_t raw_sample_len;
  unsigned char * raw_pn;
};

c_proto int ossl_quic_wire_encode_pkt_hdr(WPACKET * pkt, size_t short_conn_id_len, const QUIC_PKT_HDR * hdr, QUIC_PKT_HDR_PTRS * ptrs);

c_proto int ossl_quic_calculate_retry_integrity_tag(OSSL_LIB_CTX * libctx, const char * propq, const QUIC_PKT_HDR * hdr, const QUIC_CONN_ID * client_initial_dcid, unsigned char * tag);

c_fn int ossl_quic_hdr_protector_init(QUIC_HDR_PROTECTOR * hpr, OSSL_LIB_CTX * libctx, const char * propq, uint32_t cipher_id, const unsigned char * quic_hp_key, size_t quic_hp_key_len) {
  const char * cipher_name = ((void *)0);
  switch (cipher_id) {
  case 1:
    cipher_name = "AES-128-ECB";
  break;
  case 2:
    cipher_name = "AES-256-ECB";
  break;
  case 3:
    cipher_name = "ChaCha20";
  break;
  default:
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 34, __func__), ERR_set_error)((20), ((268 | (2 << 18L))), ((void *)0));
  return 0;
  }
  hpr->cipher_ctx = EVP_CIPHER_CTX_new();
  if (hpr->cipher_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 40, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    return 0;
  }
  hpr->cipher = EVP_CIPHER_fetch(libctx, cipher_name, propq);
  if (hpr->cipher == ((void *)0) || quic_hp_key_len != (size_t)EVP_CIPHER_get_key_length(hpr->cipher)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 47, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EVP_CipherInit_ex(hpr->cipher_ctx, hpr->cipher, ((void *)0), quic_hp_key, ((void *)0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 53, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  hpr->libctx = libctx;
  hpr->propq = propq;
  hpr->cipher_id = cipher_id;
  return 1;
  err:
  ossl_quic_hdr_protector_cleanup(hpr);
  return 0;
}

c_fn void ossl_quic_hdr_protector_cleanup(QUIC_HDR_PROTECTOR * hpr) {
  EVP_CIPHER_CTX_free(hpr->cipher_ctx);
  hpr->cipher_ctx = ((void *)0);
  EVP_CIPHER_free(hpr->cipher);
  hpr->cipher = ((void *)0);
}

c_fn static int hdr_generate_mask(QUIC_HDR_PROTECTOR * hpr, const unsigned char * sample, size_t sample_len, unsigned char * mask) {
  int l = 0;
  unsigned char dst[16];
  static const unsigned char zeroes[5] = { 0 };
  size_t i;
  if (hpr->cipher_id == 1 || hpr->cipher_id == 2) {
    if (sample_len < 16) {
      (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 88, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (!EVP_CipherInit_ex(hpr->cipher_ctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0), 1) || !EVP_CipherUpdate(hpr->cipher_ctx, dst, &l, sample, 16)) {
      (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 94, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
      return 0;
    }
    for (i = 0; i < 5; ++i)
      mask[i] = dst[i];
  } else
    if (hpr->cipher_id == 3) {
      if (sample_len < 16) {
        (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 102, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
        return 0;
      }
      if (!EVP_CipherInit_ex(hpr->cipher_ctx, ((void *)0), ((void *)0), ((void *)0), sample, 1) || !EVP_CipherUpdate(hpr->cipher_ctx, mask, &l, zeroes, (sizeof((zeroes))))) {
        (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 109, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
        return 0;
      }
    } else {
      (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 113, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      ((void)(0));
      return 0;
    }
  return 1;
}

c_fn int ossl_quic_hdr_protector_decrypt(QUIC_HDR_PROTECTOR * hpr, QUIC_PKT_HDR_PTRS * ptrs) {
  return ossl_quic_hdr_protector_decrypt_fields(hpr, ptrs->raw_sample, ptrs->raw_sample_len, ptrs->raw_start, ptrs->raw_pn);
}

c_fn int ossl_quic_hdr_protector_decrypt_fields(QUIC_HDR_PROTECTOR * hpr, const unsigned char * sample, size_t sample_len, unsigned char * first_byte, unsigned char * pn_bytes) {
  unsigned char mask[5];
  unsigned char pn_len;
  unsigned char i;
  if (!hdr_generate_mask(hpr, sample, sample_len, mask))
    return 0;
  *first_byte ^= mask[0] & ((*first_byte & 128) != 0 ? 15 : 31);
  pn_len = (*first_byte & 3) + 1;
  for (i = 0; i < pn_len; ++i)
    pn_bytes[i] ^= mask[i + 1];
  return 1;
}

c_fn int ossl_quic_hdr_protector_encrypt(QUIC_HDR_PROTECTOR * hpr, QUIC_PKT_HDR_PTRS * ptrs) {
  return ossl_quic_hdr_protector_encrypt_fields(hpr, ptrs->raw_sample, ptrs->raw_sample_len, ptrs->raw_start, ptrs->raw_pn);
}

c_fn int ossl_quic_hdr_protector_encrypt_fields(QUIC_HDR_PROTECTOR * hpr, const unsigned char * sample, size_t sample_len, unsigned char * first_byte, unsigned char * pn_bytes) {
  unsigned char mask[5];
  unsigned char pn_len;
  unsigned char i;
  if (!hdr_generate_mask(hpr, sample, sample_len, mask))
    return 0;
  pn_len = (*first_byte & 3) + 1;
  for (i = 0; i < pn_len; ++i)
    pn_bytes[i] ^= mask[i + 1];
  *first_byte ^= mask[0] & ((*first_byte & 128) != 0 ? 15 : 31);
  return 1;
}

c_fn int ossl_quic_wire_decode_pkt_hdr(PACKET * pkt, size_t short_conn_id_len, int partial, int nodata, QUIC_PKT_HDR * hdr, QUIC_PKT_HDR_PTRS * ptrs, uint64_t * fail_cause) {
  unsigned int b0;
  unsigned char * pn = ((void *)0);
  size_t l = PACKET_remaining(pkt);
  if (fail_cause != ((void *)0))
    *fail_cause = (1 << 0);
  if (ptrs != ((void *)0)) {
    ptrs->raw_start = (unsigned char *)PACKET_data(pkt);
    ptrs->raw_sample = ((void *)0);
    ptrs->raw_sample_len = 0;
    ptrs->raw_pn = ((void *)0);
  }
  if (l < 7 || !PACKET_get_1(pkt, &b0))
    return 0;
  hdr->partial = partial;
  hdr->unused = 0;
  hdr->reserved = 0;
  if ((b0 & 128) == 0) {
    if (short_conn_id_len > 20)
      return 0;
    if ((b0 & 64) == 0 || l < 21)
      return 0;
    hdr->type = 5;
    hdr->fixed = 1;
    hdr->spin_bit = (b0 & 32) != 0;
    if (partial) {
      hdr->key_phase = 0;
      hdr->pn_len = 0;
      hdr->reserved = 0;
    } else {
      hdr->key_phase = (b0 & 4) != 0;
      hdr->pn_len = (b0 & 3) + 1;
      hdr->reserved = (b0 & 24) >> 3;
    }
    if (!PACKET_copy_bytes(pkt, hdr->dst_conn_id.id, short_conn_id_len))
      return 0;
    hdr->dst_conn_id.id_len = (unsigned char)short_conn_id_len;
    memset(hdr->pn, 0, (sizeof((hdr->pn))));
    pn = (unsigned char *)PACKET_data(pkt);
    if (partial) {
      if (!PACKET_forward(pkt, (sizeof((hdr->pn)))))
        return 0;
    } else {
      if (!PACKET_copy_bytes(pkt, hdr->pn, hdr->pn_len))
        return 0;
    }
    hdr->version = 0;
    hdr->src_conn_id.id_len = 0;
    hdr->token = ((void *)0);
    hdr->token_len = 0;
    hdr->len = PACKET_remaining(pkt);
    hdr->data = PACKET_data(pkt);
    if (!PACKET_forward(pkt, hdr->len))
      return 0;
  } else {
    unsigned long version;
    unsigned int dst_conn_id_len;
    unsigned int src_conn_id_len;
    unsigned int raw_type;
    if (!PACKET_get_net_4(pkt, &version))
      return 0;
    if (version != 0 && (b0 & 64) == 0)
      return 0;
    if (!PACKET_get_1(pkt, &dst_conn_id_len) || dst_conn_id_len > 20 || !PACKET_copy_bytes(pkt, hdr->dst_conn_id.id, dst_conn_id_len) || !PACKET_get_1(pkt, &src_conn_id_len) || src_conn_id_len > 20 || !PACKET_copy_bytes(pkt, hdr->src_conn_id.id, src_conn_id_len))
      return 0;
    hdr->version = (uint32_t)version;
    hdr->dst_conn_id.id_len = (unsigned char)dst_conn_id_len;
    hdr->src_conn_id.id_len = (unsigned char)src_conn_id_len;
    if (version == 0) {
      hdr->type = 6;
      hdr->fixed = (b0 & 64) != 0;
      hdr->data = PACKET_data(pkt);
      hdr->len = PACKET_remaining(pkt);
      if ((hdr->len % 4) != 0)
        return 0;
      hdr->partial = 0;
      hdr->pn_len = 0;
      hdr->spin_bit = 0;
      hdr->key_phase = 0;
      hdr->token = ((void *)0);
      hdr->token_len = 0;
      memset(hdr->pn, 0, (sizeof((hdr->pn))));
      if (!PACKET_forward(pkt, hdr->len))
        return 0;
    } else
      if (version != ((uint32_t)1)) {
        if (fail_cause != ((void *)0))
          *fail_cause |= (1 << 1);
        return 0;
      } else {
        if (l < 21)
          return 0;
        raw_type = ((b0 >> 4) & 3);
        switch (raw_type) {
        case 0:
          hdr->type = 1;
        break;
        case 1:
          hdr->type = 2;
        break;
        case 2:
          hdr->type = 3;
        break;
        case 3:
          hdr->type = 4;
        break;
        }
        hdr->pn_len = 0;
        hdr->fixed = 1;
        hdr->spin_bit = 0;
        hdr->key_phase = 0;
        if (hdr->type == 1) {
          uint64_t token_len;
          if (!PACKET_get_quic_vlint(pkt, &token_len) || token_len > (18446744073709551615UL) || !PACKET_get_bytes(pkt, &hdr->token, (size_t)token_len))
            return 0;
          hdr->token_len = (size_t)token_len;
          if (token_len == 0)
            hdr->token = ((void *)0);
        } else {
          hdr->token = ((void *)0);
          hdr->token_len = 0;
        }
        if (hdr->type == 4) {
          hdr->data = PACKET_data(pkt);
          hdr->len = PACKET_remaining(pkt);
          hdr->partial = 0;
          hdr->unused = b0 & 15;
          memset(hdr->pn, 0, (sizeof((hdr->pn))));
          if (!PACKET_forward(pkt, hdr->len))
            return 0;
        } else {
          uint64_t len;
          hdr->pn_len = partial ? 0 : ((b0 & 3) + 1);
          hdr->reserved = partial ? 0 : ((b0 & 12) >> 2);
          if (!PACKET_get_quic_vlint(pkt, &len) || len < (sizeof((hdr->pn))))
            return 0;
          if (!nodata && len > PACKET_remaining(pkt))
            return 0;
          pn = (unsigned char *)PACKET_data(pkt);
          memset(hdr->pn, 0, (sizeof((hdr->pn))));
          if (partial) {
            if (!PACKET_forward(pkt, (sizeof((hdr->pn)))))
              return 0;
            hdr->len = (size_t)(len - (sizeof((hdr->pn))));
          } else {
            if (!PACKET_copy_bytes(pkt, hdr->pn, hdr->pn_len))
              return 0;
            hdr->len = (size_t)(len - hdr->pn_len);
          }
          if (nodata) {
            hdr->data = ((void *)0);
          } else {
            hdr->data = PACKET_data(pkt);
            if (!PACKET_forward(pkt, hdr->len))
              return 0;
          }
        }
      }
  }
  if (ptrs != ((void *)0)) {
    ptrs->raw_pn = pn;
    if (pn != ((void *)0)) {
      ptrs->raw_sample = pn + 4;
      ptrs->raw_sample_len = PACKET_end(pkt) - ptrs->raw_sample;
    }
  }
  if (fail_cause != ((void *)0))
    *fail_cause &= ~(1 << 0);
  return 1;
}

c_fn int ossl_quic_wire_encode_pkt_hdr(WPACKET * pkt, size_t short_conn_id_len, const QUIC_PKT_HDR * hdr, QUIC_PKT_HDR_PTRS * ptrs) {
  unsigned char b0;
  size_t off_start;
  size_t off_sample;
  size_t off_pn;
  unsigned char * start = WPACKET_get_curr(pkt);
  if (!WPACKET_get_total_written(pkt, &off_start))
    return 0;
  if (ptrs != ((void *)0)) {
    if (!__builtin_expect(!!((pkt->staticbuf != ((void *)0)) != 0), 1))
      return 0;
    ptrs->raw_start = ((void *)0);
    ptrs->raw_sample = ((void *)0);
    ptrs->raw_sample_len = 0;
    ptrs->raw_pn = 0;
  }
  if (hdr->partial || (hdr->type == 5 && hdr->dst_conn_id.id_len != short_conn_id_len))
    return 0;
  if (hdr->type == 5) {
    if (hdr->dst_conn_id.id_len != short_conn_id_len || short_conn_id_len > 20 || hdr->pn_len < 1 || hdr->pn_len > 4)
      return 0;
    b0 = (hdr->spin_bit << 5) | (hdr->key_phase << 2) | (hdr->pn_len - 1) | (hdr->reserved << 3) | 64;
    if (!WPACKET_put_bytes__((pkt), (b0), 1) || !WPACKET_memcpy(pkt, hdr->dst_conn_id.id, short_conn_id_len) || !WPACKET_get_total_written(pkt, &off_pn) || !WPACKET_memcpy(pkt, hdr->pn, hdr->pn_len))
      return 0;
  } else {
    unsigned int raw_type;
    if (hdr->dst_conn_id.id_len > 20 || hdr->src_conn_id.id_len > 20)
      return 0;
    if (ossl_quic_pkt_type_has_pn(hdr->type) && (hdr->pn_len < 1 || hdr->pn_len > 4))
      return 0;
    switch (hdr->type) {
    case 6:
      if (hdr->version != 0)
        return 0;
    raw_type = 0;
    break;
    case 1:
      raw_type = 0;
    break;
    case 2:
      raw_type = 1;
    break;
    case 3:
      raw_type = 2;
    break;
    case 4:
      raw_type = 3;
    break;
    default:
      return 0;
    }
    b0 = (raw_type << 4) | 128;
    if (hdr->type != 6 || hdr->fixed)
      b0 |= 64;
    if (ossl_quic_pkt_type_has_pn(hdr->type)) {
      b0 |= hdr->pn_len - 1;
      b0 |= (hdr->reserved << 2);
    }
    if (hdr->type == 4)
      b0 |= hdr->unused;
    if (!WPACKET_put_bytes__((pkt), (b0), 1) || !WPACKET_put_bytes__((pkt), (hdr->version), 4) || !WPACKET_put_bytes__((pkt), (hdr->dst_conn_id.id_len), 1) || !WPACKET_memcpy(pkt, hdr->dst_conn_id.id, hdr->dst_conn_id.id_len) || !WPACKET_put_bytes__((pkt), (hdr->src_conn_id.id_len), 1) || !WPACKET_memcpy(pkt, hdr->src_conn_id.id, hdr->src_conn_id.id_len))
      return 0;
    if (hdr->type == 6) {
      if (hdr->len > 0 && !WPACKET_reserve_bytes(pkt, hdr->len, ((void *)0)))
        return 0;
      return 1;
    }
    if (hdr->type == 1) {
      if (!WPACKET_quic_write_vlint(pkt, hdr->token_len) || !WPACKET_memcpy(pkt, hdr->token, hdr->token_len))
        return 0;
    }
    if (hdr->type == 4) {
      if (!WPACKET_memcpy(pkt, hdr->token, hdr->token_len))
        return 0;
      return 1;
    }
    if (!WPACKET_quic_write_vlint(pkt, hdr->len + hdr->pn_len) || !WPACKET_get_total_written(pkt, &off_pn) || !WPACKET_memcpy(pkt, hdr->pn, hdr->pn_len))
      return 0;
  }
  if (hdr->len > 0 && !WPACKET_reserve_bytes(pkt, hdr->len, ((void *)0)))
    return 0;
  off_sample = off_pn + 4;
  if (ptrs != ((void *)0)) {
    ptrs->raw_start = start;
    ptrs->raw_sample = start + (off_sample - off_start);
    ptrs->raw_sample_len = WPACKET_get_curr(pkt) + hdr->len - ptrs->raw_sample;
    ptrs->raw_pn = start + (off_pn - off_start);
  }
  return 1;
}

c_fn size_t ossl_quic_wire_get_encoded_pkt_hdr_len(size_t short_conn_id_len, const QUIC_PKT_HDR * hdr) {
  size_t len = 0;
  size_t enclen;
  if (hdr->partial || (hdr->type == 5 && hdr->dst_conn_id.id_len != short_conn_id_len))
    return 0;
  if (hdr->type == 5) {
    if (hdr->dst_conn_id.id_len != short_conn_id_len || short_conn_id_len > 20 || hdr->pn_len < 1 || hdr->pn_len > 4)
      return 0;
    return 1 + short_conn_id_len + hdr->pn_len;
  } else {
    if (hdr->dst_conn_id.id_len > 20 || hdr->src_conn_id.id_len > 20)
      return 0;
    len += 1 + 4 + 1 + hdr->dst_conn_id.id_len + 1 + hdr->src_conn_id.id_len;
    if (ossl_quic_pkt_type_has_pn(hdr->type)) {
      if (hdr->pn_len < 1 || hdr->pn_len > 4)
        return 0;
      len += hdr->pn_len;
    }
    if (hdr->type == 1) {
      enclen = ossl_quic_vlint_encode_len(hdr->token_len);
      if (!enclen)
        return 0;
      len += enclen + hdr->token_len;
    }
    if (!ossl_quic_pkt_type_must_be_last(hdr->type)) {
      enclen = ossl_quic_vlint_encode_len(hdr->len + hdr->pn_len);
      if (!enclen)
        return 0;
      len += enclen;
    }
    return len;
  }
}

c_fn int ossl_quic_wire_get_pkt_hdr_dst_conn_id(const unsigned char * buf, size_t buf_len, size_t short_conn_id_len, QUIC_CONN_ID * dst_conn_id) {
  unsigned char b0;
  size_t blen;
  if (buf_len < 7 || short_conn_id_len > 20)
    return 0;
  b0 = buf[0];
  if ((b0 & 128) != 0) {
    if ((buf[1] || buf[2] || buf[3] || buf[4]) && (b0 & 64) == 0)
      return 0;
    blen = (size_t)buf[5];
    if (blen > 20 || buf_len < 7 + blen)
      return 0;
    dst_conn_id->id_len = (unsigned char)blen;
    memcpy(dst_conn_id->id, buf + 6, blen);
    return 1;
  } else {
    if ((b0 & 64) == 0)
      return 0;
    if (buf_len < 21 + short_conn_id_len)
      return 0;
    dst_conn_id->id_len = (unsigned char)short_conn_id_len;
    memcpy(dst_conn_id->id, buf + 1, short_conn_id_len);
    return 1;
  }
}

c_fn int ossl_quic_wire_decode_pkt_hdr_pn(const unsigned char * enc_pn, size_t enc_pn_len, QUIC_PN largest_pn, QUIC_PN * res_pn) {
  int64_t expected_pn;
  int64_t truncated_pn;
  int64_t candidate_pn;
  int64_t pn_win;
  int64_t pn_hwin;
  int64_t pn_mask;
  switch (enc_pn_len) {
  case 1:
    truncated_pn = enc_pn[0];
  break;
  case 2:
    truncated_pn = ((QUIC_PN)enc_pn[0] << 8) | (QUIC_PN)enc_pn[1];
  break;
  case 3:
    truncated_pn = ((QUIC_PN)enc_pn[0] << 16) | ((QUIC_PN)enc_pn[1] << 8) | (QUIC_PN)enc_pn[2];
  break;
  case 4:
    truncated_pn = ((QUIC_PN)enc_pn[0] << 24) | ((QUIC_PN)enc_pn[1] << 16) | ((QUIC_PN)enc_pn[2] << 8) | (QUIC_PN)enc_pn[3];
  break;
  default:
    return 0;
  }
  expected_pn = largest_pn + 1;
  pn_win = ((int64_t)1) << (enc_pn_len * 8);
  pn_hwin = pn_win / 2;
  pn_mask = pn_win - 1;
  candidate_pn = (expected_pn & ~pn_mask) | truncated_pn;
  if (candidate_pn <= expected_pn - pn_hwin && candidate_pn < (((int64_t)1) << 62) - pn_win)
    *res_pn = candidate_pn + pn_win;
  else
    if (candidate_pn > expected_pn + pn_hwin && candidate_pn >= pn_win)
      *res_pn = candidate_pn - pn_win;
    else
      *res_pn = candidate_pn;
  return 1;
}

c_fn int ossl_quic_wire_determine_pn_len(QUIC_PN pn, QUIC_PN largest_acked) {
  uint64_t num_unacked = (largest_acked == (18446744073709551615UL)) ? pn + 1 : pn - largest_acked;
  if (num_unacked <= (1U << 7))
    return 1;
  if (num_unacked <= (1U << 15))
    return 2;
  if (num_unacked <= (1U << 23))
    return 3;
  return 4;
}

c_fn int ossl_quic_wire_encode_pkt_hdr_pn(QUIC_PN pn, unsigned char * enc_pn, size_t enc_pn_len) {
  switch (enc_pn_len) {
  case 1:
    enc_pn[0] = (unsigned char)pn;
  break;
  case 2:
    enc_pn[1] = (unsigned char)pn;
  enc_pn[0] = (unsigned char)(pn >> 8);
  break;
  case 3:
    enc_pn[2] = (unsigned char)pn;
  enc_pn[1] = (unsigned char)(pn >> 8);
  enc_pn[0] = (unsigned char)(pn >> 16);
  break;
  case 4:
    enc_pn[3] = (unsigned char)pn;
  enc_pn[2] = (unsigned char)(pn >> 8);
  enc_pn[1] = (unsigned char)(pn >> 16);
  enc_pn[0] = (unsigned char)(pn >> 24);
  break;
  default:
    return 0;
  }
  return 1;
}

c_fn int ossl_quic_validate_retry_integrity_tag(OSSL_LIB_CTX * libctx, const char * propq, const QUIC_PKT_HDR * hdr, const QUIC_CONN_ID * client_initial_dcid) {
  unsigned char expected_tag[16];
  const unsigned char * actual_tag;
  if (hdr == ((void *)0) || hdr->len < 16)
    return 0;
  if (!ossl_quic_calculate_retry_integrity_tag(libctx, propq, hdr, client_initial_dcid, expected_tag))
    return 0;
  actual_tag = hdr->data + hdr->len - 16;
  return !CRYPTO_memcmp(expected_tag, actual_tag, 16);
}

c_global static const unsigned char retry_integrity_key[16] = {
  190, 12, 105, 11, 159, 102, 87, 90,
  29, 118, 107, 84, 227, 104, 200, 78
};

c_global static const unsigned char retry_integrity_nonce[12] = {
  70, 21, 153, 211, 93, 99, 43, 242,
  35, 152, 37, 187
};

c_fn int ossl_quic_calculate_retry_integrity_tag(OSSL_LIB_CTX * libctx, const char * propq, const QUIC_PKT_HDR * hdr, const QUIC_CONN_ID * client_initial_dcid, unsigned char * tag) {
  EVP_CIPHER * cipher = ((void *)0);
  EVP_CIPHER_CTX * cctx = ((void *)0);
  int ok = 0;
  int l = 0;
  int l2 = 0;
  int wpkt_valid = 0;
  WPACKET wpkt;
  unsigned char buf[128];
  QUIC_PKT_HDR hdr2;
  size_t hdr_enc_len = 0;
  if (hdr->type != 4 || hdr->version == 0 || hdr->len < 16 || hdr->data == ((void *)0) || client_initial_dcid == ((void *)0) || tag == ((void *)0) || client_initial_dcid->id_len > 20) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 883, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  hdr2 = *hdr;
  hdr2.len = 0;
  if (!WPACKET_init_static_len(&wpkt, buf, (sizeof((buf))), 0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 897, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  wpkt_valid = 1;
  if (!WPACKET_put_bytes__((&wpkt), (client_initial_dcid->id_len), 1) || !WPACKET_memcpy(&wpkt, client_initial_dcid->id, client_initial_dcid->id_len)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 907, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ossl_quic_wire_encode_pkt_hdr(&wpkt, hdr2.dst_conn_id.id_len, &hdr2, ((void *)0)))
    goto err;
  if (!WPACKET_get_total_written(&wpkt, &hdr_enc_len)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 917, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((cipher = EVP_CIPHER_fetch(libctx, "AES-128-GCM", propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 924, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((cctx = EVP_CIPHER_CTX_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 929, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EVP_CipherInit_ex(cctx, cipher, ((void *)0), retry_integrity_key, retry_integrity_nonce, 1)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 935, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_CipherUpdate(cctx, ((void *)0), &l, buf, (int)hdr_enc_len) != 1) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 941, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_CipherUpdate(cctx, ((void *)0), &l, hdr->data, (int)(hdr->len - 16)) != 1) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 949, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_CipherFinal_ex(cctx, ((void *)0), &l2) != 1) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 955, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_CIPHER_CTX_ctrl(cctx, 16, 16, tag) != 1) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_wire_pkt.c", 963, __func__), ERR_set_error)((20), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ok = 1;
  err:
  EVP_CIPHER_free(cipher);
  EVP_CIPHER_CTX_free(cctx);
  if (wpkt_valid)
    WPACKET_finish(&wpkt);
  return ok;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicWirePkt
