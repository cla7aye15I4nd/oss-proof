import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMlDsa.MlDsaEncoders

open C99

c_tu_begin sourceTU "crypto/ml_dsa/ml_dsa_encoders.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_fn static inline __uint16_t __uint16_identity(__uint16_t __x) {
  return __x;
}

c_fn static inline __uint32_t __uint32_identity(__uint32_t __x) {
  return __x;
}

c_fn static inline __uint64_t __uint64_identity(__uint64_t __x) {
  return __x;
}

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u16_le(unsigned char * out, uint16_t val) {
  uint16_t t = __uint16_identity(val);
  memcpy(out, (unsigned char *)&t, 2);
  return out + 2;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u32_le(unsigned char * out, uint32_t val) {
  uint32_t t = __uint32_identity(val);
  memcpy(out, (unsigned char *)&t, 4);
  return out + 4;
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u64_le(unsigned char * out, uint64_t val) {
  uint64_t t = __uint64_identity(val);
  memcpy(out, (unsigned char *)&t, 8);
  return out + 8;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u16_le(uint16_t * val, const unsigned char * in) {
  uint16_t t;
  memcpy((unsigned char *)&t, in, 2);
  *val = __uint16_identity(t);
  return in + 2;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u32_le(uint32_t * val, const unsigned char * in) {
  uint32_t t;
  memcpy((unsigned char *)&t, in, 4);
  *val = __uint32_identity(t);
  return in + 4;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u64_le(uint64_t * val, const unsigned char * in) {
  uint64_t t;
  memcpy((unsigned char *)&t, in, 8);
  *val = __uint64_identity(t);
  return in + 8;
}

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex2(EVP_MD_CTX * ctx, const EVP_MD * type, const OSSL_PARAM * params);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestSqueeze(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_pp "__attribute__((unused))"
c_fn static inline int shake_xof(EVP_MD_CTX * ctx, const EVP_MD * md, const uint8_t * in, size_t in_len, uint8_t * out, size_t out_len) {
  return (EVP_DigestInit_ex2(ctx, md, ((void *)0)) == 1 && EVP_DigestUpdate(ctx, in, in_len) == 1 && EVP_DigestSqueeze(ctx, out, out_len) == 1);
}

c_struct ml_dsa_params_st {
  const char * alg;
  int evp_type;
  int tau;
  int bit_strength;
  int gamma1;
  int gamma2;
  size_t k;
  size_t l;
  int eta;
  int beta;
  int omega;
  int security_category;
  size_t sk_len;
  size_t pk_len;
  size_t sig_len;
};

c_typedef struct ml_dsa_params_st ML_DSA_PARAMS;

c_fwd struct ml_dsa_key_st;

c_typedef struct ml_dsa_key_st ML_DSA_KEY;

c_proto void ossl_ml_dsa_key_reset(ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_key_pub_alloc(ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_key_priv_alloc(ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_key_public_from_private(ML_DSA_KEY * key);

c_fn static inline uint32_t value_barrier_32(uint32_t a) {
  uint32_t r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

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

c_fn static inline int PACKET_buf_init(PACKET * pkt, const unsigned char * buf, size_t len) {
  if (len > (size_t)((18446744073709551615UL) / 2))
    return 0;
  pkt->curr = pkt->msgstart = buf;
  pkt->remaining = len;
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

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_allocate_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_allocate_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fwd struct poly_st;

c_typedef struct poly_st POLY;

c_fwd struct vector_st;

c_typedef struct vector_st VECTOR;

c_fwd struct ml_dsa_sig_st;

c_typedef struct ml_dsa_sig_st ML_DSA_SIG;

c_pp "__attribute__((unused))"
c_fn static inline uint32_t reduce_once(uint32_t x) {
  const uint32_t subtracted = x - 8380417;
  uint32_t mask = (0U - (subtracted >> 31));
  return (mask & x) | (~mask & subtracted);
}

c_pp "__attribute__((unused))"
c_fn static inline uint32_t mod_sub(uint32_t a, uint32_t b) {
  return reduce_once(8380417 + a - b);
}

c_struct poly_st {
  uint32_t coeff[256];
};

c_struct vector_st {
  POLY * poly;
  size_t num_poly;
};

c_pp "__attribute__((unused))"
c_fn static inline void vector_zero(VECTOR * va) {
  if (va->poly != ((void *)0))
    memset(va->poly, 0, va->num_poly * (sizeof((va->poly[0]))));
}

c_struct ml_dsa_key_st {
  OSSL_LIB_CTX * libctx;
  const ML_DSA_PARAMS * params;
  EVP_MD * shake128_md;
  EVP_MD * shake256_md;
  uint8_t rho[32];
  uint8_t tr[64];
  uint8_t K[32];
  uint8_t * pub_encoding;
  uint8_t * priv_encoding;
  uint8_t * seed;
  int prov_flags;
  VECTOR t1;
  VECTOR t0;
  VECTOR s2;
  VECTOR s1;
};

c_struct ml_dsa_sig_st {
  VECTOR z;
  VECTOR hint;
  uint8_t * c_tilde;
  size_t c_tilde_len;
};

c_typedef_fn int ENCODE_FN(const POLY *, WPACKET *);

c_typedef_fn int DECODE_FN(POLY *, PACKET *);

c_proto static int poly_encode_signed_2(const POLY * arg0, WPACKET * arg1);

c_proto static int poly_encode_signed_4(const POLY * arg0, WPACKET * arg1);

c_proto static int poly_encode_signed_two_to_power_17(const POLY * arg0, WPACKET * arg1);

c_proto static int poly_encode_signed_two_to_power_19(const POLY * arg0, WPACKET * arg1);

c_proto static int poly_decode_signed_2(POLY * arg0, PACKET * arg1);

c_proto static int poly_decode_signed_4(POLY * arg0, PACKET * arg1);

c_proto static int poly_decode_signed_two_to_power_17(POLY * arg0, PACKET * arg1);

c_proto static int poly_decode_signed_two_to_power_19(POLY * arg0, PACKET * arg1);

c_fn static int poly_encode_4_bits(const POLY * p, WPACKET * pkt) {
  uint8_t * out;
  const uint32_t * in = p->coeff;
  const uint32_t * end = in + 256;
  if (!WPACKET_allocate_bytes(pkt, ((4) * (256 / 8)), &out))
    return 0;
  do {
    uint32_t z0 = *in++;
    uint32_t z1 = *in++;
    *out++ = z0 | (z1 << 4);
  } while (in < end);
  return 1;
}

c_fn static int poly_encode_6_bits(const POLY * p, WPACKET * pkt) {
  uint8_t * out;
  const uint32_t * in = p->coeff;
  const uint32_t * end = in + 256;
  if (!WPACKET_allocate_bytes(pkt, ((6) * (256 / 8)), &out))
    return 0;
  do {
    uint32_t c0 = *in++;
    uint32_t c1 = *in++;
    uint32_t c2 = *in++;
    uint32_t c3 = *in++;
    *out++ = c0 | (c1 << 6);
    *out++ = (c1 >> 2) | (c2 << 4);
    *out++ = (c2 >> 4) | (c3 << 2);
  } while (in < end);
  return 1;
}

c_fn static int poly_encode_10_bits(const POLY * p, WPACKET * pkt) {
  uint8_t * out;
  const uint32_t * in = p->coeff;
  const uint32_t * end = in + 256;
  if (!WPACKET_allocate_bytes(pkt, ((10) * (256 / 8)), &out))
    return 0;
  do {
    uint32_t c0 = *in++;
    uint32_t c1 = *in++;
    uint32_t c2 = *in++;
    uint32_t c3 = *in++;
    *out++ = (uint8_t)c0;
    *out++ = (uint8_t)((c0 >> 8) | (c1 << 2));
    *out++ = (uint8_t)((c1 >> 6) | (c2 << 4));
    *out++ = (uint8_t)((c2 >> 4) | (c3 << 6));
    *out++ = (uint8_t)(c3 >> 2);
  } while (in < end);
  return 1;
}

c_fn static int poly_decode_10_bits(POLY * p, PACKET * pkt) {
  const uint8_t * in = ((void *)0);
  uint32_t v;
  uint32_t w;
  uint32_t mask = 1023;
  uint32_t * out = p->coeff;
  uint32_t * end = out + 256;
  do {
    if (!PACKET_get_bytes(pkt, &in, 5))
      return 0;
    in = OPENSSL_load_u32_le(&v, in);
    w = *in;
    *out++ = v & mask;
    *out++ = (v >> 10) & mask;
    *out++ = (v >> 20) & mask;
    *out++ = (v >> 30) | (w << 2);
  } while (out < end);
  return 1;
}

c_fn static int poly_encode_signed_4(const POLY * p, WPACKET * pkt) {
  uint8_t * out;
  const uint32_t * in = p->coeff;
  const uint32_t * end = in + 256;
  if (!WPACKET_allocate_bytes(pkt, 32 * 4, &out))
    return 0;
  do {
    uint32_t z = mod_sub(4, *in++);
    *out++ = z | (mod_sub(4, *in++) << 4);
  } while (in < end);
  return 1;
}

c_fn static int poly_decode_signed_4(POLY * p, PACKET * pkt) {
  int i;
  int ret = 0;
  uint32_t v;
  uint32_t * out = p->coeff;
  const uint8_t * in;
  uint32_t msbs;
  uint32_t mask;
  for (i = 0; i < (256 / 8); i++) {
    if (!PACKET_get_bytes(pkt, &in, 4))
      goto err;
    in = OPENSSL_load_u32_le(&v, in);
    msbs = v & 2290649224U;
    mask = (msbs >> 1) | (msbs >> 2) | (msbs >> 3);
    if (value_barrier_32((mask & v) != 0))
      goto err;
    *out++ = mod_sub(4, v & 15);
    *out++ = mod_sub(4, (v >> 4) & 15);
    *out++ = mod_sub(4, (v >> 8) & 15);
    *out++ = mod_sub(4, (v >> 12) & 15);
    *out++ = mod_sub(4, (v >> 16) & 15);
    *out++ = mod_sub(4, (v >> 20) & 15);
    *out++ = mod_sub(4, (v >> 24) & 15);
    *out++ = mod_sub(4, v >> 28);
  }
  ret = 1;
  err:
  return ret;
}

c_fn static int poly_encode_signed_2(const POLY * p, WPACKET * pkt) {
  uint8_t * out;
  const uint32_t * in = p->coeff;
  const uint32_t * end = in + 256;
  if (!WPACKET_allocate_bytes(pkt, ((3) * (256 / 8)), &out))
    return 0;
  do {
    uint32_t z;
    z = mod_sub(2, *in++);
    z |= mod_sub(2, *in++) << 3;
    z |= mod_sub(2, *in++) << 6;
    z |= mod_sub(2, *in++) << 9;
    z |= mod_sub(2, *in++) << 12;
    z |= mod_sub(2, *in++) << 15;
    z |= mod_sub(2, *in++) << 18;
    z |= mod_sub(2, *in++) << 21;
    out = OPENSSL_store_u16_le(out, (uint16_t)z);
    *out++ = (uint8_t)(z >> 16);
  } while (in < end);
  return 1;
}

c_fn static int poly_decode_signed_2(POLY * p, PACKET * pkt) {
  int i;
  int ret = 0;
  uint32_t u = 0;
  uint32_t v = 0;
  uint32_t * out = p->coeff;
  uint32_t msbs;
  uint32_t mask;
  const uint8_t * in;
  for (i = 0; i < (256 / 8); i++) {
    if (!PACKET_get_bytes(pkt, &in, 3))
      goto err;
    memcpy(&u, in, 3);
    OPENSSL_load_u32_le(&v, (uint8_t *)&u);
    msbs = v & 9586980;
    mask = (msbs >> 1) | (msbs >> 2);
    if (value_barrier_32((mask & v) != 0))
      goto err;
    *out++ = mod_sub(2, v & 7);
    *out++ = mod_sub(2, (v >> 3) & 7);
    *out++ = mod_sub(2, (v >> 6) & 7);
    *out++ = mod_sub(2, (v >> 9) & 7);
    *out++ = mod_sub(2, (v >> 12) & 7);
    *out++ = mod_sub(2, (v >> 15) & 7);
    *out++ = mod_sub(2, (v >> 18) & 7);
    *out++ = mod_sub(2, (v >> 21) & 7);
  }
  ret = 1;
  err:
  return ret;
}

c_fn static int poly_encode_signed_two_to_power_12(const POLY * p, WPACKET * pkt) {
  static const uint32_t range = 1U << 12;
  const uint32_t * in = p->coeff;
  const uint32_t * end = in + 256;
  do {
    uint8_t * out;
    uint64_t a1;
    uint64_t a2;
    if (!WPACKET_allocate_bytes(pkt, 13, &out))
      return 0;
    if (out == ((void *)0))
      return 0;
    a1 = ((uint64_t)mod_sub(range, *in++));
    a1 |= ((uint64_t)mod_sub(range, *in++)) << 13;
    a1 |= ((uint64_t)mod_sub(range, *in++)) << 26;
    a1 |= ((uint64_t)mod_sub(range, *in++)) << 39;
    a1 |= (a2 = ((uint64_t)mod_sub(range, *in++))) << 52;
    a2 = (a2 >> 12) | (((uint64_t)mod_sub(range, *in++)) << 1);
    a2 |= ((uint64_t)mod_sub(range, *in++)) << 14;
    a2 |= ((uint64_t)mod_sub(range, *in++)) << 27;
    out = OPENSSL_store_u64_le(out, a1);
    out = OPENSSL_store_u32_le(out, (uint32_t)a2);
    *out = (uint8_t)(a2 >> 32);
  } while (in < end);
  return 1;
}

c_fn static int poly_decode_signed_two_to_power_12(POLY * p, PACKET * pkt) {
  int i;
  int ret = 0;
  uint32_t * out = p->coeff;
  const uint8_t * in;
  static const uint32_t range = 1U << 12;
  static const uint32_t mask_13_bits = (1U << 13) - 1;
  for (i = 0; i < (256 / 8); i++) {
    uint64_t a1;
    uint32_t a2;
    uint32_t b13;
    if (!PACKET_get_bytes(pkt, &in, 13))
      goto err;
    in = OPENSSL_load_u64_le(&a1, in);
    in = OPENSSL_load_u32_le(&a2, in);
    b13 = (uint32_t)*in;
    *out++ = mod_sub(range, a1 & mask_13_bits);
    *out++ = mod_sub(range, (a1 >> 13) & mask_13_bits);
    *out++ = mod_sub(range, (a1 >> 26) & mask_13_bits);
    *out++ = mod_sub(range, (a1 >> 39) & mask_13_bits);
    *out++ = mod_sub(range, (a1 >> 52) | ((a2 << 12) & mask_13_bits));
    *out++ = mod_sub(range, (a2 >> 1) & mask_13_bits);
    *out++ = mod_sub(range, (a2 >> 14) & mask_13_bits);
    *out++ = mod_sub(range, (a2 >> 27) | (b13 << 5));
  }
  ret = 1;
  err:
  return ret;
}

c_fn static int poly_encode_signed_two_to_power_19(const POLY * p, WPACKET * pkt) {
  static const uint32_t range = 1U << 19;
  const uint32_t * in = p->coeff;
  const uint32_t * end = in + 256;
  do {
    uint32_t z0;
    uint32_t z1;
    uint32_t z2;
    uint8_t * out;
    if (!WPACKET_allocate_bytes(pkt, 10, &out))
      return 0;
    z0 = mod_sub(range, *in++);
    z0 |= (z1 = mod_sub(range, *in++)) << 20;
    z1 = (z1 >> 12) | (mod_sub(range, *in++) << 8);
    z1 |= (z2 = mod_sub(range, *in++)) << 28;
    out = OPENSSL_store_u32_le(out, z0);
    out = OPENSSL_store_u32_le(out, z1);
    out = OPENSSL_store_u16_le(out, (uint16_t)(z2 >> 4));
  } while (in < end);
  return 1;
}

c_fn static int poly_decode_signed_two_to_power_19(POLY * p, PACKET * pkt) {
  int i;
  int ret = 0;
  uint32_t * out = p->coeff;
  const uint8_t * in;
  static const uint32_t range = 1U << 19;
  static const uint32_t mask_20_bits = (1U << 20) - 1;
  for (i = 0; i < (256 / 4); i++) {
    uint32_t a1;
    uint32_t a2;
    uint16_t a3;
    if (!PACKET_get_bytes(pkt, &in, 10))
      goto err;
    in = OPENSSL_load_u32_le(&a1, in);
    in = OPENSSL_load_u32_le(&a2, in);
    in = OPENSSL_load_u16_le(&a3, in);
    *out++ = mod_sub(range, a1 & mask_20_bits);
    *out++ = mod_sub(range, (a1 >> 20) | ((a2 & 255) << 12));
    *out++ = mod_sub(range, (a2 >> 8) & mask_20_bits);
    *out++ = mod_sub(range, (a2 >> 28) | (a3 << 4));
  }
  ret = 1;
  err:
  return ret;
}

c_fn static int poly_encode_signed_two_to_power_17(const POLY * p, WPACKET * pkt) {
  static const uint32_t range = 1U << 17;
  const uint32_t * in = p->coeff;
  const uint32_t * end = in + 256;
  do {
    uint8_t * out;
    uint32_t z0;
    uint32_t z1;
    uint32_t z2;
    if (!WPACKET_allocate_bytes(pkt, 9, &out))
      return 0;
    if (out == ((void *)0))
      return 0;
    z0 = mod_sub(range, *in++);
    z0 |= (z1 = mod_sub(range, *in++)) << 18;
    z1 = (z1 >> 14) | (mod_sub(range, *in++) << 4);
    z1 |= (z2 = mod_sub(range, *in++)) << 22;
    out = OPENSSL_store_u32_le(out, z0);
    out = OPENSSL_store_u32_le(out, z1);
    *out = z2 >> 10;
  } while (in < end);
  return 1;
}

c_fn static int poly_decode_signed_two_to_power_17(POLY * p, PACKET * pkt) {
  uint32_t * out = p->coeff;
  const uint32_t * end = out + 256;
  const uint8_t * in;
  static const uint32_t range = 1U << 17;
  static const uint32_t mask_18_bits = (1U << 18) - 1;
  do {
    uint32_t a1;
    uint32_t a2;
    uint32_t a3;
    if (!PACKET_get_bytes(pkt, &in, 9))
      return 0;
    in = OPENSSL_load_u32_le(&a1, in);
    in = OPENSSL_load_u32_le(&a2, in);
    a3 = (uint32_t)*in;
    *out++ = mod_sub(range, a1 & mask_18_bits);
    *out++ = mod_sub(range, (a1 >> 18) | ((a2 & 15) << 14));
    *out++ = mod_sub(range, (a2 >> 4) & mask_18_bits);
    *out++ = mod_sub(range, (a2 >> 22) | (a3 << 10));
  } while (out < end);
  return 1;
}

c_fn int ossl_ml_dsa_pk_encode(ML_DSA_KEY * key) {
  int ret = 0;
  size_t i;
  size_t written = 0;
  const POLY * t1 = key->t1.poly;
  size_t t1_len = key->t1.num_poly;
  size_t enc_len = key->params->pk_len;
  uint8_t * enc = CRYPTO_malloc(enc_len, "crypto/ml_dsa/ml_dsa_encoders.c", 633);
  WPACKET pkt;
  if (enc == ((void *)0))
    return 0;
  if (!WPACKET_init_static_len(&pkt, enc, enc_len, 0) || !WPACKET_memcpy(&pkt, key->rho, (sizeof((key->rho)))))
    goto err;
  for (i = 0; i < t1_len; i++)
    if (!poly_encode_10_bits(t1 + i, &pkt))
      goto err;
  if (!WPACKET_get_total_written(&pkt, &written) || written != enc_len)
    goto err;
  CRYPTO_free(key->pub_encoding, "crypto/ml_dsa/ml_dsa_encoders.c", 648);
  key->pub_encoding = enc;
  ret = 1;
  err:
  WPACKET_finish(&pkt);
  if (ret == 0)
    CRYPTO_free(enc, "crypto/ml_dsa/ml_dsa_encoders.c", 654);
  return ret;
}

c_fn int ossl_ml_dsa_pk_decode(ML_DSA_KEY * key, const uint8_t * in, size_t in_len) {
  int ret = 0;
  size_t i;
  PACKET pkt;
  EVP_MD_CTX * ctx;
  if (key->priv_encoding != ((void *)0) || key->pub_encoding != ((void *)0))
    return 0;
  if (in_len != key->params->pk_len)
    return 0;
  if (!ossl_ml_dsa_key_pub_alloc(key))
    return 0;
  ctx = EVP_MD_CTX_new();
  if (ctx == ((void *)0))
    goto err;
  if (!PACKET_buf_init(&pkt, in, in_len) || !PACKET_copy_bytes(&pkt, key->rho, (sizeof((key->rho)))))
    goto err;
  for (i = 0; i < key->t1.num_poly; i++)
    if (!poly_decode_10_bits(key->t1.poly + i, &pkt))
      goto err;
  if (!shake_xof(ctx, key->shake256_md, in, in_len, key->tr, (sizeof((key->tr)))))
    goto err;
  key->pub_encoding = CRYPTO_memdup((in), in_len, "crypto/ml_dsa/ml_dsa_encoders.c", 696);
  ret = (key->pub_encoding != ((void *)0));
  err:
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_fn int ossl_ml_dsa_sk_encode(ML_DSA_KEY * key) {
  int ret = 0;
  const ML_DSA_PARAMS * params = key->params;
  size_t i;
  size_t written = 0;
  size_t k = params->k;
  size_t l = params->l;
  ENCODE_FN * encode_fn;
  size_t enc_len = params->sk_len;
  const POLY * t0 = key->t0.poly;
  WPACKET pkt;
  uint8_t * enc = CRYPTO_secure_malloc(enc_len, "crypto/ml_dsa/ml_dsa_encoders.c", 720);
  if (enc == ((void *)0))
    return 0;
  if (params->eta == 4)
    encode_fn = poly_encode_signed_4;
  else
    encode_fn = poly_encode_signed_2;
  if (!WPACKET_init_static_len(&pkt, enc, enc_len, 0) || !WPACKET_memcpy(&pkt, key->rho, (sizeof((key->rho)))) || !WPACKET_memcpy(&pkt, key->K, (sizeof((key->K)))) || !WPACKET_memcpy(&pkt, key->tr, (sizeof((key->tr)))))
    goto err;
  for (i = 0; i < l; ++i)
    if (!encode_fn(key->s1.poly + i, &pkt))
      goto err;
  for (i = 0; i < k; ++i)
    if (!encode_fn(key->s2.poly + i, &pkt))
      goto err;
  for (i = 0; i < k; ++i)
    if (!poly_encode_signed_two_to_power_12(t0++, &pkt))
      goto err;
  if (!WPACKET_get_total_written(&pkt, &written) || written != enc_len)
    goto err;
  CRYPTO_secure_clear_free(key->priv_encoding, enc_len, "crypto/ml_dsa/ml_dsa_encoders.c", 748);
  key->priv_encoding = enc;
  ret = 1;
  err:
  WPACKET_finish(&pkt);
  if (ret == 0)
    CRYPTO_secure_clear_free(enc, enc_len, "crypto/ml_dsa/ml_dsa_encoders.c", 754);
  return ret;
}

c_fn int ossl_ml_dsa_sk_decode(ML_DSA_KEY * key, const uint8_t * in, size_t in_len) {
  DECODE_FN * decode_fn;
  const ML_DSA_PARAMS * params = key->params;
  size_t i;
  size_t k = params->k;
  size_t l = params->l;
  uint8_t input_tr[64];
  PACKET pkt;
  CRYPTO_secure_clear_free(key->seed, 32, "crypto/ml_dsa/ml_dsa_encoders.c", 777);
  key->seed = ((void *)0);
  if ((key->priv_encoding != ((void *)0) && key->priv_encoding != in) || key->pub_encoding != ((void *)0))
    return 0;
  if (in_len != key->params->sk_len)
    return 0;
  if (!ossl_ml_dsa_key_priv_alloc(key))
    return 0;
  if (params->eta == 4)
    decode_fn = poly_decode_signed_4;
  else
    decode_fn = poly_decode_signed_2;
  if (!PACKET_buf_init(&pkt, in, in_len) || !PACKET_copy_bytes(&pkt, key->rho, (sizeof((key->rho)))) || !PACKET_copy_bytes(&pkt, key->K, (sizeof((key->K)))) || !PACKET_copy_bytes(&pkt, input_tr, (sizeof((input_tr)))))
    return 0;
  for (i = 0; i < l; ++i)
    if (!decode_fn(key->s1.poly + i, &pkt))
      goto err;
  for (i = 0; i < k; ++i)
    if (!decode_fn(key->s2.poly + i, &pkt))
      goto err;
  for (i = 0; i < k; ++i)
    if (!poly_decode_signed_two_to_power_12(key->t0.poly + i, &pkt))
      goto err;
  if (PACKET_remaining(&pkt) != 0)
    goto err;
  if (key->priv_encoding == ((void *)0)) {
    key->priv_encoding = CRYPTO_secure_malloc(in_len, "crypto/ml_dsa/ml_dsa_encoders.c", 813);
    if (key->priv_encoding == ((void *)0))
      goto err;
    memcpy(key->priv_encoding, in, in_len);
  }
  if (!ossl_ml_dsa_key_public_from_private(key) || memcmp(input_tr, key->tr, (sizeof((input_tr)))) != 0) {
    (ERR_new(), ERR_set_debug("crypto/ml_dsa/ml_dsa_encoders.c", 824, __func__), ERR_set_error)(57, 158, "%s private key does not match its pubkey part", key->params->alg);
    ossl_ml_dsa_key_reset(key);
    goto err;
  }
  return 1;
  err:
  return 0;
}

c_fn static int hint_bits_encode(const VECTOR * hint, WPACKET * pkt, uint32_t omega) {
  int i;
  int j;
  int k = (int)hint->num_poly;
  size_t coeff_index = 0;
  POLY * p = hint->poly;
  uint8_t * data;
  if (!WPACKET_allocate_bytes(pkt, omega + k, &data))
    return 0;
  memset(data, 0, omega + k);
  for (i = 0; i < k; i++, p++) {
    for (j = 0; j < 256; j++)
      if (p->coeff[j] != 0)
        data[coeff_index++] = j;
    data[omega + i] = (uint8_t)coeff_index;
  }
  return 1;
}

c_fn static int hint_bits_decode(VECTOR * hint, PACKET * pkt, uint32_t omega) {
  size_t coeff_index = 0;
  size_t k = hint->num_poly;
  const uint8_t * in;
  const uint8_t * limits;
  POLY * p = hint->poly;
  POLY * end = p + k;
  if (!PACKET_get_bytes(pkt, &in, omega) || !PACKET_get_bytes(pkt, &limits, k))
    return 0;
  vector_zero(hint);
  do {
    const uint32_t limit = *limits++;
    int last = -1;
    if (limit < coeff_index || limit > omega)
      return 0;
    while (coeff_index < limit) {
      int byte = in[coeff_index++];
      if (last >= 0 && byte <= last)
        return 0;
      last = byte;
      p->coeff[byte] = 1;
    }
  } while (++p < end);
  for (; coeff_index < omega; coeff_index++)
    if (in[coeff_index] != 0)
      return 0;
  return 1;
}

c_fn int ossl_ml_dsa_sig_encode(const ML_DSA_SIG * sig, const ML_DSA_PARAMS * params, uint8_t * out) {
  int ret = 0;
  size_t i;
  ENCODE_FN * encode_fn;
  WPACKET pkt;
  if (out == ((void *)0))
    return 0;
  if (params->gamma1 == (1 << 19))
    encode_fn = poly_encode_signed_two_to_power_19;
  else
    encode_fn = poly_encode_signed_two_to_power_17;
  if (!WPACKET_init_static_len(&pkt, out, params->sig_len, 0) || !WPACKET_memcpy(&pkt, sig->c_tilde, sig->c_tilde_len))
    goto err;
  for (i = 0; i < sig->z.num_poly; ++i)
    if (!encode_fn(sig->z.poly + i, &pkt))
      goto err;
  if (!hint_bits_encode(&sig->hint, &pkt, params->omega))
    goto err;
  ret = 1;
  err:
  WPACKET_finish(&pkt);
  if (ret == 0)
    OPENSSL_cleanse(out, params->sig_len);
  return ret;
}

c_fn int ossl_ml_dsa_sig_decode(ML_DSA_SIG * sig, const uint8_t * in, size_t in_len, const ML_DSA_PARAMS * params) {
  int ret = 0;
  size_t i;
  DECODE_FN * decode_fn;
  PACKET pkt;
  if (params->gamma1 == (1 << 19))
    decode_fn = poly_decode_signed_two_to_power_19;
  else
    decode_fn = poly_decode_signed_two_to_power_17;
  if (!PACKET_buf_init(&pkt, in, in_len) || !PACKET_copy_bytes(&pkt, sig->c_tilde, sig->c_tilde_len))
    goto err;
  for (i = 0; i < sig->z.num_poly; ++i)
    if (!decode_fn(sig->z.poly + i, &pkt))
      goto err;
  if (!hint_bits_decode(&sig->hint, &pkt, params->omega) || PACKET_remaining(&pkt) != 0)
    goto err;
  ret = 1;
  err:
  return ret;
}

c_fn int ossl_ml_dsa_poly_decode_expand_mask(POLY * out, const uint8_t * in, size_t in_len, uint32_t gamma1) {
  PACKET pkt;
  if (!PACKET_buf_init(&pkt, in, in_len))
    return 0;
  if (gamma1 == (1 << 19))
    return poly_decode_signed_two_to_power_19(out, &pkt);
  else
    return poly_decode_signed_two_to_power_17(out, &pkt);
}

c_fn int ossl_ml_dsa_w1_encode(const VECTOR * w1, uint32_t gamma2, uint8_t * out, size_t out_len) {
  WPACKET pkt;
  ENCODE_FN * encode_fn;
  int ret = 0;
  size_t i;
  if (!WPACKET_init_static_len(&pkt, out, out_len, 0))
    return 0;
  if (gamma2 == ((8380417 - 1) / 32))
    encode_fn = poly_encode_4_bits;
  else
    encode_fn = poly_encode_6_bits;
  for (i = 0; i < w1->num_poly; ++i)
    if (!encode_fn(w1->poly + i, &pkt))
      goto err;
  ret = 1;
  err:
  WPACKET_finish(&pkt);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoMlDsa.MlDsaEncoders
