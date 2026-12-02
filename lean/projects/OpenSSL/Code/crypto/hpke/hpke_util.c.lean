import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoHpke.HpkeUtil

open C99

c_tu_begin sourceTU "crypto/hpke/hpke_util.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_info;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_mode;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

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

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_KDF_CTX_set_params(EVP_KDF_CTX * ctx, const OSSL_PARAM * params);

c_proto size_t OPENSSL_strnlen(const char * str, size_t maxlen);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  uint16_t kem_id;
  uint16_t kdf_id;
  uint16_t aead_id;
} OSSL_HPKE_SUITE;

c_proto uint32_t ossl_rand_uniform_uint32(OSSL_LIB_CTX * ctx, uint32_t upper, int * err);

c_typedef struct {
  uint16_t kem_id;
  const char * keytype;
  const char * groupname;
  const char * mdname;
  size_t Nsecret;
  size_t Nenc;
  size_t Npk;
  size_t Nsk;
  uint8_t bitmask;
} OSSL_HPKE_KEM_INFO;

c_typedef struct {
  uint16_t kdf_id;
  const char * mdname;
  size_t Nh;
} OSSL_HPKE_KDF_INFO;

c_typedef struct {
  uint16_t aead_id;
  const char * name;
  size_t taglen;
  size_t Nk;
  size_t Nn;
} OSSL_HPKE_AEAD_INFO;

c_proto int ossl_hpke_kdf_extract(EVP_KDF_CTX * kctx, unsigned char * prk, size_t prklen, const unsigned char * salt, size_t saltlen, const unsigned char * ikm, size_t ikmlen);

c_proto int ossl_hpke_kdf_expand(EVP_KDF_CTX * kctx, unsigned char * okm, size_t okmlen, const unsigned char * prk, size_t prklen, const unsigned char * info, size_t infolen);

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

c_pp "__attribute__((unused))"
c_fn static inline void WPACKET_cleanup_int(WPACKET * pkt) {
  WPACKET_SUB * sub;
  WPACKET_SUB * parent;
  for (sub = pkt->subs; sub != ((void *)0); sub = parent) {
    parent = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  pkt->subs = ((void *)0);
}

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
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

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_typedef struct {
  uint16_t id;
  char * synonyms[4];
} synonymttab_t;

c_global static const char LABEL_HPKEV1[8] = "HPKE-v1";

c_global static const OSSL_HPKE_KEM_INFO hpke_kem_tab[5] = { {
    16, "EC", "P-256", "sha256", 32, 65, 65, 32,
    255
  }, {
    17, "EC", "P-384", "sha384", 48, 97, 97, 48,
    255
  }, {
    18, "EC", "P-521", "sha512", 64, 133, 133, 66,
    1
  }, {
    32, "X25519", ((void *)0), "sha256", 32, 32, 32, 32,
    0
  }, {
    33, "X448", ((void *)0), "sha512", 64, 56, 56, 56,
    0
  } };

c_global static const OSSL_HPKE_AEAD_INFO hpke_aead_tab[4] = { { 1, "aes-128-gcm", 16, 16, 12 }, { 2, "aes-256-gcm", 16, 32, 12 }, { 3, "chacha20-poly1305", 16, 32, 12 }, { 65535, ((void *)0), 0, 0, 0 } };

c_global static const OSSL_HPKE_KDF_INFO hpke_kdf_tab[3] = { { 1, "sha256", 32 }, { 2, "sha384", 48 }, { 3, "sha512", 64 } };

c_global static const synonymttab_t kemstrtab[5] = { { 16, { "P-256", "0x10", "0x10", "16" } }, { 17, { "P-384", "0x11", "0x11", "17" } }, { 18, { "P-521", "0x12", "0x12", "18" } }, { 32, { "X25519", "0x20", "0x20", "32" } }, { 33, { "X448", "0x21", "0x21", "33" } } };

c_global static const synonymttab_t kdfstrtab[3] = { { 1, { "hkdf-sha256", "0x1", "0x01", "1" } }, { 2, { "hkdf-sha384", "0x2", "0x02", "2" } }, { 3, { "hkdf-sha512", "0x3", "0x03", "3" } } };

c_global static const synonymttab_t aeadstrtab[4] = { { 1, { "aes-128-gcm", "0x1", "0x01", "1" } }, { 2, { "aes-256-gcm", "0x2", "0x02", "2" } }, { 3, { "chacha20-poly1305", "0x3", "0x03", "3" } }, { 65535, { "exporter", "ff", "0xff", "255" } } };

c_fn const OSSL_HPKE_KEM_INFO * ossl_HPKE_KEM_INFO_find_curve(const char * curve) {
  int i;
  int sz = ((sizeof((hpke_kem_tab))) / (sizeof(((hpke_kem_tab)[0]))));
  for (i = 0; i < sz; ++i) {
    const char * group = hpke_kem_tab[i].groupname;
    if (group == ((void *)0))
      group = hpke_kem_tab[i].keytype;
    if (OPENSSL_strcasecmp(curve, group) == 0)
      return &hpke_kem_tab[i];
  }
  (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 168, __func__), ERR_set_error)((57), (176), ((void *)0));
  return ((void *)0);
}

c_fn const OSSL_HPKE_KEM_INFO * ossl_HPKE_KEM_INFO_find_id(uint16_t kemid) {
  int i;
  int sz = ((sizeof((hpke_kem_tab))) / (sizeof(((hpke_kem_tab)[0]))));
  if (kemid == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 181, __func__), ERR_set_error)((57), (176), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i != sz; ++i) {
    if (hpke_kem_tab[i].kem_id == kemid)
      return &hpke_kem_tab[i];
  }
  (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 188, __func__), ERR_set_error)((57), (176), ((void *)0));
  return ((void *)0);
}

c_fn const OSSL_HPKE_KEM_INFO * ossl_HPKE_KEM_INFO_find_random(OSSL_LIB_CTX * ctx) {
  uint32_t rval = 0;
  int err = 0;
  uint32_t sz = ((sizeof((hpke_kem_tab))) / (sizeof(((hpke_kem_tab)[0]))));
  rval = ossl_rand_uniform_uint32(ctx, sz, &err);
  return (err == 1 ? ((void *)0) : &hpke_kem_tab[rval]);
}

c_fn const OSSL_HPKE_KDF_INFO * ossl_HPKE_KDF_INFO_find_id(uint16_t kdfid) {
  int i;
  int sz = ((sizeof((hpke_kdf_tab))) / (sizeof(((hpke_kdf_tab)[0]))));
  for (i = 0; i != sz; ++i) {
    if (hpke_kdf_tab[i].kdf_id == kdfid)
      return &hpke_kdf_tab[i];
  }
  (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 210, __func__), ERR_set_error)((57), (232), ((void *)0));
  return ((void *)0);
}

c_fn const OSSL_HPKE_KDF_INFO * ossl_HPKE_KDF_INFO_find_random(OSSL_LIB_CTX * ctx) {
  uint32_t rval = 0;
  int err = 0;
  uint32_t sz = ((sizeof((hpke_kdf_tab))) / (sizeof(((hpke_kdf_tab)[0]))));
  rval = ossl_rand_uniform_uint32(ctx, sz, &err);
  return (err == 1 ? ((void *)0) : &hpke_kdf_tab[rval]);
}

c_fn const OSSL_HPKE_AEAD_INFO * ossl_HPKE_AEAD_INFO_find_id(uint16_t aeadid) {
  int i;
  int sz = ((sizeof((hpke_aead_tab))) / (sizeof(((hpke_aead_tab)[0]))));
  for (i = 0; i != sz; ++i) {
    if (hpke_aead_tab[i].aead_id == aeadid)
      return &hpke_aead_tab[i];
  }
  (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 232, __func__), ERR_set_error)((57), (231), ((void *)0));
  return ((void *)0);
}

c_fn const OSSL_HPKE_AEAD_INFO * ossl_HPKE_AEAD_INFO_find_random(OSSL_LIB_CTX * ctx) {
  uint32_t rval = 0;
  int err = 0;
  uint32_t sz = ((sizeof((hpke_aead_tab))) / (sizeof(((hpke_aead_tab)[0])))) - 1;
  rval = ossl_rand_uniform_uint32(ctx, sz, &err);
  return (err == 1 ? ((void *)0) : &hpke_aead_tab[rval]);
}

c_fn static int kdf_derive(EVP_KDF_CTX * kctx, unsigned char * out, size_t outlen, int mode, const unsigned char * salt, size_t saltlen, const unsigned char * ikm, size_t ikmlen, const unsigned char * info, size_t infolen) {
  int ret;
  OSSL_PARAM params[5];
  OSSL_PARAM * p = params;
  *p++ = OSSL_PARAM_construct_int(OSSL_KDF_PARAM_mode, &mode);
  if (salt != ((void *)0))
    *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_salt, (char *)salt, saltlen);
  if (ikm != ((void *)0))
    *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_key, (char *)ikm, ikmlen);
  if (info != ((void *)0))
    *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_info, (char *)info, infolen);
  *p = OSSL_PARAM_construct_end();
  ret = EVP_KDF_derive(kctx, out, outlen, params) > 0;
  if (!ret)
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 269, __func__), ERR_set_error)((57), (164), ((void *)0));
  return ret;
}

c_fn int ossl_hpke_kdf_extract(EVP_KDF_CTX * kctx, unsigned char * prk, size_t prklen, const unsigned char * salt, size_t saltlen, const unsigned char * ikm, size_t ikmlen) {
  return kdf_derive(kctx, prk, prklen, 1, salt, saltlen, ikm, ikmlen, ((void *)0), 0);
}

c_fn int ossl_hpke_kdf_expand(EVP_KDF_CTX * kctx, unsigned char * okm, size_t okmlen, const unsigned char * prk, size_t prklen, const unsigned char * info, size_t infolen) {
  return kdf_derive(kctx, okm, okmlen, 2, ((void *)0), 0, prk, prklen, info, infolen);
}

c_fn int ossl_hpke_labeled_extract(EVP_KDF_CTX * kctx, unsigned char * prk, size_t prklen, const unsigned char * salt, size_t saltlen, const char * protocol_label, const unsigned char * suiteid, size_t suiteidlen, const char * label, const unsigned char * ikm, size_t ikmlen) {
  int ret = 0;
  size_t label_hpkev1len = 0;
  size_t protocol_labellen = 0;
  size_t labellen = 0;
  size_t labeled_ikmlen = 0;
  unsigned char * labeled_ikm = ((void *)0);
  WPACKET pkt;
  label_hpkev1len = strlen(LABEL_HPKEV1);
  protocol_labellen = strlen(protocol_label);
  labellen = strlen(label);
  labeled_ikmlen = label_hpkev1len + protocol_labellen + suiteidlen + labellen + ikmlen;
  labeled_ikm = CRYPTO_malloc(labeled_ikmlen, "crypto/hpke/hpke_util.c", 316);
  if (labeled_ikm == ((void *)0))
    return 0;
  if (!WPACKET_init_static_len(&pkt, labeled_ikm, labeled_ikmlen, 0) || !WPACKET_memcpy(&pkt, LABEL_HPKEV1, label_hpkev1len) || !WPACKET_memcpy(&pkt, protocol_label, protocol_labellen) || !WPACKET_memcpy(&pkt, suiteid, suiteidlen) || !WPACKET_memcpy(&pkt, label, labellen) || !WPACKET_memcpy(&pkt, ikm, ikmlen) || !WPACKET_get_total_written(&pkt, &labeled_ikmlen) || !WPACKET_finish(&pkt)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 329, __func__), ERR_set_error)((57), (106), ((void *)0));
    goto end;
  }
  ret = ossl_hpke_kdf_extract(kctx, prk, prklen, salt, saltlen, labeled_ikm, labeled_ikmlen);
  end:
  WPACKET_cleanup(&pkt);
  OPENSSL_cleanse(labeled_ikm, labeled_ikmlen);
  CRYPTO_free(labeled_ikm, "crypto/hpke/hpke_util.c", 338);
  return ret;
}

c_fn int ossl_hpke_labeled_expand(EVP_KDF_CTX * kctx, unsigned char * okm, size_t okmlen, const unsigned char * prk, size_t prklen, const char * protocol_label, const unsigned char * suiteid, size_t suiteidlen, const char * label, const unsigned char * info, size_t infolen) {
  int ret = 0;
  size_t label_hpkev1len = 0;
  size_t protocol_labellen = 0;
  size_t labellen = 0;
  size_t labeled_infolen = 0;
  unsigned char * labeled_info = ((void *)0);
  WPACKET pkt;
  label_hpkev1len = strlen(LABEL_HPKEV1);
  protocol_labellen = strlen(protocol_label);
  labellen = strlen(label);
  labeled_infolen = 2 + okmlen + prklen + label_hpkev1len + protocol_labellen + suiteidlen + labellen + infolen;
  labeled_info = CRYPTO_malloc(labeled_infolen, "crypto/hpke/hpke_util.c", 366);
  if (labeled_info == ((void *)0))
    return 0;
  if (!WPACKET_init_static_len(&pkt, labeled_info, labeled_infolen, 0) || !WPACKET_put_bytes__((&pkt), (okmlen), 2) || !WPACKET_memcpy(&pkt, LABEL_HPKEV1, label_hpkev1len) || !WPACKET_memcpy(&pkt, protocol_label, protocol_labellen) || !WPACKET_memcpy(&pkt, suiteid, suiteidlen) || !WPACKET_memcpy(&pkt, label, labellen) || !WPACKET_memcpy(&pkt, info, infolen) || !WPACKET_get_total_written(&pkt, &labeled_infolen) || !WPACKET_finish(&pkt)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 380, __func__), ERR_set_error)((57), (106), ((void *)0));
    goto end;
  }
  ret = ossl_hpke_kdf_expand(kctx, okm, okmlen, prk, prklen, labeled_info, labeled_infolen);
  end:
  WPACKET_cleanup(&pkt);
  CRYPTO_free(labeled_info, "crypto/hpke/hpke_util.c", 388);
  return ret;
}

c_fn EVP_KDF_CTX * ossl_kdf_ctx_create(const char * kdfname, const char * mdname, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_KDF * kdf;
  EVP_KDF_CTX * kctx = ((void *)0);
  kdf = EVP_KDF_fetch(libctx, kdfname, propq);
  if (kdf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 401, __func__), ERR_set_error)((15), ((269 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  kctx = EVP_KDF_CTX_new(kdf);
  EVP_KDF_free(kdf);
  if (kctx != ((void *)0) && mdname != ((void *)0)) {
    OSSL_PARAM params[3];
    OSSL_PARAM * p = params;
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_digest, (char *)mdname, 0);
    if (propq != ((void *)0))
      *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_properties, (char *)propq, 0);
    *p = OSSL_PARAM_construct_end();
    if (EVP_KDF_CTX_set_params(kctx, params) <= 0) {
      EVP_KDF_CTX_free(kctx);
      return ((void *)0);
    }
  }
  return kctx;
}

c_fn static uint16_t synonyms_name2id(const char * st, const synonymttab_t * synp, size_t arrsize) {
  size_t i;
  size_t j;
  for (i = 0; i < arrsize; ++i) {
    for (j = 0; j < ((sizeof((synp[i].synonyms))) / (sizeof(((synp[i].synonyms)[0])))); ++j) {
      if (OPENSSL_strcasecmp(st, synp[i].synonyms[j]) == 0)
        return synp[i].id;
    }
  }
  return 0;
}

c_fn int ossl_hpke_str2suite(const char * suitestr, OSSL_HPKE_SUITE * suite) {
  uint16_t kem = 0;
  uint16_t kdf = 0;
  uint16_t aead = 0;
  char * st = ((void *)0);
  char * instrcp = ((void *)0);
  size_t inplen;
  int labels = 0;
  int result = 0;
  int delim_count = 0;
  if (suitestr == ((void *)0) || suitestr[0] == 0 || suite == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 459, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  inplen = OPENSSL_strnlen(suitestr, 38);
  if (inplen >= 38) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke_util.c", 464, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (suitestr[inplen - 1] == ',')
    return 0;
  for (st = (char *)suitestr; *st != '\x00'; st++) {
    if (*st == ',')
      delim_count++;
  }
  if (delim_count != 2)
    return 0;
  instrcp = CRYPTO_memdup((suitestr), inplen + 1, "crypto/hpke/hpke_util.c", 483);
  if (instrcp == ((void *)0))
    goto fail;
  st = instrcp;
  while (st != ((void *)0) && labels < 3) {
    char * cp = strchr(st, ',');
    if (cp != ((void *)0))
      *cp = '\x00';
    if (labels == 0 && (kem = synonyms_name2id(st, kemstrtab, ((sizeof((kemstrtab))) / (sizeof(((kemstrtab)[0])))))) == 0)
      goto fail;
    else
      if (labels == 1 && (kdf = synonyms_name2id(st, kdfstrtab, ((sizeof((kdfstrtab))) / (sizeof(((kdfstrtab)[0])))))) == 0)
        goto fail;
      else
        if (labels == 2 && (aead = synonyms_name2id(st, aeadstrtab, ((sizeof((aeadstrtab))) / (sizeof(((aeadstrtab)[0])))))) == 0)
          goto fail;
    if (cp == ((void *)0))
      st = ((void *)0);
    else
      st = cp + 1;
    ++labels;
  }
  if (st != ((void *)0) || labels != 3)
    goto fail;
  suite->kem_id = kem;
  suite->kdf_id = kdf;
  suite->aead_id = aead;
  result = 1;
  fail:
  CRYPTO_free(instrcp, "crypto/hpke/hpke_util.c", 528);
  return result;
}

c_tu_end sourceTU

end OpenSSL.CryptoHpke.HpkeUtil
