import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.MlKemKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/ml_kem_kmgmt.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_proto int OSSL_PARAM_get_octet_string_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_typedef void (*OSSL_FUNC)(void);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_settable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_fn(int);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_global extern const char *const OSSL_PKEY_PARAM_bits;

c_global extern const char *const OSSL_PKEY_PARAM_cms_kemri_kdf_algorithm;

c_global extern const char *const OSSL_PKEY_PARAM_cms_ri_type;

c_global extern const char *const OSSL_PKEY_PARAM_encoded_public_key;

c_global extern const char *const OSSL_PKEY_PARAM_max_size;

c_global extern const char *const OSSL_PKEY_PARAM_ml_kem_import_pct_type;

c_global extern const char *const OSSL_PKEY_PARAM_ml_kem_prefer_seed;

c_global extern const char *const OSSL_PKEY_PARAM_ml_kem_retain_seed;

c_global extern const char *const OSSL_PKEY_PARAM_ml_kem_seed;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_properties;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_global extern const char *const OSSL_PKEY_PARAM_security_bits;

c_global extern const char *const OSSL_PKEY_PARAM_security_category;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_struct ossl_ml_kem_scalar_st {
  uint16_t c[256];
};

c_typedef struct {
  const char * algorithm_name;
  size_t prvkey_bytes;
  size_t prvalloc;
  size_t pubkey_bytes;
  size_t puballoc;
  size_t ctext_bytes;
  size_t vector_bytes;
  size_t u_vector_bytes;
  int evp_type;
  int bits;
  int rank;
  int du;
  int dv;
  int secbits;
  int security_category;
} ML_KEM_VINFO;

c_struct ossl_ml_kem_key_st {
  const ML_KEM_VINFO * vinfo;
  OSSL_LIB_CTX * libctx;
  EVP_MD * shake128_md;
  EVP_MD * shake256_md;
  EVP_MD * sha3_256_md;
  EVP_MD * sha3_512_md;
  uint8_t * rho;
  uint8_t * pkhash;
  struct ossl_ml_kem_scalar_st * t;
  struct ossl_ml_kem_scalar_st * m;
  struct ossl_ml_kem_scalar_st * s;
  uint8_t * z;
  uint8_t * d;
  int prov_flags;
  uint8_t rho_pkhash[64];
  uint8_t * seedbuf;
  uint8_t * encoded_dk;
};

c_typedef struct ossl_ml_kem_key_st ML_KEM_KEY;

c_proto ML_KEM_KEY * ossl_ml_kem_key_new(OSSL_LIB_CTX * libctx, const char * properties, int evp_type);

c_proto void ossl_ml_kem_key_reset(ML_KEM_KEY * key);

c_proto void ossl_ml_kem_key_free(ML_KEM_KEY * key);

c_proto ML_KEM_KEY * ossl_ml_kem_key_dup(const ML_KEM_KEY * key, int selection);

c_proto int ossl_ml_kem_key_fetch_digest(ML_KEM_KEY * key, const char * propq);

c_proto int ossl_ml_kem_parse_public_key(const uint8_t * in, size_t len, ML_KEM_KEY * key);

c_proto int ossl_ml_kem_parse_private_key(const uint8_t * in, size_t len, ML_KEM_KEY * key);

c_proto ML_KEM_KEY * ossl_ml_kem_set_seed(const uint8_t * seed, size_t seedlen, ML_KEM_KEY * key);

c_proto int ossl_ml_kem_genkey(uint8_t * pubenc, size_t publen, ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encode_public_key(uint8_t * out, size_t len, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encode_private_key(uint8_t * out, size_t len, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encode_seed(uint8_t * out, size_t len, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encap_seed(uint8_t * ctext, size_t clen, uint8_t * shared_secret, size_t slen, const uint8_t * entropy, size_t elen, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_encap_rand(uint8_t * ctext, size_t clen, uint8_t * shared_secret, size_t slen, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_decap(uint8_t * shared_secret, size_t slen, const uint8_t * ctext, size_t clen, const ML_KEM_KEY * key);

c_proto int ossl_ml_kem_pubkey_cmp(const ML_KEM_KEY * key1, const ML_KEM_KEY * key2);

c_proto int ossl_param_build_set_octet_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const unsigned char * data, size_t data_len);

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
c_fn static inline int WPACKET_init_der_int(WPACKET * pkt, unsigned char * buf, size_t len) {
  if (!__builtin_expect(!!((buf != ((void *)0) && len > 0) != 0), 1))
    return 0;
  pkt->staticbuf = buf;
  pkt->buf = ((void *)0);
  pkt->maxsize = len;
  pkt->endfirst = 1;
  return wpacket_intern_init_len(pkt, 0);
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

c_fn static inline int WPACKET_init_der(WPACKET * pkt, unsigned char * buf, size_t len) {
  return WPACKET_init_der_int(pkt, buf, len);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline unsigned char * WPACKET_get_curr(WPACKET * pkt) {
  return WPACKET_get_curr_int(pkt);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_proto int ossl_DER_w_precompiled(WPACKET * pkt, int tag, const unsigned char * precompiled, size_t precompiled_n);

c_proto int ossl_DER_w_begin_sequence(WPACKET * pkt, int tag);

c_proto int ossl_DER_w_end_sequence(WPACKET * pkt, int tag);

c_global extern const unsigned char ossl_der_oid_id_alg_hkdf_with_sha256[13];

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto const char * ossl_prov_ctx_get_param(PROV_CTX * ctx, const char * name, const char * defval);

c_proto int ossl_prov_ctx_get_bool_param(PROV_CTX * ctx, const char * name, int defval);

c_proto ML_KEM_KEY * ossl_prov_ml_kem_new(PROV_CTX * provctx, const char * propq, int evp_type);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_kem_import_params_list[5] = { { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_kem_import_params_st {
  OSSL_PARAM * privkey;
  OSSL_PARAM * propq;
  OSSL_PARAM * pubkey;
  OSSL_PARAM * seed;
};

c_pp "__attribute__((unused))"
c_fn static int ml_kem_import_params_decoder(const OSSL_PARAM * p, struct ml_kem_import_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ml_kem_seed ? 953 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_properties ? 1599 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : -1) {
        default:
          break;
        case 953:
          goto ossl_pkey_param_ml_kem_seed;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 1599:
          goto ossl_pkey_param_properties;
        case 4055:
          goto ossl_pkey_param_pub_key;
        }
      switch (s[0]) {
      default:
        break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'i':
            if (__builtin_expect(!!(strcmp("v", s + 3) == 0), 1)) {
              ossl_pkey_param_priv_key:
              if (__builtin_expect(!!(r->privkey != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 82, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->privkey = (OSSL_PARAM *)p;
            }
          break;
          case 'o':
            if (__builtin_expect(!!(strcmp("perties", s + 3) == 0), 1)) {
              ossl_pkey_param_properties:
              if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 94, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->propq = (OSSL_PARAM *)p;
            }
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pubkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 107, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pubkey = (OSSL_PARAM *)p;
          }
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ml_kem_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 120, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_kem_export_params_list[4] = { { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_kem_get_params_list[11] = {
  { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("ri-type")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("kemri-kdf-alg")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct ml_kem_get_params_st {
  OSSL_PARAM * bits;
  OSSL_PARAM * encpubkey;
  OSSL_PARAM * kemri_kdf_alg;
  OSSL_PARAM * maxsize;
  OSSL_PARAM * privkey;
  OSSL_PARAM * pubkey;
  OSSL_PARAM * ri_type;
  OSSL_PARAM * secbits;
  OSSL_PARAM * seccat;
  OSSL_PARAM * seed;
};

c_pp "__attribute__((unused))"
c_fn static int ml_kem_get_params_decoder(const OSSL_PARAM * p, struct ml_kem_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_cms_kemri_kdf_algorithm ? 2299 : s == OSSL_PKEY_PARAM_cms_ri_type ? 3762 : s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_ml_kem_seed ? 953 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 2299:
          goto ossl_pkey_param_cms_kemri_kdf_algorithm;
        case 3762:
          goto ossl_pkey_param_cms_ri_type;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
        case 3645:
          goto ossl_pkey_param_max_size;
        case 953:
          goto ossl_pkey_param_ml_kem_seed;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
        case 2439:
          goto ossl_pkey_param_security_bits;
        case 1110:
          goto ossl_pkey_param_security_category;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("its", s + 1) == 0), 1)) {
          ossl_pkey_param_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 307, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoded-pub-key", s + 1) == 0), 1)) {
          ossl_pkey_param_encoded_public_key:
          if (__builtin_expect(!!(r->encpubkey != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 319, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encpubkey = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("emri-kdf-alg", s + 1) == 0), 1)) {
          ossl_pkey_param_cms_kemri_kdf_algorithm:
          if (__builtin_expect(!!(r->kemri_kdf_alg != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 331, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->kemri_kdf_alg = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax-size", s + 1) == 0), 1)) {
          ossl_pkey_param_max_size:
          if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 343, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->maxsize = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->privkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 359, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->privkey = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pubkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 371, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pubkey = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'r':
        if (__builtin_expect(!!(strcmp("i-type", s + 1) == 0), 1)) {
          ossl_pkey_param_cms_ri_type:
          if (__builtin_expect(!!(r->ri_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 384, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ri_type = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'r':
                switch (s[5]) {
                default:
                  break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 't':
                    switch (s[7]) {
                    default:
                      break;
                    case 'y':
                      switch (s[8]) {
                      default:
                        break;
                      case '-':
                        switch (s[9]) {
                        default:
                          break;
                        case 'b':
                          if (__builtin_expect(!!(strcmp("its", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_bits:
                            if (__builtin_expect(!!(r->secbits != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 432, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 444, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->seccat = (OSSL_PARAM *)p;
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          break;
          case 'e':
            if (__builtin_expect(!!(strcmp("d", s + 3) == 0), 1)) {
              ossl_pkey_param_ml_kem_seed:
              if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 463, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->seed = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_kem_set_params_list[2] = { { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_kem_set_params_st {
  OSSL_PARAM * pub;
};

c_pp "__attribute__((unused))"
c_fn static int ml_kem_set_params_decoder(const OSSL_PARAM * p, struct ml_kem_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : -1) {
        default:
          break;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
        }
      if (__builtin_expect(!!(strcmp("encoded-pub-key", s + 0) == 0), 1)) {
        ossl_pkey_param_encoded_public_key:
        if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 513, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->pub = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_kem_gen_set_params_list[3] = { { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_kem_gen_set_params_st {
  OSSL_PARAM * propq;
  OSSL_PARAM * seed;
};

c_pp "__attribute__((unused))"
c_fn static int ml_kem_gen_set_params_decoder(const OSSL_PARAM * p, struct ml_kem_gen_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ml_kem_seed ? 953 : s == OSSL_PKEY_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 953:
          goto ossl_pkey_param_ml_kem_seed;
        case 1599:
          goto ossl_pkey_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_pkey_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 569, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ml_kem_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ml_kem_kmgmt.inc", 581, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * ml_kem_512_new(void * arg0);

c_proto static void * ml_kem_768_new(void * arg0);

c_proto static void * ml_kem_1024_new(void * arg0);

c_proto static void ml_kem_free_key(void * arg0);

c_proto static void * ml_kem_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void * ml_kem_512_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void * ml_kem_768_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void * ml_kem_1024_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_gen_cleanup(void * arg0);

c_proto static int ml_kem_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ml_kem_gen_settable_params(void * arg0, void * arg1);

c_proto static void * ml_kem_load(const void * arg0, size_t arg1);

c_proto static int ml_kem_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ml_kem_gettable_params(void * arg0);

c_proto static int ml_kem_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ml_kem_settable_params(void * arg0);

c_proto static int ml_kem_has(const void * arg0, int arg1);

c_proto static int ml_kem_match(const void * arg0, const void * arg1, int arg2);

c_proto static int ml_kem_validate(const void * arg0, int arg1, int arg2);

c_proto static int ml_kem_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int ml_kem_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static const OSSL_PARAM * ml_kem_import_types(int arg0);

c_proto static const OSSL_PARAM * ml_kem_export_types(int arg0);

c_proto static void * ml_kem_dup(const void * arg0, int arg1);

c_global static const int minimal_selection = 4 | 1;

c_struct ml_kem_gen_ctx_st {
  PROV_CTX * provctx;
  char * propq;
  int selection;
  int evp_type;
  uint8_t seedbuf[64];
  uint8_t * seed;
};

c_typedef struct ml_kem_gen_ctx_st PROV_ML_KEM_GEN_CTX;

c_fn static int ml_kem_pairwise_test(const ML_KEM_KEY * key, int key_flags) {
  unsigned char entropy[32];
  unsigned char secret[32];
  unsigned char out[32];
  unsigned char * ctext = ((void *)0);
  const ML_KEM_VINFO * v = ((key)->vinfo);
  int operation_result = 0;
  int ret = 0;
  if (!((key)->s != ((void *)0)) || !((key)->t != ((void *)0)) || (key_flags & ((1 << 0) | (1 << 1))) == 0)
    return 1;
  ctext = CRYPTO_malloc(v->ctext_bytes, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 116);
  if (ctext == ((void *)0))
    goto err;
  memset(out, 0, (sizeof((out))));
  if (key_flags & (1 << 0)) {
    operation_result = ossl_ml_kem_encap_rand(ctext, v->ctext_bytes, secret, (sizeof((secret))), key);
  } else {
    memset(entropy, 85, (sizeof((entropy))));
    operation_result = ossl_ml_kem_encap_seed(ctext, v->ctext_bytes, secret, (sizeof((secret))), entropy, (sizeof((entropy))), key);
  }
  if (operation_result != 1)
    goto err;
  operation_result = ossl_ml_kem_decap(out, (sizeof((out))), ctext, v->ctext_bytes, key);
  if (operation_result != 1 || memcmp(out, secret, (sizeof((out)))) != 0)
    goto err;
  ret = 1;
  err:
  if (ret == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 151, __func__), ERR_set_error)(57, 158, "public part of %s private key fails to match private", v->algorithm_name);
  }
  OPENSSL_cleanse((void *)entropy, (sizeof((entropy))));
  OPENSSL_cleanse((void *)secret, (sizeof((secret))));
  OPENSSL_cleanse((void *)out, (sizeof((out))));
  CRYPTO_clear_free(ctext, v->ctext_bytes, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 159);
  return ret;
}

c_fn ML_KEM_KEY * ossl_prov_ml_kem_new(PROV_CTX * ctx, const char * propq, int evp_type) {
  ML_KEM_KEY * key;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((key = ossl_ml_kem_key_new(ossl_prov_ctx_get0_libctx((ctx)), propq, evp_type)) != ((void *)0)) {
    const char * pct_type = ossl_prov_ctx_get_param(ctx, OSSL_PKEY_PARAM_ml_kem_import_pct_type, "random");
    if (ossl_prov_ctx_get_bool_param(ctx, OSSL_PKEY_PARAM_ml_kem_retain_seed, 1))
      key->prov_flags |= (1 << 3);
    else
      key->prov_flags &= ~(1 << 3);
    if (ossl_prov_ctx_get_bool_param(ctx, OSSL_PKEY_PARAM_ml_kem_prefer_seed, 1))
      key->prov_flags |= (1 << 2);
    else
      key->prov_flags &= ~(1 << 2);
    if (OPENSSL_strcasecmp(pct_type, "random") == 0)
      key->prov_flags |= (1 << 0);
    else
      if (OPENSSL_strcasecmp(pct_type, "fixed") == 0)
        key->prov_flags |= (1 << 1);
      else
        key->prov_flags &= ~((1 << 0) | (1 << 1));
  }
  return key;
}

c_fn static int ml_kem_has(const void * vkey, int selection) {
  const ML_KEM_KEY * key = vkey;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  switch (selection & (1 | 2)) {
  case 0:
    return 1;
  case 2:
    return ((key)->t != ((void *)0));
  default:
    return ((key)->s != ((void *)0));
  }
}

c_fn static int ml_kem_match(const void * vkey1, const void * vkey2, int selection) {
  const ML_KEM_KEY * key1 = vkey1;
  const ML_KEM_KEY * key2 = vkey2;
  if (!ossl_prov_is_running())
    return 0;
  if (!(selection & (1 | 2)))
    return 1;
  return ossl_ml_kem_pubkey_cmp(key1, key2);
}

c_fn static int ml_kem_validate(const void * vkey, int selection, int check_type) {
  const ML_KEM_KEY * key = vkey;
  if (!ml_kem_has(key, selection))
    return 0;
  if ((selection & (1 | 2)) == (1 | 2))
    return ml_kem_pairwise_test(key, (1 << 0));
  return 1;
}

c_fn static int ml_kem_export(void * vkey, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  ML_KEM_KEY * key = vkey;
  OSSL_PARAM_BLD * tmpl = ((void *)0);
  OSSL_PARAM * params = ((void *)0);
  const ML_KEM_VINFO * v;
  uint8_t * pubenc = ((void *)0);
  uint8_t * prvenc = ((void *)0);
  uint8_t * seedenc = ((void *)0);
  size_t prvlen = 0;
  size_t seedlen = 0;
  int ret = 0;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if ((selection & (1 | 2)) == 0)
    return 0;
  v = ((key)->vinfo);
  if (!((key)->t != ((void *)0))) {
    if ((selection & 1) == 0 || !((key)->encoded_dk != ((void *)0) || ((key)->s == ((void *)0) && (key)->d != ((void *)0)))) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 273, __func__), ERR_set_error)((57), (128), ((void *)0));
      return 0;
    }
  } else
    if ((selection & 2) != 0) {
      pubenc = CRYPTO_malloc(v->pubkey_bytes, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 277);
      if (pubenc == ((void *)0) || !ossl_ml_kem_encode_public_key(pubenc, v->pubkey_bytes, key))
        goto err;
    }
  if ((selection & 1) != 0) {
    if (((key)->d != ((void *)0))) {
      seedlen = (32 * 2);
      if ((seedenc = CRYPTO_secure_zalloc(seedlen, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 291)) == ((void *)0) || !ossl_ml_kem_encode_seed(seedenc, seedlen, key))
        goto err;
    }
    if (((key)->s != ((void *)0))) {
      prvlen = v->prvkey_bytes;
      if ((prvenc = CRYPTO_secure_zalloc(prvlen, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 297)) == ((void *)0) || !ossl_ml_kem_encode_private_key(prvenc, prvlen, key))
        goto err;
    } else
      if (((key)->encoded_dk != ((void *)0))) {
        prvlen = v->prvkey_bytes;
        if ((prvenc = CRYPTO_secure_zalloc(prvlen, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 302)) == ((void *)0))
          goto err;
        memcpy(prvenc, key->encoded_dk, prvlen);
      }
  }
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    goto err;
  if (seedenc != ((void *)0) && !ossl_param_build_set_octet_string(tmpl, params, OSSL_PKEY_PARAM_ml_kem_seed, seedenc, seedlen))
    goto err;
  if (prvenc != ((void *)0) && !ossl_param_build_set_octet_string(tmpl, params, OSSL_PKEY_PARAM_priv_key, prvenc, prvlen))
    goto err;
  if (pubenc != ((void *)0) && !ossl_param_build_set_octet_string(tmpl, params, OSSL_PKEY_PARAM_pub_key, pubenc, v->pubkey_bytes))
    goto err;
  params = OSSL_PARAM_BLD_to_param(tmpl);
  if (params == ((void *)0))
    goto err;
  ret = param_cb(params, cbarg);
  OSSL_PARAM_clear_free(params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  CRYPTO_secure_clear_free(seedenc, seedlen, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 339);
  CRYPTO_secure_clear_free(prvenc, prvlen, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 340);
  CRYPTO_clear_free(pubenc, v->pubkey_bytes, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 341);
  return ret;
}

c_fn static const OSSL_PARAM * ml_kem_import_types(int selection) {
  if ((selection & (1 | 2)) != 0)
    return ml_kem_import_params_list;
  return ((void *)0);
}

c_fn static const OSSL_PARAM * ml_kem_export_types(int selection) {
  if ((selection & (1 | 2)) != 0)
    return ml_kem_export_params_list;
  return ((void *)0);
}

c_fn static int check_seed(const uint8_t * seed, const uint8_t * prvenc, ML_KEM_KEY * key) {
  size_t zlen = 32;
  if (memcmp(seed + (32 * 2) - zlen, prvenc + key->vinfo->prvkey_bytes - zlen, zlen) == 0)
    return 1;
  (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 368, __func__), ERR_set_error)(57, 158, "private %s key implicit rejection secret does not match seed", key->vinfo->algorithm_name);
  return 0;
}

c_fn static int check_prvenc(const uint8_t * prvenc, ML_KEM_KEY * key) {
  size_t len = key->vinfo->prvkey_bytes;
  uint8_t * buf = CRYPTO_malloc(len, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 378);
  int ret = 0;
  if (buf != ((void *)0) && ossl_ml_kem_encode_private_key(buf, len, key))
    ret = memcmp(buf, prvenc, len) == 0;
  CRYPTO_clear_free(buf, len, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 384);
  if (ret)
    return 1;
  if (buf != ((void *)0))
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 389, __func__), ERR_set_error)(57, 158, "explicit %s private key does not match seed", key->vinfo->algorithm_name);
  ossl_ml_kem_key_reset(key);
  return 0;
}

c_fn static int ml_kem_key_fromdata(ML_KEM_KEY * key, const OSSL_PARAM * params, int include_private) {
  const void * pubenc = ((void *)0);
  const void * prvenc = ((void *)0);
  const void * seedenc = ((void *)0);
  size_t publen = 0;
  size_t prvlen = 0;
  size_t seedlen = 0;
  size_t puboff;
  const ML_KEM_VINFO * v;
  struct ml_kem_import_params_st p;
  if (!ml_kem_import_params_decoder(params, &p))
    return 0;
  v = ((key)->vinfo);
  if (p.seed != ((void *)0) && include_private) {
    if (OSSL_PARAM_get_octet_string_ptr(p.seed, &seedenc, &seedlen) != 1)
      return 0;
    if (seedlen != 0 && seedlen != (32 * 2)) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 421, __func__), ERR_set_error)((57), (154), ((void *)0));
      return 0;
    }
  }
  if (p.privkey != ((void *)0) && include_private) {
    if (OSSL_PARAM_get_octet_string_ptr(p.privkey, &prvenc, &prvlen) != 1)
      return 0;
    if (prvlen != 0 && prvlen != v->prvkey_bytes) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 430, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
  }
  if (p.pubkey != ((void *)0)) {
    if (OSSL_PARAM_get_octet_string_ptr(p.pubkey, &pubenc, &publen) != 1)
      return 0;
    if (publen != 0 && publen != v->pubkey_bytes) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 440, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
  }
  if (seedlen == 0 && publen == 0 && prvlen == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 447, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (publen > 0 && prvlen > 0) {
    puboff = prvlen - 32 - 32 - publen;
    if (memcmp(pubenc, (unsigned char *)prvenc + puboff, publen) != 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 456, __func__), ERR_set_error)(57, 158, "explicit %s public key does not match private", v->algorithm_name);
      return 0;
    }
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4)
      return 0;
    if (!ossl_ml_kem_key_fetch_digest(key, p.propq->data))
      return 0;
  }
  if (seedlen != 0 && (prvlen == 0 || (key->prov_flags & (1 << 2)))) {
    if (prvlen != 0 && !check_seed(seedenc, prvenc, key))
      return 0;
    if (!ossl_ml_kem_set_seed(seedenc, seedlen, key) || !ossl_ml_kem_genkey(((void *)0), 0, key))
      return 0;
    return prvlen == 0 || check_prvenc(prvenc, key);
  } else
    if (prvlen != 0) {
      return ossl_ml_kem_parse_private_key(prvenc, prvlen, key);
    }
  return ossl_ml_kem_parse_public_key(pubenc, publen, key);
}

c_fn static int ml_kem_import(void * vkey, int selection, const OSSL_PARAM * params) {
  ML_KEM_KEY * key = vkey;
  int include_private;
  int res;
  if (!ossl_prov_is_running() || (selection & (1 | 2)) == 0 || key == ((void *)0))
    return 0;
  if (((key)->t != ((void *)0))) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 495, __func__), ERR_set_error)(57, 266, "Keys are immutable once key material has been loaded or generated");
    return 0;
  }
  include_private = selection & 1 ? 1 : 0;
  res = ml_kem_key_fromdata(key, params, include_private);
  if (res > 0 && include_private && !ml_kem_pairwise_test(key, key->prov_flags)) {
    ossl_ml_kem_key_reset(key);
    res = 0;
  }
  return res;
}

c_fn static const OSSL_PARAM * ml_kem_gettable_params(void * provctx) {
  return ml_kem_get_params_list;
}

c_fn static void * ml_kem_load(const void * reference, size_t reference_sz) {
  ML_KEM_KEY * key = ((void *)0);
  uint8_t * encoded_dk = ((void *)0);
  uint8_t seed[64];
  if (ossl_prov_is_running() && reference_sz == (sizeof((key)))) {
    key = *(ML_KEM_KEY * *)reference;
    encoded_dk = key->encoded_dk;
    key->encoded_dk = ((void *)0);
    *(ML_KEM_KEY * *)reference = ((void *)0);
    if (encoded_dk != ((void *)0) && ossl_ml_kem_encode_seed(seed, (sizeof((seed))), key) && !check_seed(seed, encoded_dk, key))
      goto err;
    if (((key)->d != ((void *)0)) && (encoded_dk == ((void *)0) || (key->prov_flags & (1 << 2)))) {
      if (!ossl_ml_kem_genkey(((void *)0), 0, key) || (encoded_dk != ((void *)0) && !check_prvenc(encoded_dk, key)))
        goto err;
    } else
      if (encoded_dk != ((void *)0)) {
        if (!ossl_ml_kem_parse_private_key(encoded_dk, key->vinfo->prvkey_bytes, key)) {
          (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 543, __func__), ERR_set_error)(57, 158, "error parsing %s private key", key->vinfo->algorithm_name);
          goto err;
        }
        if (!ml_kem_pairwise_test(key, key->prov_flags))
          goto err;
      }
    CRYPTO_secure_clear_free(encoded_dk, key->vinfo->prvkey_bytes, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 551);
    OPENSSL_cleanse((void *)seed, (sizeof((seed))));
    return key;
  }
  err:
  if (key != ((void *)0) && key->vinfo != ((void *)0))
    CRYPTO_secure_clear_free(encoded_dk, key->vinfo->prvkey_bytes, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 558);
  OPENSSL_cleanse((void *)seed, (sizeof((seed))));
  ossl_ml_kem_key_free(key);
  return ((void *)0);
}

c_fn static int ml_kem_get_key_param(const ML_KEM_KEY * key, OSSL_PARAM * p, size_t bytes, int (*get_f)(uint8_t *, size_t, const ML_KEM_KEY *)) {
  if (p->data_type != 5)
    return 0;
  p->return_size = bytes;
  if (p->data != ((void *)0))
    if (p->data_size < p->return_size || !(*get_f)(p->data, p->return_size, key))
      return 0;
  return 1;
}

c_fn static int ml_kem_get_params(void * vkey, OSSL_PARAM * params) {
  ML_KEM_KEY * key = vkey;
  const ML_KEM_VINFO * v;
  struct ml_kem_get_params_st p;
  if (key == ((void *)0) || !ml_kem_get_params_decoder(params, &p))
    return 0;
  v = ((key)->vinfo);
  if (p.bits != ((void *)0) && !OSSL_PARAM_set_size_t(p.bits, v->bits))
    return 0;
  if (p.secbits != ((void *)0) && !OSSL_PARAM_set_size_t(p.secbits, v->secbits))
    return 0;
  if (p.maxsize != ((void *)0) && !OSSL_PARAM_set_size_t(p.maxsize, v->ctext_bytes))
    return 0;
  if (p.seccat != ((void *)0) && !OSSL_PARAM_set_int(p.seccat, v->security_category))
    return 0;
  if (p.pubkey != ((void *)0) && ((key)->t != ((void *)0))) {
    if (!ml_kem_get_key_param(key, p.pubkey, v->pubkey_bytes, &ossl_ml_kem_encode_public_key))
      return 0;
  }
  if (p.encpubkey != ((void *)0) && ((key)->t != ((void *)0))) {
    if (!ml_kem_get_key_param(key, p.encpubkey, v->pubkey_bytes, &ossl_ml_kem_encode_public_key))
      return 0;
  }
  if (p.privkey != ((void *)0) && ((key)->s != ((void *)0))) {
    if (!ml_kem_get_key_param(key, p.privkey, v->prvkey_bytes, &ossl_ml_kem_encode_private_key))
      return 0;
  }
  if (p.seed != ((void *)0) && ((key)->d != ((void *)0))) {
    if (!ml_kem_get_key_param(key, p.seed, (32 * 2), &ossl_ml_kem_encode_seed))
      return 0;
  }
  if (p.ri_type != ((void *)0) && !OSSL_PARAM_set_int(p.ri_type, 5))
    return 0;
  if (p.kemri_kdf_alg != ((void *)0)) {
    uint8_t aid_buf[256];
    int ret;
    size_t aid_len = 0;
    WPACKET pkt;
    uint8_t * aid = ((void *)0);
    ret = WPACKET_init_der(&pkt, aid_buf, (sizeof((aid_buf))));
    ret &= ossl_DER_w_begin_sequence(&pkt, -1) && ossl_DER_w_precompiled(&pkt, -1, ossl_der_oid_id_alg_hkdf_with_sha256, (sizeof((ossl_der_oid_id_alg_hkdf_with_sha256)))) && ossl_DER_w_end_sequence(&pkt, -1);
    if (ret && WPACKET_finish(&pkt)) {
      WPACKET_get_total_written(&pkt, &aid_len);
      aid = WPACKET_get_curr(&pkt);
    }
    WPACKET_cleanup(&pkt);
    if (!ret)
      return 0;
    if (aid != ((void *)0) && aid_len != 0 && !OSSL_PARAM_set_octet_string(p.kemri_kdf_alg, aid, aid_len))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * ml_kem_settable_params(void * provctx) {
  return ml_kem_set_params_list;
}

c_fn static int ml_kem_set_params(void * vkey, const OSSL_PARAM * params) {
  ML_KEM_KEY * key = vkey;
  const void * pubenc = ((void *)0);
  size_t publen = 0;
  struct ml_kem_set_params_st p;
  if (key == ((void *)0) || !ml_kem_set_params_decoder(params, &p))
    return 0;
  if (p.pub != ((void *)0) && (OSSL_PARAM_get_octet_string_ptr(p.pub, &pubenc, &publen) != 1 || publen != key->vinfo->pubkey_bytes)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 684, __func__), ERR_set_error)((57), (158), ((void *)0));
    return 0;
  }
  if (publen == 0)
    return 1;
  if (((key)->t != ((void *)0))) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 693, __func__), ERR_set_error)(57, 266, "Keys are immutable once key material has been loaded or generated");
    return 0;
  }
  return ossl_ml_kem_parse_public_key(pubenc, publen, key);
}

c_fn static int ml_kem_gen_set_params(void * vgctx, const OSSL_PARAM * params) {
  PROV_ML_KEM_GEN_CTX * gctx = vgctx;
  struct ml_kem_gen_set_params_st p;
  if (gctx == ((void *)0) || !ml_kem_gen_set_params_decoder(params, &p))
    return 0;
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4)
      return 0;
    CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 712);
    if ((gctx->propq = CRYPTO_strdup(p.propq->data, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 713)) == ((void *)0))
      return 0;
  }
  if (p.seed != ((void *)0)) {
    size_t len = (32 * 2);
    gctx->seed = gctx->seedbuf;
    if (OSSL_PARAM_get_octet_string(p.seed, (void * *)&gctx->seed, len, &len) && len == (32 * 2))
      return 1;
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ml_kem_kmgmt.c", 726, __func__), ERR_set_error)((57), (154), ((void *)0));
    OPENSSL_cleanse((void *)gctx->seedbuf, (sizeof((gctx->seedbuf))));
    gctx->seed = ((void *)0);
    return 0;
  }
  return 1;
}

c_fn static void * ml_kem_gen_init(void * provctx, int selection, const OSSL_PARAM * params, int evp_type) {
  PROV_ML_KEM_GEN_CTX * gctx = ((void *)0);
  if (!ossl_prov_is_running() || (selection & minimal_selection) == 0 || (gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/ml_kem_kmgmt.c", 746)) == ((void *)0))
    return ((void *)0);
  gctx->selection = selection;
  gctx->evp_type = evp_type;
  gctx->provctx = provctx;
  if (ml_kem_gen_set_params(gctx, params))
    return gctx;
  ml_kem_gen_cleanup(gctx);
  return ((void *)0);
}

c_fn static const OSSL_PARAM * ml_kem_gen_settable_params(void * vgctx, void * provctx) {
  return ml_kem_gen_set_params_list;
}

c_fn static void * ml_kem_gen(void * vgctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  PROV_ML_KEM_GEN_CTX * gctx = vgctx;
  ML_KEM_KEY * key;
  uint8_t * nopub = ((void *)0);
  uint8_t * seed;
  int genok = 0;
  if (gctx == ((void *)0) || (gctx->selection & (1 | 2)) == 2)
    return ((void *)0);
  seed = gctx->seed;
  key = ossl_prov_ml_kem_new(gctx->provctx, gctx->propq, gctx->evp_type);
  if (key == ((void *)0))
    return ((void *)0);
  if ((gctx->selection & (1 | 2)) == 0)
    return key;
  if (seed != ((void *)0) && !ossl_ml_kem_set_seed(seed, (32 * 2), key)) {
    ossl_ml_kem_key_free(key);
    return ((void *)0);
  }
  genok = ossl_ml_kem_genkey(nopub, 0, key);
  if (seed != ((void *)0))
    OPENSSL_cleanse(seed, (32 * 2));
  gctx->seed = ((void *)0);
  if (genok) {
    return key;
  }
  ossl_ml_kem_key_free(key);
  return ((void *)0);
}

c_fn static void ml_kem_gen_cleanup(void * vgctx) {
  PROV_ML_KEM_GEN_CTX * gctx = vgctx;
  if (gctx == ((void *)0))
    return;
  if (gctx->seed != ((void *)0))
    OPENSSL_cleanse(gctx->seed, (32 * 2));
  CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 818);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/ml_kem_kmgmt.c", 819);
}

c_fn static void * ml_kem_dup(const void * vkey, int selection) {
  const ML_KEM_KEY * key = vkey;
  if (!ossl_prov_is_running())
    return ((void *)0);
  return ossl_ml_kem_key_dup(key, selection);
}

c_fn static void ml_kem_free_key(void * keydata) {
  ossl_ml_kem_key_free((ML_KEM_KEY *)keydata);
}

c_fn static void * ml_kem_512_new(void * provctx) {
  return ossl_prov_ml_kem_new(provctx, ((void *)0), 1454);
}

c_fn static void * ml_kem_512_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return ml_kem_gen_init(provctx, selection, params, 1454);
}

c_global const OSSL_DISPATCH ossl_ml_kem_512_keymgmt_functions[21] = {
  { 1, (OSSL_FUNC)ml_kem_512_new }, { 10, (OSSL_FUNC)ml_kem_free_key }, { 11, (OSSL_FUNC)ml_kem_get_params }, { 12, (OSSL_FUNC)ml_kem_gettable_params }, { 13, (OSSL_FUNC)ml_kem_set_params }, { 14, (OSSL_FUNC)ml_kem_settable_params }, { 21, (OSSL_FUNC)ml_kem_has }, { 23, (OSSL_FUNC)ml_kem_match },
  { 22, (OSSL_FUNC)ml_kem_validate }, { 2, (OSSL_FUNC)ml_kem_512_gen_init }, { 4, (OSSL_FUNC)ml_kem_gen_set_params }, { 5, (OSSL_FUNC)ml_kem_gen_settable_params }, { 6, (OSSL_FUNC)ml_kem_gen }, { 7, (OSSL_FUNC)ml_kem_gen_cleanup }, { 8, (OSSL_FUNC)ml_kem_load }, { 44, (OSSL_FUNC)ml_kem_dup },
  { 40, (OSSL_FUNC)ml_kem_import }, { 41, (OSSL_FUNC)ml_kem_import_types }, { 42, (OSSL_FUNC)ml_kem_export }, { 43, (OSSL_FUNC)ml_kem_export_types }, { 0, ((void *)0) }
};

c_fn static void * ml_kem_768_new(void * provctx) {
  return ossl_prov_ml_kem_new(provctx, ((void *)0), 1455);
}

c_fn static void * ml_kem_768_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return ml_kem_gen_init(provctx, selection, params, 1455);
}

c_global const OSSL_DISPATCH ossl_ml_kem_768_keymgmt_functions[21] = {
  { 1, (OSSL_FUNC)ml_kem_768_new }, { 10, (OSSL_FUNC)ml_kem_free_key }, { 11, (OSSL_FUNC)ml_kem_get_params }, { 12, (OSSL_FUNC)ml_kem_gettable_params }, { 13, (OSSL_FUNC)ml_kem_set_params }, { 14, (OSSL_FUNC)ml_kem_settable_params }, { 21, (OSSL_FUNC)ml_kem_has }, { 23, (OSSL_FUNC)ml_kem_match },
  { 22, (OSSL_FUNC)ml_kem_validate }, { 2, (OSSL_FUNC)ml_kem_768_gen_init }, { 4, (OSSL_FUNC)ml_kem_gen_set_params }, { 5, (OSSL_FUNC)ml_kem_gen_settable_params }, { 6, (OSSL_FUNC)ml_kem_gen }, { 7, (OSSL_FUNC)ml_kem_gen_cleanup }, { 8, (OSSL_FUNC)ml_kem_load }, { 44, (OSSL_FUNC)ml_kem_dup },
  { 40, (OSSL_FUNC)ml_kem_import }, { 41, (OSSL_FUNC)ml_kem_import_types }, { 42, (OSSL_FUNC)ml_kem_export }, { 43, (OSSL_FUNC)ml_kem_export_types }, { 0, ((void *)0) }
};

c_fn static void * ml_kem_1024_new(void * provctx) {
  return ossl_prov_ml_kem_new(provctx, ((void *)0), 1456);
}

c_fn static void * ml_kem_1024_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return ml_kem_gen_init(provctx, selection, params, 1456);
}

c_global const OSSL_DISPATCH ossl_ml_kem_1024_keymgmt_functions[21] = {
  { 1, (OSSL_FUNC)ml_kem_1024_new }, { 10, (OSSL_FUNC)ml_kem_free_key }, { 11, (OSSL_FUNC)ml_kem_get_params }, { 12, (OSSL_FUNC)ml_kem_gettable_params }, { 13, (OSSL_FUNC)ml_kem_set_params }, { 14, (OSSL_FUNC)ml_kem_settable_params }, { 21, (OSSL_FUNC)ml_kem_has }, { 23, (OSSL_FUNC)ml_kem_match },
  { 22, (OSSL_FUNC)ml_kem_validate }, { 2, (OSSL_FUNC)ml_kem_1024_gen_init }, { 4, (OSSL_FUNC)ml_kem_gen_set_params }, { 5, (OSSL_FUNC)ml_kem_gen_settable_params }, { 6, (OSSL_FUNC)ml_kem_gen }, { 7, (OSSL_FUNC)ml_kem_gen_cleanup }, { 8, (OSSL_FUNC)ml_kem_load }, { 44, (OSSL_FUNC)ml_kem_dup },
  { 40, (OSSL_FUNC)ml_kem_import }, { 41, (OSSL_FUNC)ml_kem_import_types }, { 42, (OSSL_FUNC)ml_kem_export }, { 43, (OSSL_FUNC)ml_kem_export_types }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.MlKemKmgmt
