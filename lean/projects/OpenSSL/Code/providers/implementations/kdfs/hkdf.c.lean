import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Hkdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/hkdf.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct hmac_ctx_st;

c_typedef struct hmac_ctx_st HMAC_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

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

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_derive_multi_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_get_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *);

c_typedef_fn int OSSL_FUNC_kdf_get_iv_fn(void *, const char *, const unsigned char * *, size_t *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto unsigned char * EVP_Q_mac(OSSL_LIB_CTX * libctx, const char * name, const char * propq, const char * subalg, const OSSL_PARAM * params, const void * key, size_t keylen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outsize, size_t * outlen);

c_proto extern HMAC_CTX * HMAC_CTX_new(void);

c_proto extern void HMAC_CTX_free(HMAC_CTX * ctx);

c_proto extern int HMAC_Init_ex(HMAC_CTX * ctx, const void * key, int len, const EVP_MD * md, ENGINE * impl);

c_proto extern int HMAC_Update(HMAC_CTX * ctx, const unsigned char * data, size_t len);

c_proto extern int HMAC_Final(HMAC_CTX * ctx, unsigned char * md, unsigned int * len);

c_global extern const char *const OSSL_ALG_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_cipher;

c_global extern const char *const OSSL_KDF_PARAM_cipher_key_len;

c_global extern const char *const OSSL_KDF_PARAM_data;

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_info;

c_global extern const char *const OSSL_KDF_PARAM_iv_len;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_label;

c_global extern const char *const OSSL_KDF_PARAM_mode;

c_global extern const char *const OSSL_KDF_PARAM_prefix;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_KDF_PURPOSE_client_key;

c_global extern const char *const OSSL_KDF_PURPOSE_server_key;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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
c_fn static inline int WPACKET_start_sub_packet_at_offset_len___int(WPACKET * pkt, size_t lenbytes, size_t offset) {
  WPACKET_SUB * sub;
  unsigned char * lenchars;
  if (!__builtin_expect(!!((pkt->subs != ((void *)0)) != 0), 1))
    return 0;
  if (lenbytes > 0 && pkt->endfirst)
    return 0;
  if ((sub = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  sub->parent = pkt->subs;
  pkt->subs = sub;
  sub->pwritten = pkt->written + lenbytes + offset;
  sub->lenbytes = lenbytes;
  if (lenbytes == 0) {
    sub->packet_len = 0;
    return 1;
  }
  sub->packet_len = pkt->written;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars) || (offset > 0 && !WPACKET_allocate_bytes_int(pkt, offset, &lenchars)))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_start_sub_packet_len___int(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_at_offset_len___int(pkt, lenbytes, 0);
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
c_fn static inline int WPACKET_close_int(WPACKET * pkt) {
  if (pkt->subs == ((void *)0) || pkt->subs->parent == ((void *)0))
    return 0;
  return wpacket_intern_close(pkt, pkt->subs, 1);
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
c_fn static inline int WPACKET_sub_memcpy___int(WPACKET * pkt, const void * src, size_t len, size_t lenbytes) {
  if (!WPACKET_start_sub_packet_len___int(pkt, lenbytes) || !WPACKET_memcpy_int(pkt, src, len) || !WPACKET_close_int(pkt))
    return 0;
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

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_start_sub_packet_len__(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_len___int(pkt, lenbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_sub_memcpy__(WPACKET * pkt, const void * src, size_t len, size_t lenbytes) {
  return WPACKET_sub_memcpy___int(pkt, src, len, lenbytes);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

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

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
};

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_typedef struct {
  const EVP_CIPHER * cipher;
  EVP_CIPHER * alloc_cipher;
} PROV_CIPHER;

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto int ossl_prov_cipher_load(PROV_CIPHER * pc, const OSSL_PARAM * cipher, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_cipher_reset(PROV_CIPHER * pc);

c_proto const EVP_CIPHER * ossl_prov_cipher_cipher(const PROV_CIPHER * pc);

c_proto const char * ossl_prov_cipher_skey_type(const char * cipher_name);

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto int ossl_prov_digest_copy(PROV_DIGEST * dst, const PROV_DIGEST * src);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_proto int ossl_param_get1_concat_octet_string(size_t n, OSSL_PARAM * * params, unsigned char * * out, size_t * out_len);

c_proto static void * kdf_hkdf_new(void * arg0);

c_proto static void * kdf_hkdf_dup(void * arg0);

c_proto static void kdf_hkdf_free(void * arg0);

c_proto static void kdf_hkdf_reset(void * arg0);

c_proto static int kdf_hkdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_hkdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_hkdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * hkdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int hkdf_common_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int kdf_tls1_3_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_tls1_3_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_tls1_3_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int kdf_tls1_3_derive_multi(void * arg0, const OSSL_PARAM * arg1);

c_proto static void * kdf_tls1_3_get_skey(void * arg0, const char * arg1, void * arg2, OSSL_FUNC_skeymgmt_import_fn * arg3);

c_proto static int kdf_tls1_3_get_iv(void * arg0, const char * arg1, const unsigned char * * arg2, size_t * arg3);

c_fwd struct kdf_hkdf_st;

c_typedef struct kdf_hkdf_st KDF_HKDF;

c_proto static void kdf_tls1_3_multi_cleanup(KDF_HKDF * ctx);

c_proto static void * kdf_hkdf_sha256_new(void * arg0);

c_proto static void * kdf_hkdf_sha384_new(void * arg0);

c_proto static void * kdf_hkdf_sha512_new(void * arg0);

c_proto static const OSSL_PARAM * kdf_hkdf_fixed_digest_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_hkdf_fixed_digest_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static void * kdf_hkdf_fixed_digest_new(void * provctx, const char * digest);

c_proto static void kdf_hkdf_reset_ex(void * vctx, int on_free);

c_proto static int HKDF(OSSL_LIB_CTX * libctx, const EVP_MD * evp_md, const unsigned char * salt, size_t salt_len, const unsigned char * key, size_t key_len, const unsigned char * info, size_t info_len, unsigned char * okm, size_t okm_len);

c_proto static int HKDF_Extract(OSSL_LIB_CTX * libctx, const EVP_MD * evp_md, const unsigned char * salt, size_t salt_len, const unsigned char * ikm, size_t ikm_len, unsigned char * prk, size_t prk_len);

c_proto static int HKDF_Expand(const EVP_MD * evp_md, const unsigned char * prk, size_t prk_len, const unsigned char * info, size_t info_len, unsigned char * okm, size_t okm_len);

c_struct kdf_hkdf_st {
  void * provctx;
  int mode;
  PROV_DIGEST digest;
  unsigned char * salt;
  size_t salt_len;
  unsigned char * key;
  size_t key_len;
  unsigned char * prefix;
  size_t prefix_len;
  unsigned char * label;
  size_t label_len;
  unsigned char * data;
  size_t data_len;
  unsigned char * info;
  size_t info_len;
  int fixed_digest;
  size_t cipher_key_len;
  size_t iv_len;
  char * multi_cipher_name;
  size_t multi_cipher_keylen;
  struct {
    unsigned char * key;
    size_t key_len;
    unsigned char * iv;
    size_t iv_len;
    char * cipher_key_type;
  } multi;
};

c_fn static void * kdf_hkdf_new(void * provctx) {
  KDF_HKDF * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/hkdf.c", 155)) != ((void *)0)) {
    ctx->provctx = provctx;
  }
  return ctx;
}

c_fn static void kdf_hkdf_free(void * vctx) {
  KDF_HKDF * ctx = (KDF_HKDF *)vctx;
  if (ctx != ((void *)0)) {
    kdf_hkdf_reset_ex(vctx, 1);
    CRYPTO_free(ctx, "providers/implementations/kdfs/hkdf.c", 168);
  }
}

c_fn static void kdf_hkdf_reset(void * vctx) {
  kdf_hkdf_reset_ex(vctx, 0);
}

c_fn static void kdf_hkdf_reset_ex(void * vctx, int on_free) {
  KDF_HKDF * ctx = (KDF_HKDF *)vctx;
  void * provctx = ctx->provctx;
  int preserve_digest = on_free ? 0 : ctx->fixed_digest;
  PROV_DIGEST save_prov_digest = { 0 };
  if (preserve_digest)
    save_prov_digest = ctx->digest;
  else
    ossl_prov_digest_reset(&ctx->digest);
  CRYPTO_free(ctx->salt, "providers/implementations/kdfs/hkdf.c", 192);
  CRYPTO_free(ctx->prefix, "providers/implementations/kdfs/hkdf.c", 194);
  CRYPTO_free(ctx->label, "providers/implementations/kdfs/hkdf.c", 195);
  CRYPTO_clear_free(ctx->data, ctx->data_len, "providers/implementations/kdfs/hkdf.c", 196);
  CRYPTO_clear_free(ctx->key, ctx->key_len, "providers/implementations/kdfs/hkdf.c", 197);
  CRYPTO_clear_free(ctx->info, ctx->info_len, "providers/implementations/kdfs/hkdf.c", 198);
  CRYPTO_free(ctx->multi_cipher_name, "providers/implementations/kdfs/hkdf.c", 199);
  kdf_tls1_3_multi_cleanup(ctx);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->provctx = provctx;
  if (preserve_digest) {
    ctx->fixed_digest = preserve_digest;
    ctx->digest = save_prov_digest;
  }
}

c_fn static void * kdf_hkdf_dup(void * vctx) {
  const KDF_HKDF * src = (const KDF_HKDF *)vctx;
  KDF_HKDF * dest;
  dest = kdf_hkdf_new(src->provctx);
  if (dest != ((void *)0)) {
    if (!ossl_prov_memdup(src->salt, src->salt_len, &dest->salt, &dest->salt_len) || !ossl_prov_memdup(src->key, src->key_len, &dest->key, &dest->key_len) || !ossl_prov_memdup(src->prefix, src->prefix_len, &dest->prefix, &dest->prefix_len) || !ossl_prov_memdup(src->label, src->label_len, &dest->label, &dest->label_len) || !ossl_prov_memdup(src->data, src->data_len, &dest->data, &dest->data_len) || !ossl_prov_memdup(src->info, src->info_len, &dest->info, &dest->info_len) || !ossl_prov_digest_copy(&dest->digest, &src->digest))
      goto err;
    if (src->multi_cipher_name != ((void *)0) && (dest->multi_cipher_name = CRYPTO_strdup(src->multi_cipher_name, "providers/implementations/kdfs/hkdf.c", 231)) == ((void *)0))
      goto err;
    dest->multi_cipher_keylen = src->multi_cipher_keylen;
    if (!ossl_prov_memdup(src->multi.key, src->multi.key_len, &dest->multi.key, &dest->multi.key_len) || !ossl_prov_memdup(src->multi.iv, src->multi.iv_len, &dest->multi.iv, &dest->multi.iv_len))
      goto err;
    if (src->multi.cipher_key_type != ((void *)0) && (dest->multi.cipher_key_type = CRYPTO_strdup(src->multi.cipher_key_type, "providers/implementations/kdfs/hkdf.c", 240)) == ((void *)0))
      goto err;
    dest->cipher_key_len = src->cipher_key_len;
    dest->iv_len = src->iv_len;
    dest->mode = src->mode;
    dest->fixed_digest = src->fixed_digest;
  }
  return dest;
  err:
  kdf_hkdf_free(dest);
  return ((void *)0);
}

c_fn static size_t kdf_hkdf_size(KDF_HKDF * ctx) {
  int sz;
  const EVP_MD * md = ossl_prov_digest_md(&ctx->digest);
  if (ctx->mode != 1)
    return (18446744073709551615UL);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 264, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  sz = EVP_MD_get_size(md);
  if (sz <= 0)
    return 0;
  return sz;
}

c_fn static int kdf_hkdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_HKDF * ctx = (KDF_HKDF *)vctx;
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  const EVP_MD * md;
  if (!ossl_prov_is_running() || !kdf_hkdf_set_ctx_params(ctx, params))
    return 0;
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 304, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  if (ctx->key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 308, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (keylen == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 312, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  switch (ctx->mode) {
  case 0:
  default:
    return HKDF(libctx, md, ctx->salt, ctx->salt_len, ctx->key, ctx->key_len, ctx->info, ctx->info_len, key, keylen);
  case 1:
    return HKDF_Extract(libctx, md, ctx->salt, ctx->salt_len, ctx->key, ctx->key_len, key, keylen);
  case 2:
    return HKDF_Expand(md, ctx->key, ctx->key_len, ctx->info, ctx->info_len, key, keylen);
  }
}

c_struct hkdf_all_set_ctx_params_st {
  OSSL_PARAM * mode;
  OSSL_PARAM * propq;
  OSSL_PARAM * digest;
  OSSL_PARAM * key;
  OSSL_PARAM * salt;
  OSSL_PARAM * prefix;
  OSSL_PARAM * label;
  OSSL_PARAM * data;
  OSSL_PARAM * info[5];
  int num_info;
  OSSL_PARAM * cipher_key_len;
  OSSL_PARAM * iv_len;
  OSSL_PARAM * cipher;
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM hkdf_set_ctx_params_list[8] = { { (("mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("info")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int hkdf_set_ctx_params_decoder(const OSSL_PARAM * p, struct hkdf_all_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_info ? 2252 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_mode ? 934 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_salt ? 4032 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 2252:
          goto ossl_kdf_param_info;
        case 1142:
          goto ossl_kdf_param_key;
        case 934:
          goto ossl_kdf_param_mode;
        case 1599:
          goto ossl_kdf_param_properties;
        case 4032:
          goto ossl_kdf_param_salt;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 99, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nfo", s + 1) == 0), 1)) {
          ossl_kdf_param_info:
          if (__builtin_expect(!!(r->num_info >= 5), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 111, __func__), ERR_set_error)(57, 126, "param %s present >%d times", s, 5);
            return 0;
          }
          r->info[r->num_info++] = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'y':
            switch (s[3]) {
            default:
              break;
            case '-':
              break;
            case '\x00':
              ossl_kdf_param_key:
              if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 148, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->key = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ode", s + 1) == 0), 1)) {
          ossl_kdf_param_mode:
          if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 162, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mode = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 174, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("alt", s + 1) == 0), 1)) {
          ossl_kdf_param_salt:
          if (__builtin_expect(!!(r->salt != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 186, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->salt = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM hkdf_get_ctx_params_list[9] = {
  { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("info")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("client_key")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("server_key")), (4), ((((void *)0))), (0), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct hkdf_get_ctx_params_st {
  OSSL_PARAM * client_key_type;
  OSSL_PARAM * digest;
  OSSL_PARAM * info;
  OSSL_PARAM * mode;
  OSSL_PARAM * salt;
  OSSL_PARAM * server_key_type;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int hkdf_get_ctx_params_decoder(const OSSL_PARAM * p, struct hkdf_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_info ? 2252 : s == OSSL_KDF_PARAM_mode ? 934 : s == OSSL_KDF_PARAM_salt ? 4032 : s == OSSL_KDF_PARAM_size ? 2294 : s == OSSL_KDF_PURPOSE_client_key ? 3182 : s == OSSL_KDF_PURPOSE_server_key ? 3193 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 2252:
          goto ossl_kdf_param_info;
        case 934:
          goto ossl_kdf_param_mode;
        case 4032:
          goto ossl_kdf_param_salt;
        case 2294:
          goto ossl_kdf_param_size;
        case 3182:
          goto ossl_kdf_purpose_client_key;
        case 3193:
          goto ossl_kdf_purpose_server_key;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("lient_key", s + 1) == 0), 1)) {
          ossl_kdf_purpose_client_key:
          if (__builtin_expect(!!(r->client_key_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 282, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->client_key_type = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 294, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nfo", s + 1) == 0), 1)) {
          ossl_kdf_param_info:
          if (__builtin_expect(!!(r->info != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 320, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->info = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ode", s + 1) == 0), 1)) {
          ossl_kdf_param_mode:
          if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 332, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mode = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("lt", s + 2) == 0), 1)) {
            ossl_kdf_param_salt:
            if (__builtin_expect(!!(r->salt != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 348, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->salt = (OSSL_PARAM *)p;
          }
        break;
        case 'e':
          if (__builtin_expect(!!(strcmp("rver_key", s + 2) == 0), 1)) {
            ossl_kdf_purpose_server_key:
            if (__builtin_expect(!!(r->server_key_type != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 360, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->server_key_type = (OSSL_PARAM *)p;
          }
        break;
        case 'i':
          if (__builtin_expect(!!(strcmp("ze", s + 2) == 0), 1)) {
            ossl_kdf_param_size:
            if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 372, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->size = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM hkdf_fixed_digest_set_ctx_params_list[6] = { { (("mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("info")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int hkdf_fixed_digest_set_ctx_params_decoder(const OSSL_PARAM * p, struct hkdf_all_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_info ? 2252 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_mode ? 934 : s == OSSL_KDF_PARAM_salt ? 4032 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 2252:
          goto ossl_kdf_param_info;
        case 1142:
          goto ossl_kdf_param_key;
        case 934:
          goto ossl_kdf_param_mode;
        case 4032:
          goto ossl_kdf_param_salt;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 457, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "param %s is unsupported", s);
          return 0;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nfo", s + 1) == 0), 1)) {
          ossl_kdf_param_info:
          if (__builtin_expect(!!(r->num_info >= 5), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 467, __func__), ERR_set_error)(57, 126, "param %s present >%d times", s, 5);
            return 0;
          }
          r->info[r->num_info++] = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'y':
            switch (s[3]) {
            default:
              break;
            case '-':
              break;
            case '\x00':
              ossl_kdf_param_key:
              if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 504, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->key = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ode", s + 1) == 0), 1)) {
          ossl_kdf_param_mode:
          if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 518, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mode = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("alt", s + 1) == 0), 1)) {
          ossl_kdf_param_salt:
          if (__builtin_expect(!!(r->salt != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 530, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->salt = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM kdf_tls1_3_set_ctx_params_list[13] = {
  { (("mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("prefix")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("label")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("data")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("cipher_key_len")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("iv_len")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int kdf_tls1_3_set_ctx_params_decoder(const OSSL_PARAM * p, struct hkdf_all_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_cipher ? 3802 : s == OSSL_KDF_PARAM_cipher_key_len ? 1923 : s == OSSL_KDF_PARAM_data ? 1978 : s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_iv_len ? 3620 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_label ? 3121 : s == OSSL_KDF_PARAM_mode ? 934 : s == OSSL_KDF_PARAM_prefix ? 3865 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_salt ? 4032 : -1) {
        default:
          break;
        case 3802:
          goto ossl_kdf_param_cipher;
        case 1923:
          goto ossl_kdf_param_cipher_key_len;
        case 1978:
          goto ossl_kdf_param_data;
        case 1366:
          goto ossl_kdf_param_digest;
        case 3620:
          goto ossl_kdf_param_iv_len;
        case 1142:
          goto ossl_kdf_param_key;
        case 3121:
          goto ossl_kdf_param_label;
        case 934:
          goto ossl_kdf_param_mode;
        case 3865:
          goto ossl_kdf_param_prefix;
        case 1599:
          goto ossl_kdf_param_properties;
        case 4032:
          goto ossl_kdf_param_salt;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        switch (s[1]) {
        default:
          break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'p':
            switch (s[3]) {
            default:
              break;
            case 'h':
              switch (s[4]) {
              default:
                break;
              case 'e':
                switch (s[5]) {
                default:
                  break;
                case 'r':
                  switch (s[6]) {
                  default:
                    break;
                  case '_':
                    if (__builtin_expect(!!(strcmp("key_len", s + 7) == 0), 1)) {
                      ossl_kdf_param_cipher_key_len:
                      if (__builtin_expect(!!(r->cipher_key_len != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 683, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->cipher_key_len = (OSSL_PARAM *)p;
                    }
                  break;
                  case '\x00':
                    ossl_kdf_param_cipher:
                    if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 694, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                  r->cipher = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("ta", s + 2) == 0), 1)) {
            ossl_kdf_param_data:
            if (__builtin_expect(!!(r->data != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 715, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->data = (OSSL_PARAM *)p;
          }
        break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'g':
            switch (s[3]) {
            default:
              break;
            case 'e':
              switch (s[4]) {
              default:
                break;
              case 's':
                switch (s[5]) {
                default:
                  break;
                case 't':
                  switch (s[6]) {
                  default:
                    break;
                  case '-':
                    break;
                  case '\x00':
                    ossl_kdf_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 760, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                  r->digest = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("v_len", s + 1) == 0), 1)) {
          ossl_kdf_param_iv_len:
          if (__builtin_expect(!!(r->iv_len != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 777, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->iv_len = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'y':
            switch (s[3]) {
            default:
              break;
            case '-':
              break;
            case '\x00':
              ossl_kdf_param_key:
              if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 814, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->key = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'l':
        if (__builtin_expect(!!(strcmp("abel", s + 1) == 0), 1)) {
          ossl_kdf_param_label:
          if (__builtin_expect(!!(r->label != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 828, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->label = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ode", s + 1) == 0), 1)) {
          ossl_kdf_param_mode:
          if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 840, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mode = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'e':
            if (__builtin_expect(!!(strcmp("fix", s + 3) == 0), 1)) {
              ossl_kdf_param_prefix:
              if (__builtin_expect(!!(r->prefix != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 860, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->prefix = (OSSL_PARAM *)p;
            }
          break;
          case 'o':
            if (__builtin_expect(!!(strcmp("perties", s + 3) == 0), 1)) {
              ossl_kdf_param_properties:
              if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 872, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->propq = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("alt", s + 1) == 0), 1)) {
          ossl_kdf_param_salt:
          if (__builtin_expect(!!(r->salt != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hkdf.inc", 886, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->salt = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_fn static int hkdf_common_set_ctx_params(KDF_HKDF * ctx, struct hkdf_all_set_ctx_params_st * p) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  int n;
  if (p->digest != ((void *)0)) {
    const EVP_MD * md = ((void *)0);
    if (!ossl_prov_digest_load(&ctx->digest, p->digest, p->propq, libctx))
      return 0;
    md = ossl_prov_digest_md(&ctx->digest);
    if (EVP_MD_xof(md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 371, __func__), ERR_set_error)((57), (183), ((void *)0));
      return 0;
    }
  }
  if (p->mode != ((void *)0)) {
    if (p->mode->data_type == 4) {
      if (OPENSSL_strcasecmp(p->mode->data, "EXTRACT_AND_EXPAND") == 0) {
        ctx->mode = 0;
      } else
        if (OPENSSL_strcasecmp(p->mode->data, "EXTRACT_ONLY") == 0) {
          ctx->mode = 1;
        } else
          if (OPENSSL_strcasecmp(p->mode->data, "EXPAND_ONLY") == 0) {
            ctx->mode = 2;
          } else {
            (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 385, __func__), ERR_set_error)((57), (125), ((void *)0));
            return 0;
          }
    } else
      if (OSSL_PARAM_get_int(p->mode, &n)) {
        if (n != 0 && n != 1 && n != 2) {
          (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 392, __func__), ERR_set_error)((57), (125), ((void *)0));
          return 0;
        }
        ctx->mode = n;
      } else {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 397, __func__), ERR_set_error)((57), (125), ((void *)0));
        return 0;
      }
  }
  if (p->key != ((void *)0)) {
    CRYPTO_clear_free(ctx->key, ctx->key_len, "providers/implementations/kdfs/hkdf.c", 403);
    ctx->key = ((void *)0);
    if (!OSSL_PARAM_get_octet_string(p->key, (void * *)&ctx->key, 0, &ctx->key_len))
      return 0;
  }
  if (p->salt != ((void *)0)) {
    CRYPTO_free(ctx->salt, "providers/implementations/kdfs/hkdf.c", 411);
    ctx->salt = ((void *)0);
    if (!OSSL_PARAM_get_octet_string(p->salt, (void * *)&ctx->salt, 0, &ctx->salt_len))
      return 0;
  }
  if (ossl_param_get1_concat_octet_string(p->num_info, p->info, &ctx->info, &ctx->info_len) == 0)
    return 0;
  return 1;
}

c_fn static int kdf_hkdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct hkdf_all_set_ctx_params_st p;
  KDF_HKDF * ctx = vctx;
  if (ctx == ((void *)0) || !hkdf_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  if (!hkdf_common_set_ctx_params(ctx, &p))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_hkdf_settable_ctx_params(void * ctx, void * provctx) {
  return hkdf_set_ctx_params_list;
}

c_fn static const OSSL_PARAM * hkdf_gettable_ctx_params(void * ctx, void * provctx) {
  return hkdf_get_ctx_params_list;
}

c_fn static int hkdf_common_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  KDF_HKDF * ctx = (KDF_HKDF *)vctx;
  struct hkdf_get_ctx_params_st p;
  if (ctx == ((void *)0) || !hkdf_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    size_t sz = kdf_hkdf_size(ctx);
    if (sz == 0)
      return 0;
    if (!OSSL_PARAM_set_size_t(p.size, sz))
      return 0;
  }
  if (p.digest != ((void *)0)) {
    const EVP_MD * md = ossl_prov_digest_md(&ctx->digest);
    if (md == ((void *)0))
      return 0;
    else
      if (!OSSL_PARAM_set_utf8_string(p.digest, EVP_MD_get0_name(md)))
        return 0;
  }
  if (p.client_key_type != ((void *)0) || p.server_key_type != ((void *)0)) {
    OSSL_PARAM * out = p.client_key_type != ((void *)0) ? p.client_key_type : p.server_key_type;
    if (ctx->multi.key != ((void *)0)) {
      if (!OSSL_PARAM_set_utf8_string(out, ctx->multi.cipher_key_type))
        return 0;
      if (p.client_key_type != ((void *)0) && p.server_key_type != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.server_key_type, ctx->multi.cipher_key_type))
        return 0;
    }
  }
  if (p.mode != ((void *)0)) {
    if (p.mode->data_type == 4) {
      switch (ctx->mode) {
      case 0:
        if (!OSSL_PARAM_set_utf8_string(p.mode, "EXTRACT_AND_EXPAND"))
          return 0;
      break;
      case 1:
        if (!OSSL_PARAM_set_utf8_string(p.mode, "EXTRACT_ONLY"))
          return 0;
      break;
      case 2:
        if (!OSSL_PARAM_set_utf8_string(p.mode, "EXPAND_ONLY"))
          return 0;
      break;
      default:
        return 0;
      }
    } else {
      if (!OSSL_PARAM_set_int(p.mode, ctx->mode))
        return 0;
    }
  }
  if (p.salt != ((void *)0)) {
    if (ctx->salt == ((void *)0) || ctx->salt_len == 0)
      p.salt->return_size = 0;
    else
      if (!OSSL_PARAM_set_octet_string(p.salt, ctx->salt, ctx->salt_len))
        return 0;
  }
  if (p.info != ((void *)0)) {
    if (ctx->info == ((void *)0) || ctx->info_len == 0)
      p.info->return_size = 0;
    else
      if (!OSSL_PARAM_set_octet_string(p.info, ctx->info, ctx->info_len))
        return 0;
  }
  if (!1)
    return 0;
  return 1;
}

c_global const OSSL_DISPATCH ossl_kdf_hkdf_functions[10] = {
  { 1, (void (*)(void))kdf_hkdf_new }, { 2, (void (*)(void))kdf_hkdf_dup }, { 3, (void (*)(void))kdf_hkdf_free }, { 4, (void (*)(void))kdf_hkdf_reset }, { 5, (void (*)(void))kdf_hkdf_derive }, { 8, (void (*)(void))kdf_hkdf_settable_ctx_params }, { 11, (void (*)(void))kdf_hkdf_set_ctx_params }, { 7, (void (*)(void))hkdf_gettable_ctx_params },
  { 10, (void (*)(void))hkdf_common_get_ctx_params }, { 0, ((void *)0) }
};

c_fn static void * kdf_hkdf_fixed_digest_new(void * provctx, const char * digest) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  KDF_HKDF * ctx;
  OSSL_PARAM param;
  ctx = kdf_hkdf_new(provctx);
  if (ctx == ((void *)0))
    return ((void *)0);
  param = OSSL_PARAM_construct_utf8_string(OSSL_ALG_PARAM_digest, (char *)digest, 0);
  if (!ossl_prov_digest_load(&ctx->digest, &param, ((void *)0), libctx)) {
    kdf_hkdf_free(ctx);
    return ((void *)0);
  }
  ctx->fixed_digest = 1;
  return ctx;
}

c_fn static int kdf_hkdf_fixed_digest_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct hkdf_all_set_ctx_params_st p;
  KDF_HKDF * ctx = vctx;
  if (ctx == ((void *)0) || !hkdf_fixed_digest_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  if (!hkdf_common_set_ctx_params(ctx, &p))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_hkdf_fixed_digest_settable_ctx_params(void * ctx, void * provctx) {
  return hkdf_fixed_digest_set_ctx_params_list;
}

c_fn static void * kdf_hkdf_sha256_new(void * provctx) {
  return kdf_hkdf_fixed_digest_new(provctx, "SHA256");
}

c_fn static void * kdf_hkdf_sha384_new(void * provctx) {
  return kdf_hkdf_fixed_digest_new(provctx, "SHA384");
}

c_fn static void * kdf_hkdf_sha512_new(void * provctx) {
  return kdf_hkdf_fixed_digest_new(provctx, "SHA512");
}

c_global const OSSL_DISPATCH ossl_kdf_hkdf_sha256_functions[10] = {
  { 1, (void (*)(void))kdf_hkdf_sha256_new }, { 2, (void (*)(void))kdf_hkdf_dup }, { 3, (void (*)(void))kdf_hkdf_free }, { 4, (void (*)(void))kdf_hkdf_reset }, { 5, (void (*)(void))kdf_hkdf_derive }, { 8, (void (*)(void))kdf_hkdf_fixed_digest_settable_ctx_params }, { 11, (void (*)(void))kdf_hkdf_fixed_digest_set_ctx_params }, { 7, (void (*)(void))hkdf_gettable_ctx_params },
  { 10, (void (*)(void))hkdf_common_get_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_kdf_hkdf_sha384_functions[10] = {
  { 1, (void (*)(void))kdf_hkdf_sha384_new }, { 2, (void (*)(void))kdf_hkdf_dup }, { 3, (void (*)(void))kdf_hkdf_free }, { 4, (void (*)(void))kdf_hkdf_reset }, { 5, (void (*)(void))kdf_hkdf_derive }, { 8, (void (*)(void))kdf_hkdf_fixed_digest_settable_ctx_params }, { 11, (void (*)(void))kdf_hkdf_fixed_digest_set_ctx_params }, { 7, (void (*)(void))hkdf_gettable_ctx_params },
  { 10, (void (*)(void))hkdf_common_get_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_kdf_hkdf_sha512_functions[10] = {
  { 1, (void (*)(void))kdf_hkdf_sha512_new }, { 2, (void (*)(void))kdf_hkdf_dup }, { 3, (void (*)(void))kdf_hkdf_free }, { 4, (void (*)(void))kdf_hkdf_reset }, { 5, (void (*)(void))kdf_hkdf_derive }, { 8, (void (*)(void))kdf_hkdf_fixed_digest_settable_ctx_params }, { 11, (void (*)(void))kdf_hkdf_fixed_digest_set_ctx_params }, { 7, (void (*)(void))hkdf_gettable_ctx_params },
  { 10, (void (*)(void))hkdf_common_get_ctx_params }, { 0, ((void *)0) }
};

c_fn static int HKDF(OSSL_LIB_CTX * libctx, const EVP_MD * evp_md, const unsigned char * salt, size_t salt_len, const unsigned char * ikm, size_t ikm_len, const unsigned char * info, size_t info_len, unsigned char * okm, size_t okm_len) {
  unsigned char prk[64];
  int ret;
  int sz;
  size_t prk_len;
  sz = EVP_MD_get_size(evp_md);
  if (sz <= 0)
    return 0;
  prk_len = (size_t)sz;
  if (!HKDF_Extract(libctx, evp_md, salt, salt_len, ikm, ikm_len, prk, prk_len))
    return 0;
  ret = HKDF_Expand(evp_md, prk, prk_len, info, info_len, okm, okm_len);
  OPENSSL_cleanse(prk, (sizeof((prk))));
  return ret;
}

c_fn static int HKDF_Extract(OSSL_LIB_CTX * libctx, const EVP_MD * evp_md, const unsigned char * salt, size_t salt_len, const unsigned char * ikm, size_t ikm_len, unsigned char * prk, size_t prk_len) {
  int sz = EVP_MD_get_size(evp_md);
  if (sz <= 0)
    return 0;
  if (prk_len != (size_t)sz) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 734, __func__), ERR_set_error)((57), (139), ((void *)0));
    return 0;
  }
  return EVP_Q_mac(libctx, "HMAC", ((void *)0), EVP_MD_get0_name(evp_md), ((void *)0), salt, salt_len, ikm, ikm_len, prk, EVP_MD_get_size(evp_md), ((void *)0)) != ((void *)0);
}

c_fn static int HKDF_Expand(const EVP_MD * evp_md, const unsigned char * prk, size_t prk_len, const unsigned char * info, size_t info_len, unsigned char * okm, size_t okm_len) {
  HMAC_CTX * hmac;
  int ret = 0;
  int sz;
  unsigned int i;
  unsigned char prev[64];
  size_t done_len = 0;
  size_t dig_len;
  size_t n;
  sz = EVP_MD_get_size(evp_md);
  if (sz <= 0)
    return 0;
  dig_len = (size_t)sz;
  n = okm_len / dig_len;
  if (okm_len % dig_len)
    n++;
  if (n > 255 || okm == ((void *)0))
    return 0;
  if ((hmac = HMAC_CTX_new()) == ((void *)0))
    return 0;
  if (!HMAC_Init_ex(hmac, prk, (int)prk_len, evp_md, ((void *)0)))
    goto err;
  for (i = 1; i <= n; i++) {
    size_t copy_len;
    const unsigned char ctr = i;
    if (i > 1) {
      if (!HMAC_Init_ex(hmac, ((void *)0), 0, ((void *)0), ((void *)0)))
        goto err;
      if (!HMAC_Update(hmac, prev, dig_len))
        goto err;
    }
    if (!HMAC_Update(hmac, info, info_len))
      goto err;
    if (!HMAC_Update(hmac, &ctr, 1))
      goto err;
    if (!HMAC_Final(hmac, prev, ((void *)0)))
      goto err;
    copy_len = (dig_len > okm_len - done_len) ? okm_len - done_len : dig_len;
    memcpy(okm + done_len, prev, copy_len);
    done_len += copy_len;
  }
  ret = 1;
  err:
  OPENSSL_cleanse(prev, (sizeof((prev))));
  HMAC_CTX_free(hmac);
  return ret;
}

c_fn static int prov_tls13_hkdf_expand(const EVP_MD * md, const unsigned char * key, size_t keylen, const unsigned char * prefix, size_t prefixlen, const unsigned char * label, size_t labellen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outlen) {
  size_t hkdflabellen;
  unsigned char hkdflabel[2048];
  WPACKET pkt;
  if (!WPACKET_init_static_len(&pkt, hkdflabel, (sizeof((hkdflabel))), 0) || !WPACKET_put_bytes__((&pkt), (outlen), 2) || !WPACKET_start_sub_packet_len__((&pkt), 1) || !WPACKET_memcpy(&pkt, prefix, prefixlen) || !WPACKET_memcpy(&pkt, label, labellen) || !WPACKET_close(&pkt) || !WPACKET_sub_memcpy__((&pkt), (data), ((data == ((void *)0)) ? 0 : datalen), 1) || !WPACKET_get_total_written(&pkt, &hkdflabellen) || !WPACKET_finish(&pkt)) {
    WPACKET_cleanup(&pkt);
    return 0;
  }
  return HKDF_Expand(md, key, keylen, hkdflabel, hkdflabellen, out, outlen);
}

c_fn static int prov_tls13_hkdf_generate_secret(OSSL_LIB_CTX * libctx, const EVP_MD * md, const unsigned char * prevsecret, size_t prevsecretlen, const unsigned char * insecret, size_t insecretlen, const unsigned char * prefix, size_t prefixlen, const unsigned char * label, size_t labellen, unsigned char * out, size_t outlen) {
  size_t mdlen;
  int ret;
  unsigned char preextractsec[64];
  static const unsigned char default_zeros[64];
  ret = EVP_MD_get_size(md);
  if (ret <= 0)
    return 0;
  mdlen = (size_t)ret;
  if (insecret == ((void *)0)) {
    insecret = default_zeros;
    insecretlen = mdlen;
  }
  if (prevsecret == ((void *)0)) {
    prevsecret = default_zeros;
    prevsecretlen = mdlen;
  } else {
    EVP_MD_CTX * mctx = EVP_MD_CTX_new();
    unsigned char hash[64];
    if (mctx == ((void *)0) || EVP_DigestInit_ex(mctx, md, ((void *)0)) <= 0 || EVP_DigestFinal_ex(mctx, hash, ((void *)0)) <= 0) {
      EVP_MD_CTX_free(mctx);
      return 0;
    }
    EVP_MD_CTX_free(mctx);
    if (!prov_tls13_hkdf_expand(md, prevsecret, prevsecretlen, prefix, prefixlen, label, labellen, hash, mdlen, preextractsec, mdlen))
      return 0;
    prevsecret = preextractsec;
    prevsecretlen = mdlen;
  }
  ret = HKDF_Extract(libctx, md, prevsecret, prevsecretlen, insecret, insecretlen, out, outlen);
  if (prevsecret == preextractsec)
    OPENSSL_cleanse(preextractsec, mdlen);
  return ret;
}

c_fn static int kdf_tls1_3_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_HKDF * ctx = (KDF_HKDF *)vctx;
  const EVP_MD * md;
  if (!ossl_prov_is_running() || !kdf_tls1_3_set_ctx_params(ctx, params))
    return 0;
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1028, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  switch (ctx->mode) {
  default:
    return 0;
  case 1:
    return prov_tls13_hkdf_generate_secret(ossl_prov_ctx_get0_libctx((ctx->provctx)), md, ctx->salt, ctx->salt_len, ctx->key, ctx->key_len, ctx->prefix, ctx->prefix_len, ctx->label, ctx->label_len, key, keylen);
  case 2:
    return prov_tls13_hkdf_expand(md, ctx->key, ctx->key_len, ctx->prefix, ctx->prefix_len, ctx->label, ctx->label_len, ctx->data, ctx->data_len, key, keylen);
  }
}

c_fn static int kdf_tls1_3_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  struct hkdf_all_set_ctx_params_st p;
  KDF_HKDF * ctx = vctx;
  if (ctx == ((void *)0) || !kdf_tls1_3_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (!hkdf_common_set_ctx_params(ctx, &p))
    return 0;
  if (ctx->mode == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1071, __func__), ERR_set_error)((57), (125), ((void *)0));
    return 0;
  }
  if (p.prefix != ((void *)0)) {
    CRYPTO_free(ctx->prefix, "providers/implementations/kdfs/hkdf.c", 1076);
    ctx->prefix = ((void *)0);
    if (!OSSL_PARAM_get_octet_string(p.prefix, (void * *)&ctx->prefix, 0, &ctx->prefix_len))
      return 0;
  }
  if (p.label != ((void *)0)) {
    CRYPTO_free(ctx->label, "providers/implementations/kdfs/hkdf.c", 1084);
    ctx->label = ((void *)0);
    if (!OSSL_PARAM_get_octet_string(p.label, (void * *)&ctx->label, 0, &ctx->label_len))
      return 0;
  }
  if (p.data != ((void *)0)) {
    CRYPTO_clear_free(ctx->data, ctx->data_len, "providers/implementations/kdfs/hkdf.c", 1092);
    ctx->data = ((void *)0);
    if (!OSSL_PARAM_get_octet_string(p.data, (void * *)&ctx->data, 0, &ctx->data_len))
      return 0;
  }
  if (p.cipher != ((void *)0)) {
    PROV_CIPHER pc = { 0 };
    const EVP_CIPHER * ciph;
    int clen;
    if (!ossl_prov_cipher_load(&pc, p.cipher, p.propq, ossl_prov_ctx_get0_libctx((ctx->provctx))))
      return 0;
    ciph = ossl_prov_cipher_cipher(&pc);
    clen = ciph != ((void *)0) ? EVP_CIPHER_get_key_length(ciph) : -1;
    if (clen < 0) {
      ossl_prov_cipher_reset(&pc);
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1124, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    CRYPTO_free(ctx->multi_cipher_name, "providers/implementations/kdfs/hkdf.c", 1127);
    ctx->multi_cipher_name = CRYPTO_strdup(EVP_CIPHER_get0_name(ciph), "providers/implementations/kdfs/hkdf.c", 1128);
    ctx->multi_cipher_keylen = (size_t)clen;
    ossl_prov_cipher_reset(&pc);
    if (ctx->multi_cipher_name == ((void *)0))
      return 0;
  }
  if (p.cipher_key_len != ((void *)0) && !OSSL_PARAM_get_size_t(p.cipher_key_len, &ctx->cipher_key_len))
    return 0;
  if (p.iv_len != ((void *)0) && !OSSL_PARAM_get_size_t(p.iv_len, &ctx->iv_len))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kdf_tls1_3_settable_ctx_params(void * ctx, void * provctx) {
  return kdf_tls1_3_set_ctx_params_list;
}

c_fn static void kdf_tls1_3_multi_cleanup(KDF_HKDF * ctx) {
  CRYPTO_clear_free(ctx->multi.key, ctx->multi.key_len, "providers/implementations/kdfs/hkdf.c", 1153);
  CRYPTO_clear_free(ctx->multi.iv, ctx->multi.iv_len, "providers/implementations/kdfs/hkdf.c", 1154);
  CRYPTO_free(ctx->multi.cipher_key_type, "providers/implementations/kdfs/hkdf.c", 1155);
  memset(&ctx->multi, 0, (sizeof((ctx->multi))));
}

c_fn static int kdf_tls1_3_derive_multi(void * vctx, const OSSL_PARAM * params) {
  KDF_HKDF * ctx = (KDF_HKDF *)vctx;
  const EVP_MD * md;
  size_t cipher_key_len;
  kdf_tls1_3_multi_cleanup(ctx);
  if (!ossl_prov_is_running() || !kdf_tls1_3_set_ctx_params(ctx, params))
    return 0;
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1173, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  if (ctx->key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1177, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (ctx->mode != 2) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1181, __func__), ERR_set_error)((57), (125), ((void *)0));
    return 0;
  }
  cipher_key_len = ctx->cipher_key_len;
  if (ctx->multi_cipher_keylen != 0) {
    if (cipher_key_len == 0) {
      cipher_key_len = ctx->multi_cipher_keylen;
    } else
      if (cipher_key_len != ctx->multi_cipher_keylen) {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1194, __func__), ERR_set_error)(57, 105, "%s needs a %zu byte key, not %zu", ctx->multi_cipher_name, ctx->multi_cipher_keylen, cipher_key_len);
        return 0;
      }
  }
  if (cipher_key_len == 0 && ctx->iv_len == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1202, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  ctx->multi.cipher_key_type = CRYPTO_strdup(ossl_prov_cipher_skey_type(ctx->multi_cipher_name), "providers/implementations/kdfs/hkdf.c", 1206);
  if (ctx->multi.cipher_key_type == ((void *)0))
    goto err;
  if (cipher_key_len > 0) {
    ctx->multi.key = CRYPTO_zalloc(cipher_key_len, "providers/implementations/kdfs/hkdf.c", 1211);
    if (ctx->multi.key == ((void *)0))
      goto err;
    ctx->multi.key_len = cipher_key_len;
    if (!prov_tls13_hkdf_expand(md, ctx->key, ctx->key_len, ctx->prefix, ctx->prefix_len, (const unsigned char *)"key", 3, ((void *)0), 0, ctx->multi.key, ctx->multi.key_len))
      goto err;
  }
  if (ctx->iv_len > 0) {
    ctx->multi.iv = CRYPTO_zalloc(ctx->iv_len, "providers/implementations/kdfs/hkdf.c", 1226);
    if (ctx->multi.iv == ((void *)0))
      goto err;
    ctx->multi.iv_len = ctx->iv_len;
    if (!prov_tls13_hkdf_expand(md, ctx->key, ctx->key_len, ctx->prefix, ctx->prefix_len, (const unsigned char *)"iv", 2, ((void *)0), 0, ctx->multi.iv, ctx->multi.iv_len))
      goto err;
  }
  return 1;
  err:
  kdf_tls1_3_multi_cleanup(ctx);
  return 0;
}

c_fn static void * kdf_tls1_3_get_skey(void * vctx, const char * purpose, void * provctx, OSSL_FUNC_skeymgmt_import_fn * import) {
  KDF_HKDF * ctx = (KDF_HKDF *)vctx;
  OSSL_PARAM import_params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  if (ctx->multi.key == ((void *)0) || (strcmp(purpose, "client_key") != 0 && strcmp(purpose, "server_key") != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1256, __func__), ERR_set_error)((57), (115), ((void *)0));
    return ((void *)0);
  }
  import_params[0] = OSSL_PARAM_construct_octet_string("raw-bytes", ctx->multi.key, ctx->multi.key_len);
  return import(provctx, 2, import_params);
}

c_fn static int kdf_tls1_3_get_iv(void * vctx, const char * purpose, const unsigned char * * pIV, size_t * pIVlen) {
  KDF_HKDF * ctx = (KDF_HKDF *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx->multi.iv == ((void *)0) || (strcmp(purpose, "client_iv") != 0 && strcmp(purpose, "server_iv") != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hkdf.c", 1277, __func__), ERR_set_error)((57), (115), ((void *)0));
    return 0;
  }
  *pIV = ctx->multi.iv;
  *pIVlen = ctx->multi.iv_len;
  return 1;
}

c_global const OSSL_DISPATCH ossl_kdf_tls1_3_kdf_functions[13] = {
  { 1, (void (*)(void))kdf_hkdf_new }, { 2, (void (*)(void))kdf_hkdf_dup }, { 3, (void (*)(void))kdf_hkdf_free }, { 4, (void (*)(void))kdf_hkdf_reset }, { 5, (void (*)(void))kdf_tls1_3_derive }, { 8, (void (*)(void))kdf_tls1_3_settable_ctx_params }, { 11, (void (*)(void))kdf_tls1_3_set_ctx_params }, { 7, (void (*)(void))hkdf_gettable_ctx_params },
  { 10, (void (*)(void))hkdf_common_get_ctx_params }, { 14, (void (*)(void))kdf_tls1_3_derive_multi }, { 15, (void (*)(void))kdf_tls1_3_get_skey }, { 16, (void (*)(void))kdf_tls1_3_get_iv }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Hkdf
