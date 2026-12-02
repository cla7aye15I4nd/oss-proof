import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsSignature.RsaSig

open C99

c_tu_begin sourceTU "providers/implementations/signature/rsa_sig.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_item_st;

c_typedef struct ossl_item_st OSSL_ITEM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_item_st {
  unsigned int id;
  void * ptr;
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_signature_newctx_fn(void *, const char *);

c_typedef_fn int OSSL_FUNC_signature_sign_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_sign_message_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_sign_message_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_sign_message_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_message_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_message_final_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_verify_recover_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_recover_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_final_fn(void *, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_signature_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_signature_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_signature_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_signature_get_ctx_md_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_md_params_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_set_ctx_md_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_md_params_fn(void *);

c_typedef_fn const char * * OSSL_FUNC_signature_query_key_types_fn(void);

c_global extern const char *const OSSL_SIGNATURE_PARAM_algorithm_id;

c_global extern const char *const OSSL_SIGNATURE_PARAM_digest;

c_global extern const char *const OSSL_SIGNATURE_PARAM_mgf1_digest;

c_global extern const char *const OSSL_SIGNATURE_PARAM_mgf1_properties;

c_global extern const char *const OSSL_SIGNATURE_PARAM_pad_mode;

c_global extern const char *const OSSL_SIGNATURE_PARAM_properties;

c_global extern const char *const OSSL_SIGNATURE_PARAM_pss_saltlen;

c_global extern const char *const OSSL_SIGNATURE_PARAM_signature;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int RSA_bits(const RSA * rsa);

c_proto extern int RSA_size(const RSA * rsa);

c_proto extern int RSA_test_flags(const RSA * r, int flags);

c_proto extern int RSA_private_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto extern int RSA_public_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto extern void RSA_free(RSA * r);

c_proto extern int RSA_up_ref(RSA * r);

c_proto extern int RSA_sign(int type, const unsigned char * m, unsigned int m_length, unsigned char * sigret, unsigned int * siglen, RSA * rsa);

c_proto extern int RSA_verify(int type, const unsigned char * m, unsigned int m_length, const unsigned char * sigbuf, unsigned int siglen, RSA * rsa);

c_proto extern int RSA_sign_ASN1_OCTET_STRING(int type, const unsigned char * m, unsigned int m_length, unsigned char * sigret, unsigned int * siglen, RSA * rsa);

c_proto extern int RSA_X931_hash_id(int nid);

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto int EVP_MD_CTX_set_params(EVP_MD_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_MD_CTX_get_params(EVP_MD_CTX * ctx, OSSL_PARAM * params);

c_proto const OSSL_PARAM * EVP_MD_settable_ctx_params(const EVP_MD * md);

c_proto const OSSL_PARAM * EVP_MD_gettable_ctx_params(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestInit_ex2(EVP_MD_CTX * ctx, const EVP_MD * type, const OSSL_PARAM * params);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto int ossl_strtoint(const char * str, char * * endptr, int base, int * result);

c_struct rsa_pss_params_30_st {
  int hash_algorithm_nid;
  struct {
    int algorithm_nid;
    int hash_algorithm_nid;
  } mask_gen;
  int salt_len;
  int trailer_field;
};

c_typedef struct rsa_pss_params_30_st RSA_PSS_PARAMS_30;

c_proto RSA_PSS_PARAMS_30 * ossl_rsa_get0_pss_params_30(RSA * r);

c_proto int ossl_rsa_pss_params_30_set_defaults(RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_is_unrestricted(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_set_hashalg(RSA_PSS_PARAMS_30 * rsa_pss_params, int hashalg_nid);

c_proto int ossl_rsa_pss_params_30_set_maskgenhashalg(RSA_PSS_PARAMS_30 * rsa_pss_params, int maskgenhashalg_nid);

c_proto int ossl_rsa_pss_params_30_set_saltlen(RSA_PSS_PARAMS_30 * rsa_pss_params, int saltlen);

c_proto int ossl_rsa_pss_params_30_hashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_maskgenhashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_saltlen(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_verify_PKCS1_PSS_mgf1(RSA * rsa, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, const unsigned char * EM, int * sLenOut);

c_proto int ossl_rsa_padding_add_PKCS1_PSS_mgf1(RSA * rsa, unsigned char * EM, const unsigned char * mHash, const EVP_MD * Hash, const EVP_MD * mgf1Hash, int * sLenOut);

c_proto const char * ossl_rsa_oaeppss_nid2name(int md);

c_proto int ossl_rsa_verify(int dtype, const unsigned char * m, unsigned int m_len, unsigned char * rm, size_t * prm_len, const unsigned char * sigbuf, size_t siglen, RSA * rsa);

c_proto int ossl_prov_is_running(void);

c_fn static inline int ossl_param_is_empty(const OSSL_PARAM * params) {
  return params == ((void *)0) || params->key == ((void *)0);
}

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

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

c_proto int ossl_DER_w_algorithmIdentifier_RSA_PSS(WPACKET * pkt, int tag, int rsa_type, const RSA_PSS_PARAMS_30 * pss);

c_proto int ossl_DER_w_algorithmIdentifier_MDWithRSAEncryption(WPACKET * pkt, int tag, int mdnid);

c_proto int ossl_rsa_key_op_get_protect(const RSA * rsa, int operation, int * outprotect);

c_proto int ossl_digest_rsa_sign_get_md_nid(const EVP_MD * md);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_get_ctx_params_list[8] = { { (("algorithm-id")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pad-mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pad-mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct rsa_get_ctx_params_st {
  OSSL_PARAM * algid;
  OSSL_PARAM * digest;
  OSSL_PARAM * mgf1;
  OSSL_PARAM * pad;
  OSSL_PARAM * slen;
};

c_pp "__attribute__((unused))"
c_fn static int rsa_get_ctx_params_decoder(const OSSL_PARAM * p, struct rsa_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_algorithm_id ? 2481 : s == OSSL_SIGNATURE_PARAM_digest ? 1366 : s == OSSL_SIGNATURE_PARAM_mgf1_digest ? 2780 : s == OSSL_SIGNATURE_PARAM_pad_mode ? 3528 : s == OSSL_SIGNATURE_PARAM_pss_saltlen ? 3770 : -1) {
        default:
          break;
        case 2481:
          goto ossl_signature_param_algorithm_id;
        case 1366:
          goto ossl_signature_param_digest;
        case 2780:
          goto ossl_signature_param_mgf1_digest;
        case 3528:
          goto ossl_signature_param_pad_mode;
        case 3770:
          goto ossl_signature_param_pss_saltlen;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        if (__builtin_expect(!!(strcmp("lgorithm-id", s + 1) == 0), 1)) {
          ossl_signature_param_algorithm_id:
          if (__builtin_expect(!!(r->algid != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 107, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->algid = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_signature_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 119, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 'm':
        if (__builtin_expect(!!(strcmp("gf1-digest", s + 1) == 0), 1)) {
          ossl_signature_param_mgf1_digest:
          if (__builtin_expect(!!(r->mgf1 != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 145, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mgf1 = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("ad-mode", s + 1) == 0), 1)) {
          ossl_signature_param_pad_mode:
          if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 157, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pad = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("altlen", s + 1) == 0), 1)) {
          ossl_signature_param_pss_saltlen:
          if (__builtin_expect(!!(r->slen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 169, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->slen = (OSSL_PARAM *)p;
        }
      break;
      case 'v':
        break;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_set_ctx_params_list[9] = {
  { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pad-mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pad-mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf1-properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct rsa_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * mgf1;
  OSSL_PARAM * mgf1pq;
  OSSL_PARAM * pad;
  OSSL_PARAM * propq;
  OSSL_PARAM * slen;
};

c_pp "__attribute__((unused))"
c_fn static int rsa_set_ctx_params_decoder(const OSSL_PARAM * p, struct rsa_set_ctx_params_st * r, int * count) {
  const char * s;
  *count = 0;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_digest ? 1366 : s == OSSL_SIGNATURE_PARAM_mgf1_digest ? 2780 : s == OSSL_SIGNATURE_PARAM_mgf1_properties ? 1594 : s == OSSL_SIGNATURE_PARAM_pad_mode ? 3528 : s == OSSL_SIGNATURE_PARAM_properties ? 1599 : s == OSSL_SIGNATURE_PARAM_pss_saltlen ? 3770 : -1) {
        default:
          break;
        case 1366:
          goto ossl_signature_param_digest;
        case 2780:
          goto ossl_signature_param_mgf1_digest;
        case 1594:
          goto ossl_signature_param_mgf1_properties;
        case 3528:
          goto ossl_signature_param_pad_mode;
        case 1599:
          goto ossl_signature_param_properties;
        case 3770:
          goto ossl_signature_param_pss_saltlen;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        switch (s[1]) {
        default:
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
                    ossl_signature_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 354, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                  ++*count;
                  r->digest = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'k':
        break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'g':
          switch (s[2]) {
          default:
            break;
          case 'f':
            switch (s[3]) {
            default:
              break;
            case '1':
              switch (s[4]) {
              default:
                break;
              case '-':
                switch (s[5]) {
                default:
                  break;
                case 'd':
                  if (__builtin_expect(!!(strcmp("igest", s + 6) == 0), 1)) {
                    ossl_signature_param_mgf1_digest:
                    if (__builtin_expect(!!(r->mgf1 != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 407, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    ++*count;
                    r->mgf1 = (OSSL_PARAM *)p;
                  }
                break;
                case 'p':
                  if (__builtin_expect(!!(strcmp("roperties", s + 6) == 0), 1)) {
                    ossl_signature_param_mgf1_properties:
                    if (__builtin_expect(!!(r->mgf1pq != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 420, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    ++*count;
                    r->mgf1pq = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("d-mode", s + 2) == 0), 1)) {
            ossl_signature_param_pad_mode:
            if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 442, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            ++*count;
            r->pad = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("operties", s + 2) == 0), 1)) {
            ossl_signature_param_properties:
            if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 455, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            ++*count;
            r->propq = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'r':
        break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("ltlen", s + 2) == 0), 1)) {
            ossl_signature_param_pss_saltlen:
            if (__builtin_expect(!!(r->slen != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 488, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            ++*count;
            r->slen = (OSSL_PARAM *)p;
          }
        break;
        case 'i':
          break;
        }
      break;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_set_ctx_params_no_digest_list[7] = { { (("pad-mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pad-mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf1-properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int rsa_set_ctx_params_no_digest_decoder(const OSSL_PARAM * p, struct rsa_set_ctx_params_st * r, int * count) {
  const char * s;
  *count = 0;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_mgf1_digest ? 2780 : s == OSSL_SIGNATURE_PARAM_mgf1_properties ? 1594 : s == OSSL_SIGNATURE_PARAM_pad_mode ? 3528 : s == OSSL_SIGNATURE_PARAM_pss_saltlen ? 3770 : -1) {
        default:
          break;
        case 2780:
          goto ossl_signature_param_mgf1_digest;
        case 1594:
          goto ossl_signature_param_mgf1_properties;
        case 3528:
          goto ossl_signature_param_pad_mode;
        case 3770:
          goto ossl_signature_param_pss_saltlen;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        break;
      case 'k':
        break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'g':
          switch (s[2]) {
          default:
            break;
          case 'f':
            switch (s[3]) {
            default:
              break;
            case '1':
              switch (s[4]) {
              default:
                break;
              case '-':
                switch (s[5]) {
                default:
                  break;
                case 'd':
                  if (__builtin_expect(!!(strcmp("igest", s + 6) == 0), 1)) {
                    ossl_signature_param_mgf1_digest:
                    if (__builtin_expect(!!(r->mgf1 != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 679, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    ++*count;
                    r->mgf1 = (OSSL_PARAM *)p;
                  }
                break;
                case 'p':
                  if (__builtin_expect(!!(strcmp("roperties", s + 6) == 0), 1)) {
                    ossl_signature_param_mgf1_properties:
                    if (__builtin_expect(!!(r->mgf1pq != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 692, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    ++*count;
                    r->mgf1pq = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("ad-mode", s + 1) == 0), 1)) {
          ossl_signature_param_pad_mode:
          if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 710, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          ++*count;
          r->pad = (OSSL_PARAM *)p;
        }
      break;
      case 'r':
        break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("ltlen", s + 2) == 0), 1)) {
            ossl_signature_param_pss_saltlen:
            if (__builtin_expect(!!(r->slen != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 742, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            ++*count;
            r->slen = (OSSL_PARAM *)p;
          }
        break;
        case 'i':
          break;
        }
      break;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_sigalg_set_ctx_params_list[2] = { { (("signature")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct rsa_sigalg_set_ctx_params_st {
  OSSL_PARAM * sig;
};

c_pp "__attribute__((unused))"
c_fn static int rsa_sigalg_set_ctx_params_decoder(const OSSL_PARAM * p, struct rsa_sigalg_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_signature ? 3508 : -1) {
        default:
          break;
        case 3508:
          goto ossl_signature_param_signature;
        }
      if (__builtin_expect(!!(strcmp("signature", s + 0) == 0), 1)) {
        ossl_signature_param_signature:
        if (__builtin_expect(!!(r->sig != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/signature/rsa_sig.inc", 809, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->sig = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void * rsa_newctx(void * arg0, const char * arg1);

c_proto static int rsa_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_verify_recover_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sign(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int rsa_signverify_message_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int rsa_sign_message_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int rsa_verify(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4);

c_proto static int rsa_verify_recover(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int rsa_verify_message_final(void * arg0);

c_proto static int rsa_digest_sign_init(void * arg0, const char * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int rsa_digest_sign_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int rsa_digest_sign_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int rsa_digest_verify_init(void * arg0, const char * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int rsa_digest_verify_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int rsa_digest_verify_final(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static void rsa_freectx(void * arg0);

c_proto static void * rsa_dupctx(void * arg0);

c_proto static const char * * rsa_sigalg_query_key_types(void);

c_proto static int rsa_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsa_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int rsa_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsa_settable_ctx_params(void * arg0, void * arg1);

c_proto static int rsa_get_ctx_md_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsa_gettable_ctx_md_params(void * arg0);

c_proto static int rsa_set_ctx_md_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsa_settable_ctx_md_params(void * arg0);

c_proto static int rsa_sigalg_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsa_sigalg_settable_ctx_params(void * arg0, void * arg1);

c_global static OSSL_ITEM padding_item[5] = { { 1, "pkcs1" }, { 3, "none" }, { 5, "x931" }, { 6, "pss" }, { 0, ((void *)0) } };

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  char * propq;
  RSA * rsa;
  int operation;
  unsigned int flag_sigalg : 1;
  unsigned int flag_allow_md : 1;
  unsigned int mgf1_md_set : 1;
  unsigned int flag_allow_update : 1;
  unsigned int flag_allow_final : 1;
  unsigned int flag_allow_oneshot : 1;
  EVP_MD * md;
  EVP_MD_CTX * mdctx;
  int mdnid;
  char mdname[50];
  int pad_mode;
  EVP_MD * mgf1_md;
  int mgf1_mdnid;
  char mgf1_mdname[50];
  int saltlen;
  int min_saltlen;
  unsigned char * sig;
  size_t siglen;
  unsigned char * tbuf;
} PROV_RSA_CTX;

c_fn static int rsa_get_md_size(const PROV_RSA_CTX * prsactx) {
  int md_size;
  if (prsactx->md != ((void *)0)) {
    md_size = EVP_MD_get_size(prsactx->md);
    if (md_size <= 0)
      return 0;
    return md_size;
  }
  return 0;
}

c_fn static int rsa_check_padding(const PROV_RSA_CTX * prsactx, const char * mdname, const char * mgf1_mdname, int mdnid) {
  switch (prsactx->pad_mode) {
  case 3:
    if (mdname != ((void *)0) || mdnid != 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 189, __func__), ERR_set_error)((57), (168), ((void *)0));
      return 0;
    }
  break;
  case 5:
    if (RSA_X931_hash_id(mdnid) == -1) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 195, __func__), ERR_set_error)((57), (170), ((void *)0));
      return 0;
    }
  break;
  case 6:
    if ((prsactx->min_saltlen != -1))
      if ((mdname != ((void *)0) && !EVP_MD_is_a(prsactx->md, mdname)) || (mgf1_mdname != ((void *)0) && !EVP_MD_is_a(prsactx->mgf1_md, mgf1_mdname))) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 204, __func__), ERR_set_error)((57), (174), ((void *)0));
        return 0;
      }
  break;
  default:
    break;
  }
  return 1;
}

c_fn static int rsa_check_parameters(PROV_RSA_CTX * prsactx, int min_saltlen) {
  if (prsactx->pad_mode == 6) {
    int max_saltlen;
    max_saltlen = RSA_size(prsactx->rsa) - EVP_MD_get_size(prsactx->md);
    if ((RSA_bits(prsactx->rsa) & 7) == 1)
      max_saltlen.-;
    if (min_saltlen < 0 || min_saltlen > max_saltlen) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 225, __func__), ERR_set_error)((57), (112), ((void *)0));
      return 0;
    }
    prsactx->min_saltlen = min_saltlen;
  }
  return 1;
}

c_fn static void * rsa_newctx(void * provctx, const char * propq) {
  PROV_RSA_CTX * prsactx = ((void *)0);
  char * propq_copy = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((prsactx = CRYPTO_zalloc((sizeof(PROV_RSA_CTX)), "providers/implementations/signature/rsa_sig.c", 247)) == ((void *)0) || (propq != ((void *)0) && (propq_copy = CRYPTO_strdup(propq, "providers/implementations/signature/rsa_sig.c", 249)) == ((void *)0))) {
    CRYPTO_free(prsactx, "providers/implementations/signature/rsa_sig.c", 250);
    return ((void *)0);
  }
  prsactx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  prsactx->flag_allow_md = 1;
  prsactx->propq = propq_copy;
  prsactx->saltlen = -4;
  prsactx->min_saltlen = -1;
  return prsactx;
}

c_fn static int rsa_pss_compute_saltlen(PROV_RSA_CTX * ctx) {
  int saltlen = ctx->saltlen;
  int saltlenMax = -1;
  if (saltlen == -1) {
    if ((saltlen = EVP_MD_get_size(ctx->md)) <= 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 281, __func__), ERR_set_error)((57), (122), ((void *)0));
      return -1;
    }
  } else
    if (saltlen == -4) {
      saltlen = -3;
      if ((saltlenMax = EVP_MD_get_size(ctx->md)) <= 0) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 287, __func__), ERR_set_error)((57), (122), ((void *)0));
        return -1;
      }
    }
  if (saltlen == -3 || saltlen == -2) {
    int mdsize;
    int rsasize;
    if ((mdsize = EVP_MD_get_size(ctx->md)) <= 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 295, __func__), ERR_set_error)((57), (122), ((void *)0));
      return -1;
    }
    if ((rsasize = RSA_size(ctx->rsa)) <= 2 || rsasize - 2 < mdsize) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 299, __func__), ERR_set_error)((57), (158), ((void *)0));
      return -1;
    }
    saltlen = rsasize - mdsize - 2;
    if ((RSA_bits(ctx->rsa) & 7) == 1)
      saltlen.-;
    if (saltlenMax >= 0 && saltlen > saltlenMax)
      saltlen = saltlenMax;
  }
  if (saltlen < 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 309, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  } else
    if (saltlen < ctx->min_saltlen) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 312, __func__), ERR_set_error)(57, 172, "minimum salt length: %d, actual salt length: %d", ctx->min_saltlen, saltlen);
      return -1;
    }
  return saltlen;
}

c_fn static unsigned char * rsa_generate_signature_aid(PROV_RSA_CTX * ctx, unsigned char * aid_buf, size_t buf_len, size_t * aid_len) {
  WPACKET pkt;
  unsigned char * aid = ((void *)0);
  int saltlen;
  RSA_PSS_PARAMS_30 pss_params;
  int ret;
  if (!WPACKET_init_der(&pkt, aid_buf, buf_len)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 332, __func__), ERR_set_error)((57), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  switch (ctx->pad_mode) {
  case 1:
    ret = ossl_DER_w_algorithmIdentifier_MDWithRSAEncryption(&pkt, -1, ctx->mdnid);
  if (ret > 0) {
    break;
  } else
    if (ret == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 344, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto cleanup;
    }
  (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 347, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "Algorithm ID generation - md NID: %d", ctx->mdnid);
  goto cleanup;
  case 6:
    saltlen = rsa_pss_compute_saltlen(ctx);
  if (saltlen < 0)
    goto cleanup;
  if (!ossl_rsa_pss_params_30_set_defaults(&pss_params) || !ossl_rsa_pss_params_30_set_hashalg(&pss_params, ctx->mdnid) || !ossl_rsa_pss_params_30_set_maskgenhashalg(&pss_params, ctx->mgf1_mdnid) || !ossl_rsa_pss_params_30_set_saltlen(&pss_params, saltlen) || !ossl_DER_w_algorithmIdentifier_RSA_PSS(&pkt, -1, 4096, &pss_params)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 363, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto cleanup;
  }
  break;
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 368, __func__), ERR_set_error)(57, (268 | (2 << 18L)), "Algorithm ID generation - pad mode: %d", ctx->pad_mode);
  goto cleanup;
  }
  if (WPACKET_finish(&pkt)) {
    WPACKET_get_total_written(&pkt, aid_len);
    aid = WPACKET_get_curr(&pkt);
  }
  cleanup:
  WPACKET_cleanup(&pkt);
  return aid;
}

c_fn static int rsa_setup_md(PROV_RSA_CTX * ctx, const char * mdname, const char * mdprops, const char * desc) {
  EVP_MD * md = ((void *)0);
  if (mdprops == ((void *)0))
    mdprops = ctx->propq;
  if (mdname != ((void *)0)) {
    int md_nid;
    size_t mdname_len = strlen(mdname);
    md = EVP_MD_fetch(ctx->libctx, mdname, mdprops);
    if (md == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 397, __func__), ERR_set_error)(57, 122, "%s could not be fetched", mdname);
      goto err;
    }
    md_nid = ossl_digest_rsa_sign_get_md_nid(md);
    if (md_nid == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 403, __func__), ERR_set_error)(57, 174, "digest=%s", mdname);
      goto err;
    }
    if (EVP_MD_xof(md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 414, __func__), ERR_set_error)((57), (183), ((void *)0));
      goto err;
    }
    if (!rsa_check_padding(ctx, mdname, ((void *)0), md_nid))
      goto err;
    if (mdname_len >= (sizeof((ctx->mdname)))) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 436, __func__), ERR_set_error)(57, 122, "%s exceeds name buffer length", mdname);
      goto err;
    }
    if (!ctx->flag_allow_md) {
      if (ctx->mdname[0] != '\x00' && !EVP_MD_is_a(md, ctx->mdname)) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 443, __func__), ERR_set_error)(57, 174, "digest %s != %s", mdname, ctx->mdname);
        goto err;
      }
      EVP_MD_free(md);
      return 1;
    }
    if (!ctx->mgf1_md_set) {
      if (!EVP_MD_up_ref(md)) {
        goto err;
      }
      EVP_MD_free(ctx->mgf1_md);
      ctx->mgf1_md = md;
      ctx->mgf1_mdnid = md_nid;
      OPENSSL_strlcpy(ctx->mgf1_mdname, mdname, (sizeof((ctx->mgf1_mdname))));
    }
    EVP_MD_CTX_free(ctx->mdctx);
    EVP_MD_free(ctx->md);
    ctx->mdctx = ((void *)0);
    ctx->md = md;
    ctx->mdnid = md_nid;
    OPENSSL_strlcpy(ctx->mdname, mdname, (sizeof((ctx->mdname))));
  }
  return 1;
  err:
  EVP_MD_free(md);
  return 0;
}

c_fn static int rsa_setup_mgf1_md(PROV_RSA_CTX * ctx, const char * mdname, const char * mdprops) {
  size_t len;
  EVP_MD * md = ((void *)0);
  int mdnid;
  if (mdprops == ((void *)0))
    mdprops = ctx->propq;
  if ((md = EVP_MD_fetch(ctx->libctx, mdname, mdprops)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 487, __func__), ERR_set_error)(57, 122, "%s could not be fetched", mdname);
    return 0;
  }
  if ((mdnid = ossl_digest_rsa_sign_get_md_nid(md)) <= 0 || !rsa_check_padding(ctx, ((void *)0), mdname, mdnid)) {
    if (mdnid <= 0)
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 495, __func__), ERR_set_error)(57, 174, "digest=%s", mdname);
    EVP_MD_free(md);
    return 0;
  }
  len = OPENSSL_strlcpy(ctx->mgf1_mdname, mdname, (sizeof((ctx->mgf1_mdname))));
  if (len >= (sizeof((ctx->mgf1_mdname)))) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 502, __func__), ERR_set_error)(57, 122, "%s exceeds name buffer length", mdname);
    EVP_MD_free(md);
    return 0;
  }
  EVP_MD_free(ctx->mgf1_md);
  ctx->mgf1_md = md;
  ctx->mgf1_mdnid = mdnid;
  ctx->mgf1_md_set = 1;
  return 1;
}

c_fn static int rsa_signverify_init(PROV_RSA_CTX * prsactx, void * vrsa, OSSL_FUNC_signature_set_ctx_params_fn * set_ctx_params, const OSSL_PARAM * params, int operation, const char * desc) {
  int protect;
  if (!ossl_prov_is_running() || prsactx == ((void *)0))
    return 0;
  if (vrsa == ((void *)0) && prsactx->rsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 527, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (vrsa != ((void *)0)) {
    if (!RSA_up_ref(vrsa))
      return 0;
    RSA_free(prsactx->rsa);
    prsactx->rsa = vrsa;
  }
  if (!ossl_rsa_key_op_get_protect(prsactx->rsa, operation, &protect))
    return 0;
  prsactx->operation = operation;
  prsactx->flag_allow_update = 1;
  prsactx->flag_allow_final = 1;
  prsactx->flag_allow_oneshot = 1;
  prsactx->saltlen = -4;
  prsactx->min_saltlen = -1;
  switch (RSA_test_flags(prsactx->rsa, 61440)) {
  case 0:
    prsactx->pad_mode = 1;
  break;
  case 4096:
    prsactx->pad_mode = 6;
  {
    const RSA_PSS_PARAMS_30 * pss = ossl_rsa_get0_pss_params_30(prsactx->rsa);
    if (!ossl_rsa_pss_params_30_is_unrestricted(pss)) {
      int md_nid = ossl_rsa_pss_params_30_hashalg(pss);
      int mgf1md_nid = ossl_rsa_pss_params_30_maskgenhashalg(pss);
      int min_saltlen = ossl_rsa_pss_params_30_saltlen(pss);
      const char * mdname;
      const char * mgf1mdname;
      size_t len;
      mdname = ossl_rsa_oaeppss_nid2name(md_nid);
      mgf1mdname = ossl_rsa_oaeppss_nid2name(mgf1md_nid);
      if (mdname == ((void *)0)) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 570, __func__), ERR_set_error)(57, 122, "PSS restrictions lack hash algorithm");
        return 0;
      }
      if (mgf1mdname == ((void *)0)) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 575, __func__), ERR_set_error)(57, 122, "PSS restrictions lack MGF1 hash algorithm");
        return 0;
      }
      len = OPENSSL_strlcpy(prsactx->mdname, mdname, (sizeof((prsactx->mdname))));
      if (len >= (sizeof((prsactx->mdname)))) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 583, __func__), ERR_set_error)(57, 122, "hash algorithm name too long");
        return 0;
      }
      len = OPENSSL_strlcpy(prsactx->mgf1_mdname, mgf1mdname, (sizeof((prsactx->mgf1_mdname))));
      if (len >= (sizeof((prsactx->mgf1_mdname)))) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 590, __func__), ERR_set_error)(57, 122, "MGF1 hash algorithm name too long");
        return 0;
      }
      prsactx->saltlen = min_saltlen;
      if (!rsa_setup_mgf1_md(prsactx, mgf1mdname, prsactx->propq) || !rsa_setup_md(prsactx, mdname, prsactx->propq, desc) || !rsa_check_parameters(prsactx, min_saltlen))
        return 0;
    }
  }
  break;
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 606, __func__), ERR_set_error)((57), (178), ((void *)0));
  return 0;
  }
  if (!set_ctx_params(prsactx, params))
    return 0;
  return 1;
}

c_fn static int setup_tbuf(PROV_RSA_CTX * ctx) {
  if (ctx->tbuf != ((void *)0))
    return 1;
  if ((ctx->tbuf = CRYPTO_malloc(RSA_size(ctx->rsa), "providers/implementations/signature/rsa_sig.c", 626)) == ((void *)0))
    return 0;
  return 1;
}

c_fn static void clean_tbuf(PROV_RSA_CTX * ctx) {
  if (ctx->tbuf != ((void *)0))
    OPENSSL_cleanse(ctx->tbuf, RSA_size(ctx->rsa));
}

c_fn static void free_tbuf(PROV_RSA_CTX * ctx) {
  clean_tbuf(ctx);
  CRYPTO_free(ctx->tbuf, "providers/implementations/signature/rsa_sig.c", 640);
  ctx->tbuf = ((void *)0);
}

c_fn static int rsa_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  return rsa_signverify_init(prsactx, vrsa, rsa_set_ctx_params, params, (1 << 4), "RSA Sign Init");
}

c_fn static int rsa_sign_directly(PROV_RSA_CTX * prsactx, unsigned char * sig, size_t * siglen, size_t sigsize, const unsigned char * tbs, size_t tbslen) {
  int ret;
  size_t rsasize = RSA_size(prsactx->rsa);
  size_t mdsize = rsa_get_md_size(prsactx);
  if (!ossl_prov_is_running())
    return 0;
  if (sig == ((void *)0)) {
    *siglen = rsasize;
    return 1;
  }
  if (sigsize < rsasize) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 705, __func__), ERR_set_error)(57, 179, "is %zu, should be at least %zu", sigsize, rsasize);
    return 0;
  }
  if (mdsize != 0) {
    if (tbslen != mdsize) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 712, __func__), ERR_set_error)((57), (166), ((void *)0));
      return 0;
    }
    if (EVP_MD_is_a(prsactx->md, "MDC2")) {
      unsigned int sltmp;
      if (prsactx->pad_mode != 1) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 721, __func__), ERR_set_error)(57, 168, "only PKCS#1 padding supported with MDC2");
        return 0;
      }
      ret = RSA_sign_ASN1_OCTET_STRING(0, tbs, (unsigned int)tbslen, sig, &sltmp, prsactx->rsa);
      if (ret <= 0) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 729, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
        return 0;
      }
      ret = sltmp;
      goto end;
    }
    switch (prsactx->pad_mode) {
    case 5:
      if ((size_t)RSA_size(prsactx->rsa) < tbslen + 1) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 739, __func__), ERR_set_error)(57, 171, "RSA key size = %d, expected minimum = %d", RSA_size(prsactx->rsa), tbslen + 1);
        return 0;
      }
    if (!setup_tbuf(prsactx)) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 745, __func__), ERR_set_error)((57), ((57 | (2 << 18L))), ((void *)0));
      return 0;
    }
    memcpy(prsactx->tbuf, tbs, tbslen);
    prsactx->tbuf[tbslen] = RSA_X931_hash_id(prsactx->mdnid);
    ret = RSA_private_encrypt((int)(tbslen + 1), prsactx->tbuf, sig, prsactx->rsa, 5);
    clean_tbuf(prsactx);
    break;
    case 1:
      {
        unsigned int sltmp;
        ret = RSA_sign(prsactx->mdnid, tbs, (unsigned int)tbslen, sig, &sltmp, prsactx->rsa);
        if (ret <= 0) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 760, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
          return 0;
        }
        ret = sltmp;
      }
    break;
    case 6:
      {
        int saltlen;
        if ((prsactx->min_saltlen != -1)) {
          switch (prsactx->saltlen) {
          case -1:
            if (prsactx->min_saltlen > EVP_MD_get_size(prsactx->md)) {
              (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 774, __func__), ERR_set_error)(57, 172, "minimum salt length set to %d, but the digest only gives %d", prsactx->min_saltlen, EVP_MD_get_size(prsactx->md));
              return 0;
            }
          default:
            if (prsactx->saltlen >= 0 && prsactx->saltlen < prsactx->min_saltlen) {
              (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 786, __func__), ERR_set_error)(57, 172, "minimum salt length set to %d, but theactual salt length is only set to %d", prsactx->min_saltlen, prsactx->saltlen);
              return 0;
            }
          break;
          }
        }
        if (!setup_tbuf(prsactx))
          return 0;
        saltlen = prsactx->saltlen;
        if (!ossl_rsa_padding_add_PKCS1_PSS_mgf1(prsactx->rsa, prsactx->tbuf, tbs, prsactx->md, prsactx->mgf1_md, &saltlen)) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 804, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
          return 0;
        }
        ret = RSA_private_encrypt(RSA_size(prsactx->rsa), prsactx->tbuf, sig, prsactx->rsa, 3);
        clean_tbuf(prsactx);
      }
    break;
    default:
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 817, __func__), ERR_set_error)(57, 168, "Only X.931, PKCS#1 v1.5 or PSS padding allowed");
    return 0;
    }
  } else {
    ret = RSA_private_encrypt((int)tbslen, tbs, sig, prsactx->rsa, prsactx->pad_mode);
  }
  end:
  if (ret <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 830, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *siglen = ret;
  return 1;
}

c_fn static int rsa_signverify_message_update(void * vprsactx, const unsigned char * data, size_t datalen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx == ((void *)0) || prsactx->mdctx == ((void *)0))
    return 0;
  if (!prsactx->flag_allow_update) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 848, __func__), ERR_set_error)((57), (240), ((void *)0));
    return 0;
  }
  prsactx->flag_allow_oneshot = 0;
  return EVP_DigestUpdate(prsactx->mdctx, data, datalen);
}

c_fn static int rsa_sign_message_final(void * vprsactx, unsigned char * sig, size_t * siglen, size_t sigsize) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  unsigned char digest[64];
  unsigned int dlen = 0;
  if (!ossl_prov_is_running() || prsactx == ((void *)0))
    return 0;
  if (prsactx->mdctx == ((void *)0))
    return 0;
  if (!prsactx->flag_allow_final) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 868, __func__), ERR_set_error)((57), (237), ((void *)0));
    return 0;
  }
  if (sig != ((void *)0)) {
    if (!EVP_DigestFinal_ex(prsactx->mdctx, digest, &dlen))
      return 0;
    prsactx->flag_allow_update = 0;
    prsactx->flag_allow_oneshot = 0;
    prsactx->flag_allow_final = 0;
  }
  return rsa_sign_directly(prsactx, sig, siglen, sigsize, digest, dlen);
}

c_fn static int rsa_sign(void * vprsactx, unsigned char * sig, size_t * siglen, size_t sigsize, const unsigned char * tbs, size_t tbslen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (!ossl_prov_is_running() || prsactx == ((void *)0))
    return 0;
  if (!prsactx->flag_allow_oneshot) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 904, __func__), ERR_set_error)((57), (239), ((void *)0));
    return 0;
  }
  if (prsactx->operation == (1 << 14)) {
    if (sig == ((void *)0))
      return rsa_sign_message_final(prsactx, sig, siglen, sigsize);
    return rsa_signverify_message_update(prsactx, tbs, tbslen) && rsa_sign_message_final(prsactx, sig, siglen, sigsize);
  }
  return rsa_sign_directly(prsactx, sig, siglen, sigsize, tbs, tbslen);
}

c_fn static int rsa_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  return rsa_signverify_init(prsactx, vrsa, rsa_set_ctx_params, params, (1 << 6), "RSA VerifyRecover Init");
}

c_fn static int rsa_verify_recover(void * vprsactx, unsigned char * rout, size_t * routlen, size_t routsize, const unsigned char * sig, size_t siglen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  int ret;
  if (!ossl_prov_is_running())
    return 0;
  if (rout == ((void *)0)) {
    *routlen = RSA_size(prsactx->rsa);
    return 1;
  }
  if (prsactx->md != ((void *)0)) {
    switch (prsactx->pad_mode) {
    case 5:
      if (!setup_tbuf(prsactx))
        return 0;
    ret = RSA_public_decrypt((int)siglen, sig, prsactx->tbuf, prsactx->rsa, 5);
    if (ret <= 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 964, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
      return 0;
    }
    ret.-;
    if (prsactx->tbuf[ret] != RSA_X931_hash_id(prsactx->mdnid)) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 969, __func__), ERR_set_error)((57), (173), ((void *)0));
      return 0;
    }
    if (ret != EVP_MD_get_size(prsactx->md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 973, __func__), ERR_set_error)(57, 166, "Should be %d, but got %d", EVP_MD_get_size(prsactx->md), ret);
      return 0;
    }
    *routlen = ret;
    if (rout != prsactx->tbuf) {
      if (routsize < (size_t)ret) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 982, __func__), ERR_set_error)(57, 106, "buffer size is %d, should be %d", routsize, ret);
        return 0;
      }
      memcpy(rout, prsactx->tbuf, ret);
    }
    break;
    case 1:
      {
        int mdsize = EVP_MD_get_size(prsactx->md);
        size_t sltmp;
        if (mdsize <= 0) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 996, __func__), ERR_set_error)((57), (166), ((void *)0));
          return 0;
        }
        if (routsize < (size_t)mdsize) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1000, __func__), ERR_set_error)(57, 106, "buffer size is %d, should be %d", routsize, mdsize);
          return 0;
        }
        ret = ossl_rsa_verify(prsactx->mdnid, ((void *)0), 0, rout, &sltmp, sig, siglen, prsactx->rsa);
        if (ret <= 0) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1008, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
          return 0;
        }
        ret = (int)sltmp;
      }
    break;
    default:
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1015, __func__), ERR_set_error)(57, 168, "Only X.931 or PKCS#1 v1.5 padding allowed");
    return 0;
    }
  } else {
    int rsasize = RSA_size(prsactx->rsa);
    if (routsize < (size_t)rsasize) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1023, __func__), ERR_set_error)(57, 106, "buffer size is %d, should be %d", routsize, rsasize);
      return 0;
    }
    ret = RSA_public_decrypt((int)siglen, sig, rout, prsactx->rsa, prsactx->pad_mode);
    if (ret < 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1037, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  *routlen = ret;
  return 1;
}

c_fn static int rsa_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  return rsa_signverify_init(prsactx, vrsa, rsa_set_ctx_params, params, (1 << 5), "RSA Verify Init");
}

c_fn static int rsa_verify_directly(PROV_RSA_CTX * prsactx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  size_t rslen;
  if (!ossl_prov_is_running())
    return 0;
  if (prsactx->md != ((void *)0)) {
    switch (prsactx->pad_mode) {
    case 1:
      if (!RSA_verify(prsactx->mdnid, tbs, (unsigned int)tbslen, sig, (unsigned int)siglen, prsactx->rsa)) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1072, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
        return 0;
      }
    return 1;
    case 5:
      if (!setup_tbuf(prsactx))
        return 0;
    if (rsa_verify_recover(prsactx, prsactx->tbuf, &rslen, 0, sig, siglen) <= 0)
      return 0;
    break;
    case 6:
      {
        int ret;
        int saltlen;
        size_t mdsize;
        mdsize = rsa_get_md_size(prsactx);
        if (tbslen != mdsize) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1095, __func__), ERR_set_error)(57, 166, "Should be %d, but got %d", mdsize, tbslen);
          return 0;
        }
        if (!setup_tbuf(prsactx))
          return 0;
        ret = RSA_public_decrypt((int)siglen, sig, prsactx->tbuf, prsactx->rsa, 3);
        if (ret <= 0) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1106, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
          return 0;
        }
        saltlen = prsactx->saltlen;
        ret = ossl_rsa_verify_PKCS1_PSS_mgf1(prsactx->rsa, tbs, prsactx->md, prsactx->mgf1_md, prsactx->tbuf, &saltlen);
        if (ret <= 0) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1115, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
          return 0;
        }
        return 1;
      }
    default:
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1125, __func__), ERR_set_error)(57, 168, "Only X.931, PKCS#1 v1.5 or PSS padding allowed");
    return 0;
    }
  } else {
    int ret;
    if (!setup_tbuf(prsactx))
      return 0;
    ret = RSA_public_decrypt((int)siglen, sig, prsactx->tbuf, prsactx->rsa, prsactx->pad_mode);
    if (ret <= 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1137, __func__), ERR_set_error)((57), ((4 | (2 << 18L))), ((void *)0));
      return 0;
    }
    rslen = (size_t)ret;
  }
  if ((rslen != tbslen) || memcmp(tbs, prsactx->tbuf, rslen))
    return 0;
  return 1;
}

c_fn static int rsa_verify_set_sig(void * vprsactx, const unsigned char * sig, size_t siglen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  OSSL_PARAM params[2];
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_signature, (unsigned char *)sig, siglen);
  params[1] = OSSL_PARAM_construct_end();
  return rsa_sigalg_set_ctx_params(prsactx, params);
}

c_fn static int rsa_verify_message_final(void * vprsactx) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  unsigned char digest[64];
  unsigned int dlen = 0;
  if (!ossl_prov_is_running() || prsactx == ((void *)0))
    return 0;
  if (prsactx->mdctx == ((void *)0))
    return 0;
  if (!prsactx->flag_allow_final) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1172, __func__), ERR_set_error)((57), (237), ((void *)0));
    return 0;
  }
  if (!EVP_DigestFinal_ex(prsactx->mdctx, digest, &dlen))
    return 0;
  prsactx->flag_allow_update = 0;
  prsactx->flag_allow_final = 0;
  prsactx->flag_allow_oneshot = 0;
  return rsa_verify_directly(prsactx, prsactx->sig, prsactx->siglen, digest, dlen);
}

c_fn static int rsa_verify(void * vprsactx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (!ossl_prov_is_running() || prsactx == ((void *)0))
    return 0;
  if (!prsactx->flag_allow_oneshot) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1204, __func__), ERR_set_error)((57), (239), ((void *)0));
    return 0;
  }
  if (prsactx->operation == (1 << 15))
    return rsa_verify_set_sig(prsactx, sig, siglen) && rsa_signverify_message_update(prsactx, tbs, tbslen) && rsa_verify_message_final(prsactx);
  return rsa_verify_directly(prsactx, sig, siglen, tbs, tbslen);
}

c_fn static int rsa_digest_signverify_init(void * vprsactx, const char * mdname, void * vrsa, const OSSL_PARAM * params, int operation, const char * desc) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (!rsa_signverify_init(prsactx, vrsa, rsa_set_ctx_params, params, operation, desc))
    return 0;
  if (mdname != ((void *)0) && (mdname[0] == '\x00' || OPENSSL_strcasecmp(prsactx->mdname, mdname) != 0) && !rsa_setup_md(prsactx, mdname, prsactx->propq, desc))
    return 0;
  prsactx->flag_allow_md = 0;
  if (prsactx->mdctx == ((void *)0)) {
    prsactx->mdctx = EVP_MD_CTX_new();
    if (prsactx->mdctx == ((void *)0))
      goto error;
  }
  if (!EVP_DigestInit_ex2(prsactx->mdctx, prsactx->md, params))
    goto error;
  return 1;
  error:
  EVP_MD_CTX_free(prsactx->mdctx);
  prsactx->mdctx = ((void *)0);
  return 0;
}

c_fn static int rsa_digest_sign_init(void * vprsactx, const char * mdname, void * vrsa, const OSSL_PARAM * params) {
  if (!ossl_prov_is_running())
    return 0;
  return rsa_digest_signverify_init(vprsactx, mdname, vrsa, params, (1 << 14), "RSA Digest Sign Init");
}

c_fn static int rsa_digest_sign_update(void * vprsactx, const unsigned char * data, size_t datalen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx == ((void *)0))
    return 0;
  if (prsactx->flag_sigalg)
    return 0;
  return rsa_signverify_message_update(prsactx, data, datalen);
}

c_fn static int rsa_digest_sign_final(void * vprsactx, unsigned char * sig, size_t * siglen, size_t sigsize) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  int ok = 0;
  if (prsactx == ((void *)0))
    return 0;
  if (prsactx->flag_sigalg)
    return 0;
  if (rsa_sign_message_final(prsactx, sig, siglen, sigsize))
    ok = 1;
  prsactx->flag_allow_md = 1;
  return ok;
}

c_fn static int rsa_digest_verify_init(void * vprsactx, const char * mdname, void * vrsa, const OSSL_PARAM * params) {
  if (!ossl_prov_is_running())
    return 0;
  return rsa_digest_signverify_init(vprsactx, mdname, vrsa, params, (1 << 15), "RSA Digest Verify Init");
}

c_fn static int rsa_digest_verify_update(void * vprsactx, const unsigned char * data, size_t datalen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx == ((void *)0))
    return 0;
  if (prsactx->flag_sigalg)
    return 0;
  return rsa_signverify_message_update(prsactx, data, datalen);
}

c_fn static int rsa_digest_verify_final(void * vprsactx, const unsigned char * sig, size_t siglen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  int ok = 0;
  if (prsactx == ((void *)0))
    return 0;
  if (prsactx->flag_sigalg)
    return 0;
  if (rsa_verify_set_sig(prsactx, sig, siglen) && rsa_verify_message_final(vprsactx))
    ok = 1;
  prsactx->flag_allow_md = 1;
  return ok;
}

c_fn static void rsa_freectx(void * vprsactx) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx == ((void *)0))
    return;
  EVP_MD_CTX_free(prsactx->mdctx);
  EVP_MD_free(prsactx->md);
  EVP_MD_free(prsactx->mgf1_md);
  CRYPTO_free(prsactx->sig, "providers/implementations/signature/rsa_sig.c", 1356);
  CRYPTO_free(prsactx->propq, "providers/implementations/signature/rsa_sig.c", 1357);
  free_tbuf(prsactx);
  RSA_free(prsactx->rsa);
  CRYPTO_clear_free(prsactx, (sizeof((*prsactx))), "providers/implementations/signature/rsa_sig.c", 1361);
}

c_fn static void * rsa_dupctx(void * vprsactx) {
  PROV_RSA_CTX * srcctx = (PROV_RSA_CTX *)vprsactx;
  PROV_RSA_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/signature/rsa_sig.c", 1372);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  dstctx->rsa = ((void *)0);
  dstctx->md = ((void *)0);
  dstctx->mgf1_md = ((void *)0);
  dstctx->mdctx = ((void *)0);
  dstctx->tbuf = ((void *)0);
  dstctx->propq = ((void *)0);
  dstctx->sig = ((void *)0);
  if (srcctx->rsa != ((void *)0) && !RSA_up_ref(srcctx->rsa))
    goto err;
  dstctx->rsa = srcctx->rsa;
  if (srcctx->md != ((void *)0) && !EVP_MD_up_ref(srcctx->md))
    goto err;
  dstctx->md = srcctx->md;
  if (srcctx->mgf1_md != ((void *)0) && !EVP_MD_up_ref(srcctx->mgf1_md))
    goto err;
  dstctx->mgf1_md = srcctx->mgf1_md;
  if (srcctx->mdctx != ((void *)0)) {
    dstctx->mdctx = EVP_MD_CTX_new();
    if (dstctx->mdctx == ((void *)0) || !EVP_MD_CTX_copy_ex(dstctx->mdctx, srcctx->mdctx))
      goto err;
  }
  if (srcctx->propq != ((void *)0)) {
    dstctx->propq = CRYPTO_strdup(srcctx->propq, "providers/implementations/signature/rsa_sig.c", 1405);
    if (dstctx->propq == ((void *)0))
      goto err;
  }
  if (srcctx->sig != ((void *)0)) {
    dstctx->sig = CRYPTO_memdup((srcctx->sig), srcctx->siglen, "providers/implementations/signature/rsa_sig.c", 1411);
    if (dstctx->sig == ((void *)0))
      goto err;
  }
  return dstctx;
  err:
  rsa_freectx(dstctx);
  return ((void *)0);
}

c_fn static int rsa_get_ctx_params(void * vprsactx, OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  struct rsa_get_ctx_params_st p;
  if (prsactx == ((void *)0) || !rsa_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.algid != ((void *)0)) {
    unsigned char aid_buf[128];
    unsigned char * aid;
    size_t aid_len;
    aid = rsa_generate_signature_aid(prsactx, aid_buf, (sizeof((aid_buf))), &aid_len);
    if (aid == ((void *)0) || !OSSL_PARAM_set_octet_string(p.algid, aid, aid_len))
      return 0;
  }
  if (p.pad != ((void *)0)) {
    if (p.pad->data_type != 4) {
      if (!OSSL_PARAM_set_int(p.pad, prsactx->pad_mode))
        return 0;
    } else {
      int i;
      const char * word = ((void *)0);
      for (i = 0; padding_item[i].id != 0; i++) {
        if (prsactx->pad_mode == (int)padding_item[i].id) {
          word = padding_item[i].ptr;
          break;
        }
      }
      if (word != ((void *)0)) {
        if (!OSSL_PARAM_set_utf8_string(p.pad, word))
          return 0;
      } else {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1461, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      }
    }
  }
  if (p.digest != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.digest, prsactx->mdname))
    return 0;
  if (p.mgf1 != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.mgf1, prsactx->mgf1_mdname))
    return 0;
  if (p.slen != ((void *)0)) {
    if (p.slen->data_type != 4) {
      if (!OSSL_PARAM_set_int(p.slen, prsactx->saltlen))
        return 0;
    } else {
      const char * value = ((void *)0);
      switch (prsactx->saltlen) {
      case -1:
        value = "digest";
      break;
      case -3:
        value = "max";
      break;
      case -2:
        value = "auto";
      break;
      case -4:
        value = "auto-digestmax";
      break;
      default:
        {
          int len = snprintf(p.slen->data, p.slen->data_size, "%d", prsactx->saltlen);
          if (len <= 0 || (size_t)len >= p.slen->data_size)
            return 0;
          p.slen->return_size = len;
          break;
        }
      }
      if (value != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.slen, value))
        return 0;
    }
  }
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * rsa_gettable_ctx_params(void * vprsactx, void * provctx) {
  return rsa_get_ctx_params_list;
}

c_fn static int rsa_set_ctx_params(void * vprsactx, const OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  struct rsa_set_ctx_params_st p;
  int pad_mode;
  int saltlen;
  int count = 0;
  char mdname[50] = "";
  char * pmdname = ((void *)0);
  char mdprops[256] = "";
  char * pmdprops = ((void *)0);
  char mgf1mdname[50] = "";
  char * pmgf1mdname = ((void *)0);
  char mgf1mdprops[256] = "";
  char * pmgf1mdprops = ((void *)0);
  if (prsactx == ((void *)0))
    return 0;
  if (ossl_param_is_empty(params))
    return 1;
  if (prsactx->flag_allow_md) {
    if (!rsa_set_ctx_params_decoder(params, &p, &count))
      return 0;
  } else {
    if (!rsa_set_ctx_params_no_digest_decoder(params, &p, &count))
      return 0;
  }
  if (count == 0)
    return 1;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (!1)
    return 0;
  pad_mode = prsactx->pad_mode;
  saltlen = prsactx->saltlen;
  if (p.digest != ((void *)0)) {
    pmdname = mdname;
    if (!OSSL_PARAM_get_utf8_string(p.digest, &pmdname, (sizeof((mdname)))))
      return 0;
    if (p.propq != ((void *)0)) {
      pmdprops = mdprops;
      if (!OSSL_PARAM_get_utf8_string(p.propq, &pmdprops, (sizeof((mdprops)))))
        return 0;
    }
  }
  if (p.pad != ((void *)0)) {
    const char * err_extra_text = ((void *)0);
    if (p.pad->data_type != 4) {
      if (!OSSL_PARAM_get_int(p.pad, &pad_mode))
        return 0;
    } else {
      int i;
      if (p.pad->data == ((void *)0))
        return 0;
      for (i = 0; padding_item[i].id != 0; i++) {
        if (strcmp(p.pad->data, padding_item[i].ptr) == 0) {
          pad_mode = padding_item[i].id;
          break;
        }
      }
    }
    switch (pad_mode) {
    case 4:
      err_extra_text = "OAEP padding not allowed for signing / verifying";
    goto bad_pad;
    case 6:
      if ((prsactx->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15))) == 0) {
        err_extra_text = "PSS padding only allowed for sign and verify operations";
        goto bad_pad;
      }
    break;
    case 1:
      err_extra_text = "PKCS#1 padding not allowed with RSA-PSS";
    goto cont;
    case 3:
      err_extra_text = "No padding not allowed with RSA-PSS";
    goto cont;
    case 5:
      err_extra_text = "X.931 padding not allowed with RSA-PSS";
    cont:
    if (RSA_test_flags(prsactx->rsa, 61440) == 0)
      break;
    default:
      bad_pad:
      if (err_extra_text == ((void *)0))
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1670, __func__), ERR_set_error)((57), (165), ((void *)0));
      else
        (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1672, __func__), ERR_set_error)(57, 165, err_extra_text);
    return 0;
    }
  }
  if (p.slen != ((void *)0)) {
    if (pad_mode != 6) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1681, __func__), ERR_set_error)(57, 136, "PSS saltlen can only be specified if PSS padding has been specified first");
      return 0;
    }
    if (p.slen->data_type != 4) {
      if (!OSSL_PARAM_get_int(p.slen, &saltlen))
        return 0;
    } else {
      if (strcmp(p.slen->data, "digest") == 0)
        saltlen = -1;
      else
        if (strcmp(p.slen->data, "max") == 0)
          saltlen = -3;
        else
          if (strcmp(p.slen->data, "auto") == 0)
            saltlen = -2;
          else
            if (strcmp(p.slen->data, "auto-digestmax") == 0)
              saltlen = -4;
            else
              if (!ossl_strtoint(p.slen->data, ((void *)0), 10, &saltlen)) {
                (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1701, __func__), ERR_set_error)(57, 112, "invalid RSA-PSS saltlen value");
                return 0;
              }
    }
    if (saltlen < -4) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1713, __func__), ERR_set_error)((57), (112), ((void *)0));
      return 0;
    }
    if ((prsactx->min_saltlen != -1)) {
      switch (saltlen) {
      case -2:
      case -4:
        if ((prsactx->operation & ((1 << 5) | (1 << 15))) == 0) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1724, __func__), ERR_set_error)(57, 112, "Cannot use autodetected salt length");
          return 0;
        }
      break;
      case -1:
        if (prsactx->min_saltlen > EVP_MD_get_size(prsactx->md)) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1731, __func__), ERR_set_error)(57, 172, "Should be more than %d, but would be set to match digest size (%d)", prsactx->min_saltlen, EVP_MD_get_size(prsactx->md));
          return 0;
        }
      break;
      default:
        if (saltlen >= 0 && saltlen < prsactx->min_saltlen) {
          (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1742, __func__), ERR_set_error)(57, 172, "Should be more than %d, but would be set to %d", prsactx->min_saltlen, saltlen);
          return 0;
        }
      }
    }
  }
  if (p.mgf1 != ((void *)0)) {
    pmgf1mdname = mgf1mdname;
    if (!OSSL_PARAM_get_utf8_string(p.mgf1, &pmgf1mdname, (sizeof((mgf1mdname)))))
      return 0;
    if (p.mgf1pq != ((void *)0)) {
      pmgf1mdprops = mgf1mdprops;
      if (!OSSL_PARAM_get_utf8_string(p.mgf1pq, &pmgf1mdprops, (sizeof((mgf1mdprops)))))
        return 0;
    }
    if (pad_mode != 6) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1766, __func__), ERR_set_error)((57), (167), ((void *)0));
      return 0;
    }
  }
  prsactx->saltlen = saltlen;
  prsactx->pad_mode = pad_mode;
  if (prsactx->md == ((void *)0) && pmdname == ((void *)0) && pad_mode == 6)
    pmdname = "SHA1";
  if (pmgf1mdname != ((void *)0) && !rsa_setup_mgf1_md(prsactx, pmgf1mdname, pmgf1mdprops))
    return 0;
  if (pmdname != ((void *)0)) {
    if (!rsa_setup_md(prsactx, pmdname, pmdprops, "RSA Sign Set Ctx"))
      return 0;
  } else {
    if (!rsa_check_padding(prsactx, ((void *)0), ((void *)0), prsactx->mdnid))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * rsa_settable_ctx_params(void * vprsactx, void * provctx) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx != ((void *)0) && !prsactx->flag_allow_md)
    return rsa_set_ctx_params_no_digest_list;
  return rsa_set_ctx_params_list;
}

c_fn static int rsa_get_ctx_md_params(void * vprsactx, OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx->mdctx == ((void *)0))
    return 0;
  return EVP_MD_CTX_get_params(prsactx->mdctx, params);
}

c_fn static const OSSL_PARAM * rsa_gettable_ctx_md_params(void * vprsactx) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx->md == ((void *)0))
    return 0;
  return EVP_MD_gettable_ctx_params(prsactx->md);
}

c_fn static int rsa_set_ctx_md_params(void * vprsactx, const OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx->mdctx == ((void *)0))
    return 0;
  return EVP_MD_CTX_set_params(prsactx->mdctx, params);
}

c_fn static const OSSL_PARAM * rsa_settable_ctx_md_params(void * vprsactx) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx->md == ((void *)0))
    return 0;
  return EVP_MD_settable_ctx_params(prsactx->md);
}

c_global const OSSL_DISPATCH ossl_rsa_signature_functions[24] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sign_init }, { 3, (void (*)(void))rsa_sign }, { 4, (void (*)(void))rsa_verify_init }, { 5, (void (*)(void))rsa_verify }, { 6, (void (*)(void))rsa_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 8, (void (*)(void))rsa_digest_sign_init },
  { 9, (void (*)(void))rsa_digest_sign_update }, { 10, (void (*)(void))rsa_digest_sign_final }, { 12, (void (*)(void))rsa_digest_verify_init }, { 13, (void (*)(void))rsa_digest_verify_update }, { 14, (void (*)(void))rsa_digest_verify_final }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 18, (void (*)(void))rsa_get_ctx_params },
  { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_set_ctx_params }, { 21, (void (*)(void))rsa_settable_ctx_params }, { 22, (void (*)(void))rsa_get_ctx_md_params }, { 23, (void (*)(void))rsa_gettable_ctx_md_params }, { 24, (void (*)(void))rsa_set_ctx_md_params }, { 25, (void (*)(void))rsa_settable_ctx_md_params }, { 0, ((void *)0) }
};

c_fn static int rsa_sigalg_signverify_init(void * vprsactx, void * vrsa, OSSL_FUNC_signature_set_ctx_params_fn * set_ctx_params, const OSSL_PARAM * params, const char * mdname, int operation, int pad_mode, const char * desc) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (!ossl_prov_is_running())
    return 0;
  if (!rsa_signverify_init(prsactx, vrsa, set_ctx_params, params, operation, desc))
    return 0;
  if (prsactx->pad_mode == 6) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/rsa_sig.c", 1917, __func__), ERR_set_error)((57), (178), ((void *)0));
    return 0;
  }
  if (!rsa_setup_md(prsactx, mdname, ((void *)0), desc))
    return 0;
  prsactx->pad_mode = pad_mode;
  prsactx->flag_sigalg = 1;
  prsactx->flag_allow_md = 0;
  if (prsactx->mdctx == ((void *)0)) {
    prsactx->mdctx = EVP_MD_CTX_new();
    if (prsactx->mdctx == ((void *)0))
      goto error;
  }
  if (!EVP_DigestInit_ex2(prsactx->mdctx, prsactx->md, params))
    goto error;
  return 1;
  error:
  EVP_MD_CTX_free(prsactx->mdctx);
  prsactx->mdctx = ((void *)0);
  return 0;
}

c_fn static const char * * rsa_sigalg_query_key_types(void) {
  static const char * keytypes[2] = { "RSA", ((void *)0) };
  return keytypes;
}

c_fn static const OSSL_PARAM * rsa_sigalg_settable_ctx_params(void * vprsactx, void * provctx) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  if (prsactx != ((void *)0) && prsactx->operation == (1 << 15))
    return rsa_sigalg_set_ctx_params_list;
  return ((void *)0);
}

c_fn static int rsa_sigalg_set_ctx_params(void * vprsactx, const OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  struct rsa_sigalg_set_ctx_params_st p;
  if (prsactx == ((void *)0) || !rsa_sigalg_set_ctx_params_decoder(params, &p))
    return 0;
  if (prsactx->operation == (1 << 15)) {
    if (p.sig != ((void *)0)) {
      CRYPTO_free(prsactx->sig, "providers/implementations/signature/rsa_sig.c", 1972);
      prsactx->sig = ((void *)0);
      prsactx->siglen = 0;
      if (!OSSL_PARAM_get_octet_string(p.sig, (void * *)&prsactx->sig, 0, &prsactx->siglen))
        return 0;
    }
  }
  return 1;
}

c_proto static int rsa_ripemd160_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_ripemd160_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_ripemd160_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_ripemd160_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_ripemd160_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "RIPEMD160", (1 << 4), 1, desc);
}

c_fn static int rsa_ripemd160_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "RIPEMD160", (1 << 14), 1, desc);
}

c_fn static int rsa_ripemd160_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "RIPEMD160", (1 << 5), 1, desc);
}

c_fn static int rsa_ripemd160_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "RIPEMD160", (1 << 6), 1, desc);
}

c_fn static int rsa_ripemd160_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "RIPEMD160", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_ripemd160_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_ripemd160_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_ripemd160_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_ripemd160_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_ripemd160_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_ripemd160_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha1_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha1_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha1_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha1_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha1_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA1", (1 << 4), 1, desc);
}

c_fn static int rsa_sha1_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA1", (1 << 14), 1, desc);
}

c_fn static int rsa_sha1_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA1", (1 << 5), 1, desc);
}

c_fn static int rsa_sha1_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA1", (1 << 6), 1, desc);
}

c_fn static int rsa_sha1_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA1", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha1_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha1_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha1_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha1_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha1_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha1_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha224_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha224_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha224_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha224_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha224_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-224", (1 << 4), 1, desc);
}

c_fn static int rsa_sha224_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-224", (1 << 14), 1, desc);
}

c_fn static int rsa_sha224_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-224", (1 << 5), 1, desc);
}

c_fn static int rsa_sha224_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-224", (1 << 6), 1, desc);
}

c_fn static int rsa_sha224_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-224", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha224_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha224_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha224_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha224_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha224_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha224_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha256_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha256_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha256_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha256_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha256_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-256", (1 << 4), 1, desc);
}

c_fn static int rsa_sha256_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-256", (1 << 14), 1, desc);
}

c_fn static int rsa_sha256_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-256", (1 << 5), 1, desc);
}

c_fn static int rsa_sha256_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-256", (1 << 6), 1, desc);
}

c_fn static int rsa_sha256_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-256", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha256_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha256_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha256_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha256_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha256_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha256_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha384_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha384_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha384_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha384_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha384_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-384", (1 << 4), 1, desc);
}

c_fn static int rsa_sha384_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-384", (1 << 14), 1, desc);
}

c_fn static int rsa_sha384_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-384", (1 << 5), 1, desc);
}

c_fn static int rsa_sha384_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-384", (1 << 6), 1, desc);
}

c_fn static int rsa_sha384_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-384", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha384_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha384_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha384_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha384_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha384_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha384_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha512_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha512_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha512_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha512_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha512_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512", (1 << 4), 1, desc);
}

c_fn static int rsa_sha512_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512", (1 << 14), 1, desc);
}

c_fn static int rsa_sha512_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512", (1 << 5), 1, desc);
}

c_fn static int rsa_sha512_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512", (1 << 6), 1, desc);
}

c_fn static int rsa_sha512_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha512_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha512_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha512_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha512_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha512_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha512_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha512_224_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha512_224_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha512_224_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha512_224_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha512_224_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/224", (1 << 4), 1, desc);
}

c_fn static int rsa_sha512_224_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/224", (1 << 14), 1, desc);
}

c_fn static int rsa_sha512_224_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/224", (1 << 5), 1, desc);
}

c_fn static int rsa_sha512_224_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/224", (1 << 6), 1, desc);
}

c_fn static int rsa_sha512_224_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/224", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha512_224_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha512_224_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha512_224_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha512_224_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha512_224_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha512_224_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha512_256_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha512_256_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha512_256_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha512_256_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha512_256_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/256", (1 << 4), 1, desc);
}

c_fn static int rsa_sha512_256_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/256", (1 << 14), 1, desc);
}

c_fn static int rsa_sha512_256_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/256", (1 << 5), 1, desc);
}

c_fn static int rsa_sha512_256_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/256", (1 << 6), 1, desc);
}

c_fn static int rsa_sha512_256_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA2-512/256", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha512_256_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha512_256_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha512_256_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha512_256_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha512_256_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha512_256_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha3_224_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_224_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_224_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_224_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha3_224_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-224", (1 << 4), 1, desc);
}

c_fn static int rsa_sha3_224_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-224", (1 << 14), 1, desc);
}

c_fn static int rsa_sha3_224_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-224", (1 << 5), 1, desc);
}

c_fn static int rsa_sha3_224_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-224", (1 << 6), 1, desc);
}

c_fn static int rsa_sha3_224_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-224", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha3_224_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha3_224_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha3_224_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha3_224_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha3_224_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha3_224_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha3_256_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_256_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_256_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_256_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha3_256_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-256", (1 << 4), 1, desc);
}

c_fn static int rsa_sha3_256_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-256", (1 << 14), 1, desc);
}

c_fn static int rsa_sha3_256_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-256", (1 << 5), 1, desc);
}

c_fn static int rsa_sha3_256_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-256", (1 << 6), 1, desc);
}

c_fn static int rsa_sha3_256_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-256", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha3_256_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha3_256_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha3_256_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha3_256_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha3_256_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha3_256_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha3_384_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_384_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_384_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_384_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha3_384_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-384", (1 << 4), 1, desc);
}

c_fn static int rsa_sha3_384_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-384", (1 << 14), 1, desc);
}

c_fn static int rsa_sha3_384_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-384", (1 << 5), 1, desc);
}

c_fn static int rsa_sha3_384_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-384", (1 << 6), 1, desc);
}

c_fn static int rsa_sha3_384_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-384", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha3_384_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha3_384_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha3_384_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha3_384_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha3_384_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha3_384_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sha3_512_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_512_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_512_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sha3_512_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sha3_512_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-512", (1 << 4), 1, desc);
}

c_fn static int rsa_sha3_512_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-512", (1 << 14), 1, desc);
}

c_fn static int rsa_sha3_512_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-512", (1 << 5), 1, desc);
}

c_fn static int rsa_sha3_512_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-512", (1 << 6), 1, desc);
}

c_fn static int rsa_sha3_512_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SHA3-512", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sha3_512_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sha3_512_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sha3_512_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sha3_512_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sha3_512_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sha3_512_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int rsa_sm3_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sm3_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sm3_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_sm3_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int rsa_sm3_sign_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[21] = "RSA Sigalg Sign Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SM3", (1 << 4), 1, desc);
}

c_fn static int rsa_sm3_sign_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[29] = "RSA Sigalg Sign Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SM3", (1 << 14), 1, desc);
}

c_fn static int rsa_sm3_verify_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[23] = "RSA Sigalg Verify Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SM3", (1 << 5), 1, desc);
}

c_fn static int rsa_sm3_verify_recover_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Recover Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SM3", (1 << 6), 1, desc);
}

c_fn static int rsa_sm3_verify_message_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  static const char desc[31] = "RSA Sigalg Verify Message Init";
  return rsa_sigalg_signverify_init(vprsactx, vrsa, rsa_sigalg_set_ctx_params, params, "SM3", (1 << 15), 1, desc);
}

c_global const OSSL_DISPATCH ossl_rsa_sm3_signature_functions[21] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_sm3_sign_init }, { 3, (void (*)(void))rsa_sign }, { 27, (void (*)(void))rsa_sm3_sign_message_init }, { 28, (void (*)(void))rsa_signverify_message_update }, { 29, (void (*)(void))rsa_sign_message_final }, { 4, (void (*)(void))rsa_sm3_verify_init }, { 5, (void (*)(void))rsa_verify },
  { 30, (void (*)(void))rsa_sm3_verify_message_init }, { 31, (void (*)(void))rsa_signverify_message_update }, { 32, (void (*)(void))rsa_verify_message_final }, { 6, (void (*)(void))rsa_sm3_verify_recover_init }, { 7, (void (*)(void))rsa_verify_recover }, { 16, (void (*)(void))rsa_freectx }, { 17, (void (*)(void))rsa_dupctx }, { 26, (void (*)(void))rsa_sigalg_query_key_types },
  { 18, (void (*)(void))rsa_get_ctx_params }, { 19, (void (*)(void))rsa_gettable_ctx_params }, { 20, (void (*)(void))rsa_sigalg_set_ctx_params }, { 21, (void (*)(void))rsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsSignature.RsaSig
