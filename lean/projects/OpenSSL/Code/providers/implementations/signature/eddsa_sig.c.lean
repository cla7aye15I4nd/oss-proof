import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsSignature.EddsaSig

open C99

c_tu_begin sourceTU "providers/implementations/signature/eddsa_sig.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_signature_newctx_fn(void *, const char *);

c_typedef_fn int OSSL_FUNC_signature_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_sign_message_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_signature_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_signature_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_signature_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_params_fn(void *, void *);

c_typedef_fn const char * * OSSL_FUNC_signature_query_key_types_fn(void);

c_global extern const char *const OSSL_SIGNATURE_PARAM_algorithm_id;

c_global extern const char *const OSSL_SIGNATURE_PARAM_context_string;

c_global extern const char *const OSSL_SIGNATURE_PARAM_instance;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_Q_digest(OSSL_LIB_CTX * libctx, const char * name, const char * propq, const void * data, size_t datalen, unsigned char * md, size_t * mdlen);

c_proto int EVP_DigestFinalXOF(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int ossl_prov_is_running(void);

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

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

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_proto void ossl_ecx_key_free(ECX_KEY * key);

c_proto int ossl_ecx_key_up_ref(ECX_KEY * key);

c_proto int ossl_ed25519_sign(uint8_t * out_sig, const uint8_t * tbs, size_t tbs_len, const uint8_t * public_key, const uint8_t * private_key, const uint8_t dom2flag, const uint8_t phflag, const uint8_t csflag, const uint8_t * context, size_t context_len, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_ed25519_verify(const uint8_t * tbs, size_t tbs_len, const uint8_t * signature, const uint8_t * public_key, const uint8_t dom2flag, const uint8_t phflag, const uint8_t csflag, const uint8_t * context, size_t context_len, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_ed448_sign(OSSL_LIB_CTX * ctx, uint8_t * out_sig, const uint8_t * message, size_t message_len, const uint8_t * public_key, const uint8_t * private_key, const uint8_t * context, size_t context_len, const uint8_t phflag, const char * propq);

c_proto int ossl_ed448_verify(OSSL_LIB_CTX * ctx, const uint8_t * message, size_t message_len, const uint8_t * signature, const uint8_t * public_key, const uint8_t * context, size_t context_len, const uint8_t phflag, const char * propq);

c_proto int ossl_DER_w_algorithmIdentifier_ED25519(WPACKET * pkt, int cont, ECX_KEY * ec);

c_proto int ossl_DER_w_algorithmIdentifier_ED448(WPACKET * pkt, int cont, ECX_KEY * ec);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM eddsa_get_ctx_params_list[2] = { { (("algorithm-id")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct eddsa_get_ctx_params_st {
  OSSL_PARAM * id;
};

c_pp "__attribute__((unused))"
c_fn static int eddsa_get_ctx_params_decoder(const OSSL_PARAM * p, struct eddsa_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_algorithm_id ? 2481 : -1) {
        default:
          break;
        case 2481:
          goto ossl_signature_param_algorithm_id;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        if (__builtin_expect(!!(strcmp("lgorithm-id", s + 1) == 0), 1)) {
          ossl_signature_param_algorithm_id:
          if (__builtin_expect(!!(r->id != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/eddsa_sig.inc", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->id = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM eddsa_set_ctx_params_list[3] = { { (("instance")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("context-string")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct eddsa_set_ctx_params_st {
  OSSL_PARAM * ctx;
  OSSL_PARAM * inst;
};

c_pp "__attribute__((unused))"
c_fn static int eddsa_set_ctx_params_decoder(const OSSL_PARAM * p, struct eddsa_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_context_string ? 1863 : s == OSSL_SIGNATURE_PARAM_instance ? 3681 : -1) {
        default:
          break;
        case 1863:
          goto ossl_signature_param_context_string;
        case 3681:
          goto ossl_signature_param_instance;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ontext-string", s + 1) == 0), 1)) {
          ossl_signature_param_context_string:
          if (__builtin_expect(!!(r->ctx != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/eddsa_sig.inc", 137, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ctx = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nstance", s + 1) == 0), 1)) {
          ossl_signature_param_instance:
          if (__builtin_expect(!!(r->inst != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/eddsa_sig.inc", 149, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->inst = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM eddsa_set_variant_ctx_params_list[2] = { { (("context-string")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int eddsa_set_variant_ctx_params_decoder(const OSSL_PARAM * p, struct eddsa_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_context_string ? 1863 : -1) {
        default:
          break;
        case 1863:
          goto ossl_signature_param_context_string;
        }
      if (__builtin_expect(!!(strcmp("context-string", s + 0) == 0), 1)) {
        ossl_signature_param_context_string:
        if (__builtin_expect(!!(r->ctx != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/signature/eddsa_sig.inc", 197, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->ctx = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_enum ID_EdDSA_INSTANCE {
  ID_NOT_SET = 0,
  ID_Ed25519,
  ID_Ed25519ctx,
  ID_Ed25519ph,
  ID_Ed448,
  ID_Ed448ph
};

c_proto static void * ed25519_newctx(void * arg0, const char * arg1);

c_proto static void * ed448_newctx(void * arg0, const char * arg1);

c_proto static int ed25519_signverify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ed25519ph_signverify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ed25519ctx_signverify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ed448_signverify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ed448ph_signverify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ed25519_sign(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int ed448_sign(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int ed25519_verify(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4);

c_proto static int ed448_verify(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4);

c_proto static int ed25519_digest_signverify_init(void * arg0, const char * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int ed448_digest_signverify_init(void * arg0, const char * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int ed25519_digest_sign(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int ed448_digest_sign(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int ed25519_digest_verify(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4);

c_proto static int ed448_digest_verify(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4);

c_proto static void eddsa_freectx(void * arg0);

c_proto static void * eddsa_dupctx(void * arg0);

c_proto static const char * * ed25519_sigalg_query_key_types(void);

c_proto static const char * * ed448_sigalg_query_key_types(void);

c_proto static int eddsa_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * eddsa_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int eddsa_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * eddsa_settable_ctx_params(void * arg0, void * arg1);

c_proto static int eddsa_set_variant_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * eddsa_settable_variant_ctx_params(void * arg0, void * arg1);

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  ECX_KEY * key;
  unsigned char aid_buf[256];
  size_t aid_len;
  int instance_id;
  unsigned int instance_id_preset_flag : 1;
  unsigned int prehash_by_caller_flag : 1;
  unsigned int dom2_flag : 1;
  unsigned int prehash_flag : 1;
  unsigned int context_string_flag : 1;
  unsigned char context_string[255];
  size_t context_string_len;
} PROV_EDDSA_CTX;

c_fn static void * eddsa_newctx(void * provctx) {
  PROV_EDDSA_CTX * peddsactx;
  peddsactx = CRYPTO_zalloc((sizeof(PROV_EDDSA_CTX)), "providers/implementations/signature/eddsa_sig.c", 176);
  if (peddsactx == ((void *)0))
    return ((void *)0);
  peddsactx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  return peddsactx;
}

c_fn static void * ed448_newctx(void * provctx, const char * propq_unused) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return eddsa_newctx(provctx);
}

c_fn static void * ed25519_newctx(void * provctx, const char * propq_unused) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return eddsa_newctx(provctx);
}

c_fn static int eddsa_setup_instance(void * vpeddsactx, int instance_id, unsigned int instance_id_preset, unsigned int prehash_by_caller) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  switch (instance_id) {
  case ID_Ed25519:
    if (peddsactx->key->type != ECX_KEY_TYPE_ED25519)
      return 0;
  peddsactx->dom2_flag = 0;
  peddsactx->prehash_flag = 0;
  peddsactx->context_string_flag = 0;
  break;
  case ID_Ed25519ctx:
    if (peddsactx->key->type != ECX_KEY_TYPE_ED25519)
      return 0;
  peddsactx->dom2_flag = 1;
  peddsactx->prehash_flag = 0;
  peddsactx->context_string_flag = 1;
  break;
  case ID_Ed25519ph:
    if (peddsactx->key->type != ECX_KEY_TYPE_ED25519)
      return 0;
  peddsactx->dom2_flag = 1;
  peddsactx->prehash_flag = 1;
  peddsactx->context_string_flag = 0;
  break;
  case ID_Ed448:
    if (peddsactx->key->type != ECX_KEY_TYPE_ED448)
      return 0;
  peddsactx->prehash_flag = 0;
  peddsactx->context_string_flag = 0;
  break;
  case ID_Ed448ph:
    if (peddsactx->key->type != ECX_KEY_TYPE_ED448)
      return 0;
  peddsactx->prehash_flag = 1;
  peddsactx->context_string_flag = 0;
  break;
  default:
    return 0;
  }
  peddsactx->instance_id = instance_id;
  peddsactx->instance_id_preset_flag = instance_id_preset;
  peddsactx->prehash_by_caller_flag = prehash_by_caller;
  return 1;
}

c_fn static int eddsa_signverify_init(void * vpeddsactx, void * vedkey) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  ECX_KEY * edkey = (ECX_KEY *)vedkey;
  WPACKET pkt;
  int ret;
  unsigned char * aid = ((void *)0);
  if (!ossl_prov_is_running())
    return 0;
  if (edkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 277, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (!ossl_ecx_key_up_ref(edkey)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 282, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  peddsactx->instance_id_preset_flag = 0;
  peddsactx->dom2_flag = 0;
  peddsactx->prehash_flag = 0;
  peddsactx->context_string_flag = 0;
  peddsactx->context_string_len = 0;
  peddsactx->key = edkey;
  peddsactx->aid_len = 0;
  ret = WPACKET_init_der(&pkt, peddsactx->aid_buf, (sizeof((peddsactx->aid_buf))));
  switch (edkey->type) {
  case ECX_KEY_TYPE_ED25519:
    ret = ret && ossl_DER_w_algorithmIdentifier_ED25519(&pkt, -1, edkey);
  break;
  case ECX_KEY_TYPE_ED448:
    ret = ret && ossl_DER_w_algorithmIdentifier_ED448(&pkt, -1, edkey);
  break;
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 312, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  ossl_ecx_key_free(edkey);
  peddsactx->key = ((void *)0);
  WPACKET_cleanup(&pkt);
  return 0;
  }
  if (ret && WPACKET_finish(&pkt)) {
    WPACKET_get_total_written(&pkt, &peddsactx->aid_len);
    aid = WPACKET_get_curr(&pkt);
  }
  WPACKET_cleanup(&pkt);
  if (aid != ((void *)0) && peddsactx->aid_len != 0)
    memmove(peddsactx->aid_buf, aid, peddsactx->aid_len);
  return 1;
}

c_fn static int ed25519_signverify_message_init(void * vpeddsactx, void * vedkey, const OSSL_PARAM * params) {
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed25519, 1, 0) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed25519ph_signverify_message_init(void * vpeddsactx, void * vedkey, const OSSL_PARAM * params) {
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed25519ph, 1, 0) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed25519ph_signverify_init(void * vpeddsactx, void * vedkey, const OSSL_PARAM * params) {
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed25519ph, 1, 1) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed25519_signverify_init(void * vpeddsactx, void * vedkey, const OSSL_PARAM * params) {
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed25519, 0, 1) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed25519ctx_signverify_message_init(void * vpeddsactx, void * vedkey, const OSSL_PARAM * params) {
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed25519ctx, 1, 0) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed448_signverify_message_init(void * vpeddsactx, void * vedkey, const OSSL_PARAM * params) {
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed448, 1, 0) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed448ph_signverify_message_init(void * vpeddsactx, void * vedkey, const OSSL_PARAM * params) {
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed448ph, 1, 0) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed448ph_signverify_init(void * vpeddsactx, void * vedkey, const OSSL_PARAM * params) {
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed448ph, 1, 1) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed448_signverify_init(void * vpeddsactx, void * vedkey, const OSSL_PARAM * params) {
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed448, 0, 1) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed25519_sign(void * vpeddsactx, unsigned char * sigret, size_t * siglen, size_t sigsize, const unsigned char * tbs, size_t tbslen) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  const ECX_KEY * edkey = peddsactx->key;
  uint8_t md[64];
  size_t mdlen;
  if (!ossl_prov_is_running())
    return 0;
  if (sigret == ((void *)0)) {
    *siglen = 64;
    return 1;
  }
  if (sigsize < 64) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 434, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (edkey->privkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 438, __func__), ERR_set_error)((57), (221), ((void *)0));
    return 0;
  }
  if (peddsactx->prehash_flag) {
    if (!peddsactx->prehash_by_caller_flag) {
      if (!EVP_Q_digest(peddsactx->libctx, "SHA512", ((void *)0), tbs, tbslen, md, &mdlen) || mdlen != 64) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 467, __func__), ERR_set_error)((57), (241), ((void *)0));
        return 0;
      }
      tbs = md;
      tbslen = mdlen;
    } else
      if (tbslen != 64) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 473, __func__), ERR_set_error)((57), (166), ((void *)0));
        return 0;
      }
  } else
    if (peddsactx->prehash_by_caller_flag) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 479, __func__), ERR_set_error)((57), (243), ((void *)0));
      return 0;
    }
  if (ossl_ed25519_sign(sigret, tbs, tbslen, edkey->pubkey, edkey->privkey, peddsactx->dom2_flag, peddsactx->prehash_flag, peddsactx->context_string_flag, peddsactx->context_string, peddsactx->context_string_len, peddsactx->libctx, ((void *)0)) == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 488, __func__), ERR_set_error)((57), (175), ((void *)0));
    return 0;
  }
  *siglen = 64;
  return 1;
}

c_fn static int ed448_shake256(OSSL_LIB_CTX * libctx, const char * propq, const uint8_t * in, size_t inlen, uint8_t * out, size_t outlen) {
  int ret = 0;
  EVP_MD_CTX * hash_ctx = EVP_MD_CTX_new();
  EVP_MD * shake256 = EVP_MD_fetch(libctx, "SHAKE256", propq);
  if (hash_ctx == ((void *)0) || shake256 == ((void *)0))
    goto err;
  if (!EVP_DigestInit_ex(hash_ctx, shake256, ((void *)0)) || !EVP_DigestUpdate(hash_ctx, in, inlen) || !EVP_DigestFinalXOF(hash_ctx, out, outlen))
    goto err;
  ret = 1;
  err:
  EVP_MD_CTX_free(hash_ctx);
  EVP_MD_free(shake256);
  return ret;
}

c_fn static int ed448_sign(void * vpeddsactx, unsigned char * sigret, size_t * siglen, size_t sigsize, const unsigned char * tbs, size_t tbslen) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  const ECX_KEY * edkey = peddsactx->key;
  uint8_t md[64];
  size_t mdlen = (sizeof((md)));
  if (!ossl_prov_is_running())
    return 0;
  if (sigret == ((void *)0)) {
    *siglen = 114;
    return 1;
  }
  if (sigsize < 114) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 543, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (edkey->privkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 547, __func__), ERR_set_error)((57), (221), ((void *)0));
    return 0;
  }
  if (peddsactx->prehash_flag) {
    if (!peddsactx->prehash_by_caller_flag) {
      if (!ed448_shake256(peddsactx->libctx, ((void *)0), tbs, tbslen, md, mdlen))
        return 0;
      tbs = md;
      tbslen = mdlen;
    } else
      if (tbslen != 64) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 576, __func__), ERR_set_error)((57), (166), ((void *)0));
        return 0;
      }
  } else
    if (peddsactx->prehash_by_caller_flag) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 582, __func__), ERR_set_error)((57), (243), ((void *)0));
      return 0;
    }
  if (ossl_ed448_sign(peddsactx->libctx, sigret, tbs, tbslen, edkey->pubkey, edkey->privkey, peddsactx->context_string, peddsactx->context_string_len, peddsactx->prehash_flag, edkey->propq) == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 591, __func__), ERR_set_error)((57), (175), ((void *)0));
    return 0;
  }
  *siglen = 114;
  return 1;
}

c_fn static int ed25519_verify(void * vpeddsactx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  const ECX_KEY * edkey = peddsactx->key;
  uint8_t md[64];
  size_t mdlen;
  if (!ossl_prov_is_running() || siglen != 64)
    return 0;
  if (peddsactx->prehash_flag) {
    if (!peddsactx->prehash_by_caller_flag) {
      if (!EVP_Q_digest(peddsactx->libctx, "SHA512", ((void *)0), tbs, tbslen, md, &mdlen) || mdlen != 64) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 634, __func__), ERR_set_error)((57), (241), ((void *)0));
        return 0;
      }
      tbs = md;
      tbslen = mdlen;
    } else
      if (tbslen != 64) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 640, __func__), ERR_set_error)((57), (166), ((void *)0));
        return 0;
      }
  } else
    if (peddsactx->prehash_by_caller_flag) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 646, __func__), ERR_set_error)((57), (243), ((void *)0));
      return 0;
    }
  return ossl_ed25519_verify(tbs, tbslen, sig, edkey->pubkey, peddsactx->dom2_flag, peddsactx->prehash_flag, peddsactx->context_string_flag, peddsactx->context_string, peddsactx->context_string_len, peddsactx->libctx, edkey->propq);
}

c_fn static int ed448_verify(void * vpeddsactx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  const ECX_KEY * edkey = peddsactx->key;
  uint8_t md[64];
  size_t mdlen = (sizeof((md)));
  if (!ossl_prov_is_running() || siglen != 114)
    return 0;
  if (peddsactx->prehash_flag) {
    if (!peddsactx->prehash_by_caller_flag) {
      if (!ed448_shake256(peddsactx->libctx, ((void *)0), tbs, tbslen, md, mdlen))
        return 0;
      tbs = md;
      tbslen = mdlen;
    } else
      if (tbslen != 64) {
        (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 692, __func__), ERR_set_error)((57), (166), ((void *)0));
        return 0;
      }
  } else
    if (peddsactx->prehash_by_caller_flag) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 698, __func__), ERR_set_error)((57), (243), ((void *)0));
      return 0;
    }
  return ossl_ed448_verify(peddsactx->libctx, tbs, tbslen, sig, edkey->pubkey, peddsactx->context_string, peddsactx->context_string_len, peddsactx->prehash_flag, edkey->propq);
}

c_fn static int ed25519_digest_signverify_init(void * vpeddsactx, const char * mdname, void * vedkey, const OSSL_PARAM * params) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  if (mdname != ((void *)0) && mdname[0] != '\x00') {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 716, __func__), ERR_set_error)(57, 122, "Explicit digest not allowed with EdDSA operations");
    return 0;
  }
  if (vedkey == ((void *)0) && peddsactx->key != ((void *)0))
    return eddsa_set_ctx_params(peddsactx, params);
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed25519, 0, 0) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed25519_digest_sign(void * vpeddsactx, unsigned char * sigret, size_t * siglen, size_t sigsize, const unsigned char * tbs, size_t tbslen) {
  return ed25519_sign(vpeddsactx, sigret, siglen, sigsize, tbs, tbslen);
}

c_fn static int ed25519_digest_verify(void * vpeddsactx, const unsigned char * sigret, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  return ed25519_verify(vpeddsactx, sigret, siglen, tbs, tbslen);
}

c_fn static int ed448_digest_signverify_init(void * vpeddsactx, const char * mdname, void * vedkey, const OSSL_PARAM * params) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  if (mdname != ((void *)0) && mdname[0] != '\x00') {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 750, __func__), ERR_set_error)(57, 122, "Explicit digest not allowed with EdDSA operations");
    return 0;
  }
  if (vedkey == ((void *)0) && peddsactx->key != ((void *)0))
    return eddsa_set_ctx_params(peddsactx, params);
  return eddsa_signverify_init(vpeddsactx, vedkey) && eddsa_setup_instance(vpeddsactx, ID_Ed448, 0, 0) && eddsa_set_ctx_params(vpeddsactx, params);
}

c_fn static int ed448_digest_sign(void * vpeddsactx, unsigned char * sigret, size_t * siglen, size_t sigsize, const unsigned char * tbs, size_t tbslen) {
  return ed448_sign(vpeddsactx, sigret, siglen, sigsize, tbs, tbslen);
}

c_fn static int ed448_digest_verify(void * vpeddsactx, const unsigned char * sigret, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  return ed448_verify(vpeddsactx, sigret, siglen, tbs, tbslen);
}

c_fn static void eddsa_freectx(void * vpeddsactx) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  ossl_ecx_key_free(peddsactx->key);
  CRYPTO_free(peddsactx, "providers/implementations/signature/eddsa_sig.c", 783);
}

c_fn static void * eddsa_dupctx(void * vpeddsactx) {
  PROV_EDDSA_CTX * srcctx = (PROV_EDDSA_CTX *)vpeddsactx;
  PROV_EDDSA_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/signature/eddsa_sig.c", 794);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  dstctx->key = ((void *)0);
  if (srcctx->key != ((void *)0) && !ossl_ecx_key_up_ref(srcctx->key)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 802, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  dstctx->key = srcctx->key;
  return dstctx;
  err:
  eddsa_freectx(dstctx);
  return ((void *)0);
}

c_fn static const char * * ed25519_sigalg_query_key_types(void) {
  static const char * keytypes[2] = { "ED25519", ((void *)0) };
  return keytypes;
}

c_fn static const char * * ed448_sigalg_query_key_types(void) {
  static const char * keytypes[2] = { "ED448", ((void *)0) };
  return keytypes;
}

c_fn static int eddsa_get_ctx_params(void * vpeddsactx, OSSL_PARAM * params) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  struct eddsa_get_ctx_params_st p;
  if (peddsactx == ((void *)0) || !eddsa_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.id != ((void *)0) && !OSSL_PARAM_set_octet_string(p.id, peddsactx->aid_len == 0 ? ((void *)0) : peddsactx->aid_buf, peddsactx->aid_len))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * eddsa_gettable_ctx_params(void * vpeddsactx, void * provctx) {
  return eddsa_get_ctx_params_list;
}

c_fn static int eddsa_set_ctx_params_internal(PROV_EDDSA_CTX * peddsactx, const struct eddsa_set_ctx_params_st * p) {
  if (p->inst != ((void *)0)) {
    char instance_name[50] = "";
    char * pinstance_name = instance_name;
    if (peddsactx->instance_id_preset_flag) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 858, __func__), ERR_set_error)(57, 242, "the EdDSA instance is preset, you may not try to specify it", ((void *)0));
      return 0;
    }
    if (!OSSL_PARAM_get_utf8_string(p->inst, &pinstance_name, (sizeof((instance_name)))))
      return 0;
    if (OPENSSL_strcasecmp(pinstance_name, "Ed25519") == 0) {
      eddsa_setup_instance(peddsactx, ID_Ed25519, 0, peddsactx->prehash_by_caller_flag);
    } else
      if (OPENSSL_strcasecmp(pinstance_name, "Ed25519ctx") == 0) {
        eddsa_setup_instance(peddsactx, ID_Ed25519ctx, 0, peddsactx->prehash_by_caller_flag);
      } else
        if (OPENSSL_strcasecmp(pinstance_name, "Ed25519ph") == 0) {
          eddsa_setup_instance(peddsactx, ID_Ed25519ph, 0, peddsactx->prehash_by_caller_flag);
        } else
          if (OPENSSL_strcasecmp(pinstance_name, "Ed448") == 0) {
            eddsa_setup_instance(peddsactx, ID_Ed448, 0, peddsactx->prehash_by_caller_flag);
          } else
            if (OPENSSL_strcasecmp(pinstance_name, "Ed448ph") == 0) {
              eddsa_setup_instance(peddsactx, ID_Ed448ph, 0, peddsactx->prehash_by_caller_flag);
            } else {
              (ERR_new(), ERR_set_debug("providers/implementations/signature/eddsa_sig.c", 893, __func__), ERR_set_error)(57, 243, "unknown INSTANCE name: %s", pinstance_name != ((void *)0) ? pinstance_name : "<null>");
              return 0;
            }
  }
  if (p->ctx != ((void *)0)) {
    void * vp_context_string = peddsactx->context_string;
    if (!OSSL_PARAM_get_octet_string(p->ctx, &vp_context_string, (sizeof((peddsactx->context_string))), &(peddsactx->context_string_len))) {
      peddsactx->context_string_len = 0;
      return 0;
    }
  }
  return 1;
}

c_fn static const OSSL_PARAM * eddsa_settable_ctx_params(void * vpeddsactx, void * provctx) {
  return eddsa_set_ctx_params_list;
}

c_fn static int eddsa_set_ctx_params(void * vpeddsactx, const OSSL_PARAM * params) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  struct eddsa_set_ctx_params_st p;
  if (peddsactx == ((void *)0) || !eddsa_set_ctx_params_decoder(params, &p))
    return 0;
  return eddsa_set_ctx_params_internal(peddsactx, &p);
}

c_fn static const OSSL_PARAM * eddsa_settable_variant_ctx_params(void * vpeddsactx, void * provctx) {
  return eddsa_set_variant_ctx_params_list;
}

c_fn static int eddsa_set_variant_ctx_params(void * vpeddsactx, const OSSL_PARAM * params) {
  PROV_EDDSA_CTX * peddsactx = (PROV_EDDSA_CTX *)vpeddsactx;
  struct eddsa_set_ctx_params_st p;
  if (peddsactx == ((void *)0) || !eddsa_set_variant_ctx_params_decoder(params, &p))
    return 0;
  return eddsa_set_ctx_params_internal(peddsactx, &p);
}

c_global const OSSL_DISPATCH ossl_ed25519_signature_functions[19] = {
  { 1, (void (*)(void))ed25519_newctx }, { 27, (void (*)(void))ed25519_signverify_message_init }, { 3, (void (*)(void))ed25519_sign }, { 30, (void (*)(void))ed25519_signverify_message_init }, { 5, (void (*)(void))ed25519_verify }, { 16, (void (*)(void))eddsa_freectx }, { 17, (void (*)(void))eddsa_dupctx }, { 26, (void (*)(void))ed25519_sigalg_query_key_types },
  { 2, (void (*)(void))ed25519_signverify_init }, { 4, (void (*)(void))ed25519_signverify_init }, { 8, (void (*)(void))ed25519_digest_signverify_init }, { 11, (void (*)(void))ed25519_digest_sign }, { 12, (void (*)(void))ed25519_digest_signverify_init }, { 15, (void (*)(void))ed25519_digest_verify }, { 18, (void (*)(void))eddsa_get_ctx_params }, { 19, (void (*)(void))eddsa_gettable_ctx_params },
  { 20, (void (*)(void))eddsa_set_ctx_params }, { 21, (void (*)(void))eddsa_settable_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_ed25519ph_signature_functions[17] = {
  { 1, (void (*)(void))ed25519_newctx }, { 27, (void (*)(void))ed25519ph_signverify_message_init }, { 3, (void (*)(void))ed25519_sign }, { 30, (void (*)(void))ed25519ph_signverify_message_init }, { 5, (void (*)(void))ed25519_verify }, { 16, (void (*)(void))eddsa_freectx }, { 17, (void (*)(void))eddsa_dupctx }, { 26, (void (*)(void))ed25519_sigalg_query_key_types },
  { 2, (void (*)(void))ed25519ph_signverify_init }, { 4, (void (*)(void))ed25519ph_signverify_init }, { 2, (void (*)(void))ed25519ph_signverify_message_init }, { 4, (void (*)(void))ed25519ph_signverify_message_init }, { 18, (void (*)(void))eddsa_get_ctx_params }, { 19, (void (*)(void))eddsa_gettable_ctx_params }, { 20, (void (*)(void))eddsa_set_variant_ctx_params }, { 21, (void (*)(void))eddsa_settable_variant_ctx_params },
  { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_ed25519ctx_signature_functions[15] = {
  { 1, (void (*)(void))ed25519_newctx }, { 27, (void (*)(void))ed25519ctx_signverify_message_init }, { 3, (void (*)(void))ed25519_sign }, { 30, (void (*)(void))ed25519ctx_signverify_message_init }, { 5, (void (*)(void))ed25519_verify }, { 16, (void (*)(void))eddsa_freectx }, { 17, (void (*)(void))eddsa_dupctx }, { 26, (void (*)(void))ed25519_sigalg_query_key_types },
  { 2, (void (*)(void))ed25519ctx_signverify_message_init }, { 4, (void (*)(void))ed25519ctx_signverify_message_init }, { 18, (void (*)(void))eddsa_get_ctx_params }, { 19, (void (*)(void))eddsa_gettable_ctx_params }, { 20, (void (*)(void))eddsa_set_variant_ctx_params }, { 21, (void (*)(void))eddsa_settable_variant_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_ed448_signature_functions[19] = {
  { 1, (void (*)(void))ed448_newctx }, { 27, (void (*)(void))ed448_signverify_message_init }, { 3, (void (*)(void))ed448_sign }, { 30, (void (*)(void))ed448_signverify_message_init }, { 5, (void (*)(void))ed448_verify }, { 16, (void (*)(void))eddsa_freectx }, { 17, (void (*)(void))eddsa_dupctx }, { 26, (void (*)(void))ed448_sigalg_query_key_types },
  { 2, (void (*)(void))ed448_signverify_init }, { 4, (void (*)(void))ed448_signverify_init }, { 8, (void (*)(void))ed448_digest_signverify_init }, { 11, (void (*)(void))ed448_digest_sign }, { 12, (void (*)(void))ed448_digest_signverify_init }, { 15, (void (*)(void))ed448_digest_verify }, { 18, (void (*)(void))eddsa_get_ctx_params }, { 19, (void (*)(void))eddsa_gettable_ctx_params },
  { 20, (void (*)(void))eddsa_set_ctx_params }, { 21, (void (*)(void))eddsa_settable_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_ed448ph_signature_functions[17] = {
  { 1, (void (*)(void))ed448_newctx }, { 27, (void (*)(void))ed448ph_signverify_message_init }, { 3, (void (*)(void))ed448_sign }, { 30, (void (*)(void))ed448ph_signverify_message_init }, { 5, (void (*)(void))ed448_verify }, { 16, (void (*)(void))eddsa_freectx }, { 17, (void (*)(void))eddsa_dupctx }, { 26, (void (*)(void))ed448_sigalg_query_key_types },
  { 2, (void (*)(void))ed448ph_signverify_init }, { 4, (void (*)(void))ed448ph_signverify_init }, { 2, (void (*)(void))ed448ph_signverify_message_init }, { 4, (void (*)(void))ed448ph_signverify_message_init }, { 18, (void (*)(void))eddsa_get_ctx_params }, { 19, (void (*)(void))eddsa_gettable_ctx_params }, { 20, (void (*)(void))eddsa_set_variant_ctx_params }, { 21, (void (*)(void))eddsa_settable_variant_ctx_params },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsSignature.EddsaSig
