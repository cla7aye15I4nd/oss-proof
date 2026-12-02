import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsSignature.MlDsaSig

open C99

c_tu_begin sourceTU "providers/implementations/signature/ml_dsa_sig.c"


c_typedef unsigned long size_t;

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_global extern const char *const OSSL_SIGNATURE_PARAM_algorithm_id;

c_global extern const char *const OSSL_SIGNATURE_PARAM_context_string;

c_global extern const char *const OSSL_SIGNATURE_PARAM_deterministic;

c_global extern const char *const OSSL_SIGNATURE_PARAM_message_encoding;

c_global extern const char *const OSSL_SIGNATURE_PARAM_mu;

c_global extern const char *const OSSL_SIGNATURE_PARAM_signature;

c_global extern const char *const OSSL_SIGNATURE_PARAM_test_entropy;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_signature_newctx_fn(void *, const char *);

c_typedef_fn int OSSL_FUNC_signature_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_sign_message_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_sign_message_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_sign_message_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_message_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_message_final_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_signature_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_signature_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_signature_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_params_fn(void *, void *);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto EVP_MD_CTX * EVP_MD_CTX_dup(const EVP_MD_CTX * in);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto int ossl_prov_is_running(void);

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

c_fwd struct ml_dsa_key_st;

c_typedef struct ml_dsa_key_st ML_DSA_KEY;

c_proto int ossl_ml_dsa_key_matches(const ML_DSA_KEY * key, int evp_type);

c_proto EVP_MD_CTX * ossl_ml_dsa_mu_init(const ML_DSA_KEY * key, int encode, const uint8_t * ctx, size_t ctx_len);

c_proto int ossl_ml_dsa_mu_update(EVP_MD_CTX * md_ctx, const uint8_t * msg, size_t msg_len);

c_proto int ossl_ml_dsa_mu_finalize(EVP_MD_CTX * md_ctx, uint8_t * mu, size_t mu_len);

c_proto int ossl_ml_dsa_sign(const ML_DSA_KEY * priv, int msg_is_mu, const uint8_t * msg, size_t msg_len, const uint8_t * context, size_t context_len, const uint8_t * rand, size_t rand_len, int encode, unsigned char * sig, size_t * siglen, size_t sigsize);

c_proto int ossl_ml_dsa_verify(const ML_DSA_KEY * pub, int msg_is_mu, const uint8_t * msg, size_t msg_len, const uint8_t * context, size_t context_len, int encode, const uint8_t * sig, size_t sig_len);

c_proto int ossl_DER_w_algorithmIdentifier_ML_DSA(WPACKET * pkt, int tag, ML_DSA_KEY * key);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_dsa_set_ctx_params_list[6] = { { (("context-string")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("test-entropy")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("deterministic")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("message-encoding")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("mu")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_dsa_verifymsg_set_ctx_params_list[7] = { { (("context-string")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("test-entropy")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("deterministic")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("message-encoding")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("mu")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("signature")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_dsa_verifymsg_set_ctx_params_st {
  OSSL_PARAM * ctx;
  OSSL_PARAM * det;
  OSSL_PARAM * ent;
  OSSL_PARAM * msgenc;
  OSSL_PARAM * mu;
  OSSL_PARAM * sig;
};

c_pp "__attribute__((unused))"
c_fn static int ml_dsa_verifymsg_set_ctx_params_decoder(const OSSL_PARAM * p, struct ml_dsa_verifymsg_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_context_string ? 1863 : s == OSSL_SIGNATURE_PARAM_deterministic ? 2467 : s == OSSL_SIGNATURE_PARAM_message_encoding ? 1560 : s == OSSL_SIGNATURE_PARAM_mu ? 4125 : s == OSSL_SIGNATURE_PARAM_signature ? 3508 : s == OSSL_SIGNATURE_PARAM_test_entropy ? 2767 : -1) {
        default:
          break;
        case 1863:
          goto ossl_signature_param_context_string;
        case 2467:
          goto ossl_signature_param_deterministic;
        case 1560:
          goto ossl_signature_param_message_encoding;
        case 4125:
          goto ossl_signature_param_mu;
        case 3508:
          goto ossl_signature_param_signature;
        case 2767:
          goto ossl_signature_param_test_entropy;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ontext-string", s + 1) == 0), 1)) {
          ossl_signature_param_context_string:
          if (__builtin_expect(!!(r->ctx != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ml_dsa_sig.inc", 212, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ctx = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("eterministic", s + 1) == 0), 1)) {
          ossl_signature_param_deterministic:
          if (__builtin_expect(!!(r->det != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ml_dsa_sig.inc", 224, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->det = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'e':
          if (__builtin_expect(!!(strcmp("ssage-encoding", s + 2) == 0), 1)) {
            ossl_signature_param_message_encoding:
            if (__builtin_expect(!!(r->msgenc != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/signature/ml_dsa_sig.inc", 240, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->msgenc = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            ossl_signature_param_mu:
            if (__builtin_expect(!!(r->mu != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/signature/ml_dsa_sig.inc", 255, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->mu = (OSSL_PARAM *)p;
          }
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ignature", s + 1) == 0), 1)) {
          ossl_signature_param_signature:
          if (__builtin_expect(!!(r->sig != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ml_dsa_sig.inc", 268, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->sig = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("est-entropy", s + 1) == 0), 1)) {
          ossl_signature_param_test_entropy:
          if (__builtin_expect(!!(r->ent != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ml_dsa_sig.inc", 280, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ent = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_dsa_get_ctx_params_list[2] = { { (("algorithm-id")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_dsa_get_ctx_params_st {
  OSSL_PARAM * id;
};

c_pp "__attribute__((unused))"
c_fn static int ml_dsa_get_ctx_params_decoder(const OSSL_PARAM * p, struct ml_dsa_get_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ml_dsa_sig.inc", 345, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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

c_proto static int ml_dsa_sign_msg_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ml_dsa_signverify_msg_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int ml_dsa_sign_msg_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int ml_dsa_sign(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int ml_dsa_verify_msg_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ml_dsa_verify_msg_final(void * arg0);

c_proto static int ml_dsa_verify(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4);

c_proto static int ml_dsa_digest_signverify_init(void * arg0, const char * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int ml_dsa_digest_sign(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int ml_dsa_digest_verify(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4);

c_proto static void ml_dsa_freectx(void * arg0);

c_proto static int ml_dsa_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ml_dsa_settable_ctx_params(void * arg0, void * arg1);

c_proto static int ml_dsa_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ml_dsa_gettable_ctx_params(void * arg0, void * arg1);

c_proto static void * ml_dsa_dupctx(void * arg0);

c_typedef struct {
  ML_DSA_KEY * key;
  OSSL_LIB_CTX * libctx;
  uint8_t context_string[255];
  size_t context_string_len;
  uint8_t test_entropy[32];
  size_t test_entropy_len;
  int msg_encode;
  int deterministic;
  int evp_type;
  uint8_t aid_buf[256];
  size_t aid_len;
  int mu;
  int operation;
  EVP_MD_CTX * md_ctx;
  unsigned char * sig;
  size_t siglen;
} PROV_ML_DSA_CTX;

c_fn static void ml_dsa_freectx(void * vctx) {
  PROV_ML_DSA_CTX * ctx = (PROV_ML_DSA_CTX *)vctx;
  EVP_MD_CTX_free(ctx->md_ctx);
  OPENSSL_cleanse(ctx->test_entropy, ctx->test_entropy_len);
  CRYPTO_free(ctx->sig, "providers/implementations/signature/ml_dsa_sig.c", 82);
  CRYPTO_free(ctx, "providers/implementations/signature/ml_dsa_sig.c", 83);
}

c_fn static void * ml_dsa_newctx(void * provctx, int evp_type, const char * propq) {
  PROV_ML_DSA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof(PROV_ML_DSA_CTX)), "providers/implementations/signature/ml_dsa_sig.c", 99);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  ctx->msg_encode = 1;
  ctx->evp_type = evp_type;
  return ctx;
}

c_fn static void * ml_dsa_dupctx(void * vctx) {
  PROV_ML_DSA_CTX * srcctx = (PROV_ML_DSA_CTX *)vctx;
  PROV_ML_DSA_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_memdup((srcctx), (sizeof((*srcctx))), "providers/implementations/signature/ml_dsa_sig.c", 121);
  if (dstctx == ((void *)0))
    return ((void *)0);
  if (srcctx->sig != ((void *)0)) {
    dstctx->sig = CRYPTO_memdup((srcctx->sig), srcctx->siglen, "providers/implementations/signature/ml_dsa_sig.c", 127);
    if (dstctx->sig == ((void *)0)) {
      CRYPTO_free(dstctx, "providers/implementations/signature/ml_dsa_sig.c", 133);
      return ((void *)0);
    }
  }
  if (srcctx->md_ctx != ((void *)0)) {
    dstctx->md_ctx = EVP_MD_CTX_dup(srcctx->md_ctx);
    if (dstctx->md_ctx == ((void *)0)) {
      ml_dsa_freectx(dstctx);
      return ((void *)0);
    }
  }
  return dstctx;
}

c_fn static int set_alg_id_buffer(PROV_ML_DSA_CTX * ctx) {
  int ret;
  WPACKET pkt;
  uint8_t * aid = ((void *)0);
  ctx->aid_len = 0;
  ret = WPACKET_init_der(&pkt, ctx->aid_buf, (sizeof((ctx->aid_buf))));
  ret = ret && ossl_DER_w_algorithmIdentifier_ML_DSA(&pkt, -1, ctx->key);
  if (ret && WPACKET_finish(&pkt)) {
    WPACKET_get_total_written(&pkt, &ctx->aid_len);
    aid = WPACKET_get_curr(&pkt);
  }
  WPACKET_cleanup(&pkt);
  if (aid != ((void *)0) && ctx->aid_len != 0)
    memmove(ctx->aid_buf, aid, ctx->aid_len);
  return 1;
}

c_fn static int ml_dsa_signverify_msg_init(void * vctx, void * vkey, const OSSL_PARAM * params, int operation, const char * desc) {
  PROV_ML_DSA_CTX * ctx = (PROV_ML_DSA_CTX *)vctx;
  ML_DSA_KEY * key = vkey;
  if (!ossl_prov_is_running() || ctx == ((void *)0))
    return 0;
  if (vkey == ((void *)0) && ctx->key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/ml_dsa_sig.c", 187, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (key != ((void *)0))
    ctx->key = vkey;
  if (!ossl_ml_dsa_key_matches(ctx->key, ctx->evp_type))
    return 0;
  set_alg_id_buffer(ctx);
  ctx->mu = 0;
  ctx->operation = operation;
  return ml_dsa_set_ctx_params(ctx, params);
}

c_fn static int ml_dsa_sign_msg_init(void * vctx, void * vkey, const OSSL_PARAM * params) {
  return ml_dsa_signverify_msg_init(vctx, vkey, params, (1 << 14), "ML_DSA Sign Init");
}

c_fn static int ml_dsa_digest_signverify_init(void * vctx, const char * mdname, void * vkey, const OSSL_PARAM * params) {
  PROV_ML_DSA_CTX * ctx = (PROV_ML_DSA_CTX *)vctx;
  if (mdname != ((void *)0) && mdname[0] != '\x00') {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/ml_dsa_sig.c", 215, __func__), ERR_set_error)(57, 122, "Explicit digest not supported for ML-DSA operations");
    return 0;
  }
  ctx->mu = 0;
  if (vkey == ((void *)0) && ctx->key != ((void *)0))
    return ml_dsa_set_ctx_params(ctx, params);
  return ml_dsa_signverify_msg_init(vctx, vkey, params, (1 << 4), "ML_DSA Sign Init");
}

c_fn static int ml_dsa_signverify_msg_update(void * vctx, const unsigned char * data, size_t datalen) {
  PROV_ML_DSA_CTX * ctx = (PROV_ML_DSA_CTX *)vctx;
  if (ctx == ((void *)0))
    return 0;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx->mu)
    return 0;
  if (ctx->md_ctx == ((void *)0)) {
    ctx->md_ctx = ossl_ml_dsa_mu_init(ctx->key, ctx->msg_encode, ctx->context_string, ctx->context_string_len);
    if (ctx->md_ctx == ((void *)0))
      return 0;
  }
  return ossl_ml_dsa_mu_update(ctx->md_ctx, data, datalen);
}

c_fn static int ml_dsa_sign_msg_final(void * vctx, unsigned char * sig, size_t * siglen, size_t sigsize) {
  PROV_ML_DSA_CTX * ctx = (PROV_ML_DSA_CTX *)vctx;
  uint8_t rand_tmp[32];
  uint8_t * rnd = ((void *)0);
  uint8_t mu[64];
  int ret = 0;
  if (ctx == ((void *)0))
    return 0;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx->md_ctx == ((void *)0))
    return 0;
  if (sig != ((void *)0)) {
    if (ctx->test_entropy_len != 0) {
      rnd = ctx->test_entropy;
    } else {
      rnd = rand_tmp;
      if (ctx->deterministic == 1)
        memset(rnd, 0, (sizeof((rand_tmp))));
      else
        if (RAND_priv_bytes_ex(ctx->libctx, rnd, (sizeof((rand_tmp))), 0) <= 0)
          return 0;
    }
    if (!ossl_ml_dsa_mu_finalize(ctx->md_ctx, mu, (sizeof((mu))))) {
      OPENSSL_cleanse(mu, (sizeof((mu))));
      return 0;
    }
  }
  ret = ossl_ml_dsa_sign(ctx->key, 1, mu, (sizeof((mu))), ((void *)0), 0, rnd, (sizeof((rand_tmp))), 0, sig, siglen, sigsize);
  if (rnd != ctx->test_entropy)
    OPENSSL_cleanse(rand_tmp, (sizeof((rand_tmp))));
  OPENSSL_cleanse(mu, (sizeof((mu))));
  return ret;
}

c_fn static int ml_dsa_sign(void * vctx, uint8_t * sig, size_t * siglen, size_t sigsize, const uint8_t * msg, size_t msg_len) {
  int ret = 0;
  PROV_ML_DSA_CTX * ctx = (PROV_ML_DSA_CTX *)vctx;
  uint8_t rand_tmp[32];
  uint8_t * rnd = ((void *)0);
  if (!ossl_prov_is_running())
    return 0;
  if (sig != ((void *)0)) {
    if (ctx->test_entropy_len != 0) {
      rnd = ctx->test_entropy;
    } else {
      rnd = rand_tmp;
      if (ctx->deterministic == 1)
        memset(rnd, 0, (sizeof((rand_tmp))));
      else
        if (RAND_priv_bytes_ex(ctx->libctx, rnd, (sizeof((rand_tmp))), 0) <= 0)
          return 0;
    }
  }
  ret = ossl_ml_dsa_sign(ctx->key, ctx->mu, msg, msg_len, ctx->context_string, ctx->context_string_len, rnd, (sizeof((rand_tmp))), ctx->msg_encode, sig, siglen, sigsize);
  if (rnd != ctx->test_entropy)
    OPENSSL_cleanse(rand_tmp, (sizeof((rand_tmp))));
  return ret;
}

c_fn static int ml_dsa_digest_sign(void * vctx, uint8_t * sig, size_t * siglen, size_t sigsize, const uint8_t * tbs, size_t tbslen) {
  return ml_dsa_sign(vctx, sig, siglen, sigsize, tbs, tbslen);
}

c_fn static int ml_dsa_verify_msg_init(void * vctx, void * vkey, const OSSL_PARAM * params) {
  return ml_dsa_signverify_msg_init(vctx, vkey, params, (1 << 15), "ML_DSA Verify Init");
}

c_fn static int ml_dsa_verify_msg_final(void * vctx) {
  PROV_ML_DSA_CTX * ctx = (PROV_ML_DSA_CTX *)vctx;
  uint8_t mu[64];
  int ret = 0;
  if (!ossl_prov_is_running())
    return 0;
  if (ctx->md_ctx == ((void *)0))
    return 0;
  if (ossl_ml_dsa_mu_finalize(ctx->md_ctx, mu, (sizeof((mu)))))
    ret = ossl_ml_dsa_verify(ctx->key, 1, mu, (sizeof((mu))), ((void *)0), 0, 0, ctx->sig, ctx->siglen);
  OPENSSL_cleanse(mu, (sizeof((mu))));
  return ret;
}

c_fn static int ml_dsa_verify(void * vctx, const uint8_t * sig, size_t siglen, const uint8_t * msg, size_t msg_len) {
  PROV_ML_DSA_CTX * ctx = (PROV_ML_DSA_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  return ossl_ml_dsa_verify(ctx->key, ctx->mu, msg, msg_len, ctx->context_string, ctx->context_string_len, ctx->msg_encode, sig, siglen);
}

c_fn static int ml_dsa_digest_verify(void * vctx, const uint8_t * sig, size_t siglen, const uint8_t * tbs, size_t tbslen) {
  return ml_dsa_verify(vctx, sig, siglen, tbs, tbslen);
}

c_fn static int ml_dsa_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_ML_DSA_CTX * pctx = (PROV_ML_DSA_CTX *)vctx;
  struct ml_dsa_verifymsg_set_ctx_params_st p;
  if (pctx == ((void *)0) || !ml_dsa_verifymsg_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.ctx != ((void *)0)) {
    void * vp = pctx->context_string;
    if (!OSSL_PARAM_get_octet_string(p.ctx, &vp, (sizeof((pctx->context_string))), &(pctx->context_string_len))) {
      pctx->context_string_len = 0;
      return 0;
    }
  }
  if (p.ent != ((void *)0)) {
    void * vp = pctx->test_entropy;
    pctx->test_entropy_len = 0;
    if (!OSSL_PARAM_get_octet_string(p.ent, &vp, (sizeof((pctx->test_entropy))), &(pctx->test_entropy_len)))
      return 0;
    if (pctx->test_entropy_len != (sizeof((pctx->test_entropy)))) {
      pctx->test_entropy_len = 0;
      (ERR_new(), ERR_set_debug("providers/implementations/signature/ml_dsa_sig.c", 411, __func__), ERR_set_error)((57), (154), ((void *)0));
      return 0;
    }
  }
  if (p.det != ((void *)0) && !OSSL_PARAM_get_int(p.det, &pctx->deterministic))
    return 0;
  if (p.msgenc != ((void *)0) && !OSSL_PARAM_get_int(p.msgenc, &pctx->msg_encode))
    return 0;
  if (p.mu != ((void *)0) && !OSSL_PARAM_get_int(p.mu, &pctx->mu))
    return 0;
  if (p.sig != ((void *)0) && pctx->operation == (1 << 15)) {
    CRYPTO_free(pctx->sig, "providers/implementations/signature/ml_dsa_sig.c", 426);
    pctx->sig = ((void *)0);
    pctx->siglen = 0;
    if (!OSSL_PARAM_get_octet_string(p.sig, (void * *)&pctx->sig, 0, &pctx->siglen))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * ml_dsa_settable_ctx_params(void * vctx, void * provctx) {
  PROV_ML_DSA_CTX * pctx = (PROV_ML_DSA_CTX *)vctx;
  if (pctx != ((void *)0) && pctx->operation == (1 << 15))
    return ml_dsa_verifymsg_set_ctx_params_list;
  else
    return ml_dsa_set_ctx_params_list;
}

c_fn static const OSSL_PARAM * ml_dsa_gettable_ctx_params(void * vctx, void * provctx) {
  return ml_dsa_get_ctx_params_list;
}

c_fn static int ml_dsa_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_ML_DSA_CTX * ctx = (PROV_ML_DSA_CTX *)vctx;
  struct ml_dsa_get_ctx_params_st p;
  if (ctx == ((void *)0) || !ml_dsa_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.id != ((void *)0) && !OSSL_PARAM_set_octet_string(p.id, ctx->aid_len == 0 ? ((void *)0) : ctx->aid_buf, ctx->aid_len))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_proto static void * ml_dsa_44_newctx(void * arg0, const char * arg1);

c_fn static void * ml_dsa_44_newctx(void * provctx, const char * propq) {
  return ml_dsa_newctx(provctx, 1457, propq);
}

c_global const OSSL_DISPATCH ossl_ml_dsa_44_signature_functions[20] = {
  { 1, (void (*)(void))ml_dsa_44_newctx }, { 27, (void (*)(void))ml_dsa_sign_msg_init }, { 28, (void (*)(void))ml_dsa_signverify_msg_update }, { 29, (void (*)(void))ml_dsa_sign_msg_final }, { 3, (void (*)(void))ml_dsa_sign }, { 30, (void (*)(void))ml_dsa_verify_msg_init }, { 31, (void (*)(void))ml_dsa_signverify_msg_update }, { 32, (void (*)(void))ml_dsa_verify_msg_final },
  { 5, (void (*)(void))ml_dsa_verify }, { 8, (void (*)(void))ml_dsa_digest_signverify_init }, { 11, (void (*)(void))ml_dsa_digest_sign }, { 12, (void (*)(void))ml_dsa_digest_signverify_init }, { 15, (void (*)(void))ml_dsa_digest_verify }, { 16, (void (*)(void))ml_dsa_freectx }, { 20, (void (*)(void))ml_dsa_set_ctx_params }, { 21, (void (*)(void))ml_dsa_settable_ctx_params },
  { 18, (void (*)(void))ml_dsa_get_ctx_params }, { 19, (void (*)(void))ml_dsa_gettable_ctx_params }, { 17, (void (*)(void))ml_dsa_dupctx }, { 0, ((void *)0) }
};

c_proto static void * ml_dsa_65_newctx(void * arg0, const char * arg1);

c_fn static void * ml_dsa_65_newctx(void * provctx, const char * propq) {
  return ml_dsa_newctx(provctx, 1458, propq);
}

c_global const OSSL_DISPATCH ossl_ml_dsa_65_signature_functions[20] = {
  { 1, (void (*)(void))ml_dsa_65_newctx }, { 27, (void (*)(void))ml_dsa_sign_msg_init }, { 28, (void (*)(void))ml_dsa_signverify_msg_update }, { 29, (void (*)(void))ml_dsa_sign_msg_final }, { 3, (void (*)(void))ml_dsa_sign }, { 30, (void (*)(void))ml_dsa_verify_msg_init }, { 31, (void (*)(void))ml_dsa_signverify_msg_update }, { 32, (void (*)(void))ml_dsa_verify_msg_final },
  { 5, (void (*)(void))ml_dsa_verify }, { 8, (void (*)(void))ml_dsa_digest_signverify_init }, { 11, (void (*)(void))ml_dsa_digest_sign }, { 12, (void (*)(void))ml_dsa_digest_signverify_init }, { 15, (void (*)(void))ml_dsa_digest_verify }, { 16, (void (*)(void))ml_dsa_freectx }, { 20, (void (*)(void))ml_dsa_set_ctx_params }, { 21, (void (*)(void))ml_dsa_settable_ctx_params },
  { 18, (void (*)(void))ml_dsa_get_ctx_params }, { 19, (void (*)(void))ml_dsa_gettable_ctx_params }, { 17, (void (*)(void))ml_dsa_dupctx }, { 0, ((void *)0) }
};

c_proto static void * ml_dsa_87_newctx(void * arg0, const char * arg1);

c_fn static void * ml_dsa_87_newctx(void * provctx, const char * propq) {
  return ml_dsa_newctx(provctx, 1459, propq);
}

c_global const OSSL_DISPATCH ossl_ml_dsa_87_signature_functions[20] = {
  { 1, (void (*)(void))ml_dsa_87_newctx }, { 27, (void (*)(void))ml_dsa_sign_msg_init }, { 28, (void (*)(void))ml_dsa_signverify_msg_update }, { 29, (void (*)(void))ml_dsa_sign_msg_final }, { 3, (void (*)(void))ml_dsa_sign }, { 30, (void (*)(void))ml_dsa_verify_msg_init }, { 31, (void (*)(void))ml_dsa_signverify_msg_update }, { 32, (void (*)(void))ml_dsa_verify_msg_final },
  { 5, (void (*)(void))ml_dsa_verify }, { 8, (void (*)(void))ml_dsa_digest_signverify_init }, { 11, (void (*)(void))ml_dsa_digest_sign }, { 12, (void (*)(void))ml_dsa_digest_signverify_init }, { 15, (void (*)(void))ml_dsa_digest_verify }, { 16, (void (*)(void))ml_dsa_freectx }, { 20, (void (*)(void))ml_dsa_set_ctx_params }, { 21, (void (*)(void))ml_dsa_settable_ctx_params },
  { 18, (void (*)(void))ml_dsa_get_ctx_params }, { 19, (void (*)(void))ml_dsa_gettable_ctx_params }, { 17, (void (*)(void))ml_dsa_dupctx }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsSignature.MlDsaSig
