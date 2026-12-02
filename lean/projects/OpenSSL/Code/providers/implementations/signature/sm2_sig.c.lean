import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsSignature.Sm2Sig

open C99

c_tu_begin sourceTU "providers/implementations/signature/sm2_sig.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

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

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_signature_newctx_fn(void *, const char *);

c_typedef_fn int OSSL_FUNC_signature_sign_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_final_fn(void *, unsigned char *, size_t *, size_t);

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

c_global extern const char *const OSSL_PKEY_PARAM_dist_id;

c_global extern const char *const OSSL_SIGNATURE_PARAM_algorithm_id;

c_global extern const char *const OSSL_SIGNATURE_PARAM_digest;

c_global extern const char *const OSSL_SIGNATURE_PARAM_digest_size;

c_global extern const char *const OSSL_SIGNATURE_PARAM_tls_version;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern int EC_KEY_up_ref(EC_KEY * key);

c_proto extern int ECDSA_size(const EC_KEY * eckey);

c_proto int ossl_sm2_compute_z_digest(uint8_t * out, const EVP_MD * digest, const uint8_t * id, const size_t id_len, const EC_KEY * key);

c_proto int ossl_sm2_internal_sign(const unsigned char * dgst, int dgstlen, unsigned char * sig, unsigned int * siglen, EC_KEY * eckey);

c_proto int ossl_sm2_internal_verify(const unsigned char * dgst, int dgstlen, const unsigned char * sig, int siglen, EC_KEY * eckey);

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

c_proto int ossl_DER_w_algorithmIdentifier_SM2_with_MD(WPACKET * pkt, int cont, EC_KEY * ec, int mdnid);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sm2sig_get_ctx_params_list[4] = { { (("algorithm-id")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("digest-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sm2sig_get_ctx_params_st {
  OSSL_PARAM * algid;
  OSSL_PARAM * digest;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int sm2sig_get_ctx_params_decoder(const OSSL_PARAM * p, struct sm2sig_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_algorithm_id ? 2481 : s == OSSL_SIGNATURE_PARAM_digest ? 1366 : s == OSSL_SIGNATURE_PARAM_digest_size ? 2948 : -1) {
        default:
          break;
        case 2481:
          goto ossl_signature_param_algorithm_id;
        case 1366:
          goto ossl_signature_param_digest;
        case 2948:
          goto ossl_signature_param_digest_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        if (__builtin_expect(!!(strcmp("lgorithm-id", s + 1) == 0), 1)) {
          ossl_signature_param_algorithm_id:
          if (__builtin_expect(!!(r->algid != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/sm2_sig.inc", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->algid = (OSSL_PARAM *)p;
        }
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
                    if (__builtin_expect(!!(strcmp("size", s + 7) == 0), 1)) {
                      ossl_signature_param_digest_size:
                      if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("./providers/implementations/signature/sm2_sig.inc", 105, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->size = (OSSL_PARAM *)p;
                    }
                  break;
                  case '\x00':
                    ossl_signature_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/signature/sm2_sig.inc", 116, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                  r->digest = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sm2sig_set_ctx_params_list[5] = { { (("digest-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("distid")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tls-version")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sm2sig_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * distid;
  OSSL_PARAM * size;
  OSSL_PARAM * tlsver;
};

c_pp "__attribute__((unused))"
c_fn static int sm2sig_set_ctx_params_decoder(const OSSL_PARAM * p, struct sm2sig_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_dist_id ? 3886 : s == OSSL_SIGNATURE_PARAM_digest ? 1366 : s == OSSL_SIGNATURE_PARAM_digest_size ? 2948 : s == OSSL_SIGNATURE_PARAM_tls_version ? 2828 : -1) {
        default:
          break;
        case 3886:
          goto ossl_pkey_param_dist_id;
        case 1366:
          goto ossl_signature_param_digest;
        case 2948:
          goto ossl_signature_param_digest_size;
        case 2828:
          goto ossl_signature_param_tls_version;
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
                    if (__builtin_expect(!!(strcmp("size", s + 7) == 0), 1)) {
                      ossl_signature_param_digest_size:
                      if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("./providers/implementations/signature/sm2_sig.inc", 212, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->size = (OSSL_PARAM *)p;
                    }
                  break;
                  case '\x00':
                    ossl_signature_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/signature/sm2_sig.inc", 223, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                  r->digest = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          break;
          case 's':
            if (__builtin_expect(!!(strcmp("tid", s + 3) == 0), 1)) {
              ossl_pkey_param_dist_id:
              if (__builtin_expect(!!(r->distid != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/signature/sm2_sig.inc", 238, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->distid = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ls-version", s + 1) == 0), 1)) {
          ossl_signature_param_tls_version:
          if (__builtin_expect(!!(r->tlsver != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/sm2_sig.inc", 252, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->tlsver = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * sm2sig_newctx(void * arg0, const char * arg1);

c_proto static int sm2sig_signature_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int sm2sig_sign(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int sm2sig_verify(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4);

c_proto static int sm2sig_digest_signverify_init(void * arg0, const char * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int sm2sig_digest_signverify_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int sm2sig_digest_sign_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int sm2sig_digest_verify_final(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static void sm2sig_freectx(void * arg0);

c_proto static void * sm2sig_dupctx(void * arg0);

c_proto static int sm2sig_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sm2sig_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int sm2sig_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sm2sig_settable_ctx_params(void * arg0, void * arg1);

c_proto static int sm2sig_get_ctx_md_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sm2sig_gettable_ctx_md_params(void * arg0);

c_proto static int sm2sig_set_ctx_md_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sm2sig_settable_ctx_md_params(void * arg0);

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  char * propq;
  EC_KEY * ec;
  unsigned int flag_compute_z_digest : 1;
  char mdname[50];
  unsigned char aid_buf[256];
  size_t aid_len;
  EVP_MD * md;
  EVP_MD_CTX * mdctx;
  size_t mdsize;
  unsigned char * id;
  size_t id_len;
} PROV_SM2_CTX;

c_fn static int sm2sig_set_mdname(PROV_SM2_CTX * psm2ctx, const char * mdname) {
  if (psm2ctx->md == ((void *)0))
    psm2ctx->md = EVP_MD_fetch(psm2ctx->libctx, psm2ctx->mdname, psm2ctx->propq);
  if (psm2ctx->md == ((void *)0))
    return 0;
  if (EVP_MD_xof(psm2ctx->md)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/sm2_sig.c", 104, __func__), ERR_set_error)((57), (183), ((void *)0));
    return 0;
  }
  if (mdname == ((void *)0))
    return 1;
  if (strlen(mdname) >= (sizeof((psm2ctx->mdname))) || !EVP_MD_is_a(psm2ctx->md, mdname)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/sm2_sig.c", 113, __func__), ERR_set_error)(57, 122, "digest=%s", mdname);
    return 0;
  }
  OPENSSL_strlcpy(psm2ctx->mdname, mdname, (sizeof((psm2ctx->mdname))));
  return 1;
}

c_fn static void * sm2sig_newctx(void * provctx, const char * propq) {
  PROV_SM2_CTX * ctx = CRYPTO_zalloc((sizeof(PROV_SM2_CTX)), "providers/implementations/signature/sm2_sig.c", 124);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  if (propq != ((void *)0) && (ctx->propq = CRYPTO_strdup(propq, "providers/implementations/signature/sm2_sig.c", 130)) == ((void *)0)) {
    CRYPTO_free(ctx, "providers/implementations/signature/sm2_sig.c", 131);
    return ((void *)0);
  }
  ctx->mdsize = 32;
  strcpy(ctx->mdname, "SM3");
  return ctx;
}

c_fn static int sm2sig_signature_init(void * vpsm2ctx, void * ec, const OSSL_PARAM * params) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  if (!ossl_prov_is_running() || psm2ctx == ((void *)0))
    return 0;
  if (ec == ((void *)0) && psm2ctx->ec == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/sm2_sig.c", 149, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (ec != ((void *)0)) {
    if (!EC_KEY_up_ref(ec))
      return 0;
    EC_KEY_free(psm2ctx->ec);
    psm2ctx->ec = ec;
  }
  return sm2sig_set_ctx_params(psm2ctx, params);
}

c_fn static int sm2sig_sign(void * vpsm2ctx, unsigned char * sig, size_t * siglen, size_t sigsize, const unsigned char * tbs, size_t tbslen) {
  PROV_SM2_CTX * ctx = (PROV_SM2_CTX *)vpsm2ctx;
  int ret;
  unsigned int sltmp;
  size_t ecsize = ECDSA_size(ctx->ec);
  if (sig == ((void *)0)) {
    *siglen = ecsize;
    return 1;
  }
  if (sigsize < (size_t)ecsize)
    return 0;
  if (ctx->mdsize != 0 && tbslen != ctx->mdsize)
    return 0;
  ret = ossl_sm2_internal_sign(tbs, (int)tbslen, sig, &sltmp, ctx->ec);
  if (ret <= 0)
    return 0;
  *siglen = sltmp;
  return 1;
}

c_fn static int sm2sig_verify(void * vpsm2ctx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  PROV_SM2_CTX * ctx = (PROV_SM2_CTX *)vpsm2ctx;
  if (ctx->mdsize != 0 && tbslen != ctx->mdsize)
    return 0;
  return ossl_sm2_internal_verify(tbs, (int)tbslen, sig, (int)siglen, ctx->ec);
}

c_fn static void free_md(PROV_SM2_CTX * ctx) {
  EVP_MD_CTX_free(ctx->mdctx);
  EVP_MD_free(ctx->md);
  ctx->mdctx = ((void *)0);
  ctx->md = ((void *)0);
}

c_fn static int sm2sig_digest_signverify_init(void * vpsm2ctx, const char * mdname, void * ec, const OSSL_PARAM * params) {
  PROV_SM2_CTX * ctx = (PROV_SM2_CTX *)vpsm2ctx;
  int md_nid;
  WPACKET pkt;
  int ret = 0;
  unsigned char * aid = ((void *)0);
  ctx->flag_compute_z_digest = 1;
  if (!sm2sig_signature_init(vpsm2ctx, ec, params) || !sm2sig_set_mdname(ctx, mdname))
    return ret;
  if (ctx->mdctx == ((void *)0)) {
    ctx->mdctx = EVP_MD_CTX_new();
    if (ctx->mdctx == ((void *)0))
      goto error;
  }
  md_nid = EVP_MD_get_type(ctx->md);
  ctx->aid_len = 0;
  if (WPACKET_init_der(&pkt, ctx->aid_buf, (sizeof((ctx->aid_buf)))) && ossl_DER_w_algorithmIdentifier_SM2_with_MD(&pkt, -1, ctx->ec, md_nid) && WPACKET_finish(&pkt)) {
    WPACKET_get_total_written(&pkt, &ctx->aid_len);
    aid = WPACKET_get_curr(&pkt);
  }
  WPACKET_cleanup(&pkt);
  if (aid != ((void *)0) && ctx->aid_len != 0)
    memmove(ctx->aid_buf, aid, ctx->aid_len);
  if (!EVP_DigestInit_ex2(ctx->mdctx, ctx->md, params))
    goto error;
  ret = 1;
  error:
  return ret;
}

c_fn static int sm2sig_compute_z_digest(PROV_SM2_CTX * ctx) {
  uint8_t * z = ((void *)0);
  int ret = 1;
  if (ctx->flag_compute_z_digest) {
    ctx->flag_compute_z_digest = 0;
    if ((z = CRYPTO_zalloc(ctx->mdsize, "providers/implementations/signature/sm2_sig.c", 273)) == ((void *)0) || !ossl_sm2_compute_z_digest(z, ctx->md, ctx->id, ctx->id_len, ctx->ec) || !EVP_DigestUpdate(ctx->mdctx, z, ctx->mdsize))
      ret = 0;
    CRYPTO_free(z, "providers/implementations/signature/sm2_sig.c", 279);
  }
  return ret;
}

c_fn static int sm2sig_digest_signverify_update(void * vpsm2ctx, const unsigned char * data, size_t datalen) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  if (psm2ctx == ((void *)0) || psm2ctx->mdctx == ((void *)0))
    return 0;
  return sm2sig_compute_z_digest(psm2ctx) && EVP_DigestUpdate(psm2ctx->mdctx, data, datalen);
}

c_fn static int sm2sig_digest_sign_final(void * vpsm2ctx, unsigned char * sig, size_t * siglen, size_t sigsize) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  unsigned char digest[64];
  unsigned int dlen = 0;
  if (psm2ctx == ((void *)0) || psm2ctx->mdctx == ((void *)0))
    return 0;
  if (sig != ((void *)0)) {
    if (!(sm2sig_compute_z_digest(psm2ctx) && EVP_DigestFinal_ex(psm2ctx->mdctx, digest, &dlen)))
      return 0;
  }
  return sm2sig_sign(vpsm2ctx, sig, siglen, sigsize, digest, (size_t)dlen);
}

c_fn static int sm2sig_digest_verify_final(void * vpsm2ctx, const unsigned char * sig, size_t siglen) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  unsigned char digest[64];
  unsigned int dlen = 0;
  int md_size;
  if (psm2ctx == ((void *)0) || psm2ctx->mdctx == ((void *)0))
    return 0;
  md_size = EVP_MD_get_size(psm2ctx->md);
  if (md_size <= 0 || md_size > (int)(sizeof((digest))))
    return 0;
  if (!(sm2sig_compute_z_digest(psm2ctx) && EVP_DigestFinal_ex(psm2ctx->mdctx, digest, &dlen)))
    return 0;
  return sm2sig_verify(vpsm2ctx, sig, siglen, digest, (size_t)dlen);
}

c_fn static void sm2sig_freectx(void * vpsm2ctx) {
  PROV_SM2_CTX * ctx = (PROV_SM2_CTX *)vpsm2ctx;
  free_md(ctx);
  EC_KEY_free(ctx->ec);
  CRYPTO_free(ctx->propq, "providers/implementations/signature/sm2_sig.c", 348);
  CRYPTO_free(ctx->id, "providers/implementations/signature/sm2_sig.c", 349);
  CRYPTO_free(ctx, "providers/implementations/signature/sm2_sig.c", 350);
}

c_fn static void * sm2sig_dupctx(void * vpsm2ctx) {
  PROV_SM2_CTX * srcctx = (PROV_SM2_CTX *)vpsm2ctx;
  PROV_SM2_CTX * dstctx;
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/signature/sm2_sig.c", 358);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  dstctx->ec = ((void *)0);
  dstctx->propq = ((void *)0);
  dstctx->md = ((void *)0);
  dstctx->mdctx = ((void *)0);
  dstctx->id = ((void *)0);
  if (srcctx->ec != ((void *)0) && !EC_KEY_up_ref(srcctx->ec))
    goto err;
  dstctx->ec = srcctx->ec;
  if (srcctx->propq != ((void *)0)) {
    dstctx->propq = CRYPTO_strdup(srcctx->propq, "providers/implementations/signature/sm2_sig.c", 374);
    if (dstctx->propq == ((void *)0))
      goto err;
  }
  if (srcctx->md != ((void *)0) && !EVP_MD_up_ref(srcctx->md))
    goto err;
  dstctx->md = srcctx->md;
  if (srcctx->mdctx != ((void *)0)) {
    dstctx->mdctx = EVP_MD_CTX_new();
    if (dstctx->mdctx == ((void *)0) || !EVP_MD_CTX_copy_ex(dstctx->mdctx, srcctx->mdctx))
      goto err;
  }
  if (srcctx->id != ((void *)0)) {
    dstctx->id = CRYPTO_malloc(srcctx->id_len, "providers/implementations/signature/sm2_sig.c", 391);
    if (dstctx->id == ((void *)0))
      goto err;
    dstctx->id_len = srcctx->id_len;
    memcpy(dstctx->id, srcctx->id, srcctx->id_len);
  }
  return dstctx;
  err:
  sm2sig_freectx(dstctx);
  return ((void *)0);
}

c_fn static int sm2sig_get_ctx_params(void * vpsm2ctx, OSSL_PARAM * params) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  struct sm2sig_get_ctx_params_st p;
  if (psm2ctx == ((void *)0) || !sm2sig_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.algid != ((void *)0) && !OSSL_PARAM_set_octet_string(p.algid, psm2ctx->aid_len == 0 ? ((void *)0) : psm2ctx->aid_buf, psm2ctx->aid_len))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, psm2ctx->mdsize))
    return 0;
  if (p.digest != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.digest, psm2ctx->md == ((void *)0) ? psm2ctx->mdname : EVP_MD_get0_name(psm2ctx->md)))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * sm2sig_gettable_ctx_params(void * vpsm2ctx, void * provctx) {
  return sm2sig_get_ctx_params_list;
}

c_fn static int sm2sig_set_ctx_params(void * vpsm2ctx, const OSSL_PARAM * params) {
  static const uint8_t sm2_tls_id[23] = {
    84, 76, 83, 118, 49, 46, 51, 43,
    71, 77, 43, 67, 105, 112, 104, 101,
    114, 43, 83, 117, 105, 116, 101
  };
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  struct sm2sig_set_ctx_params_st p;
  size_t mdsize;
  if (psm2ctx == ((void *)0) || !sm2sig_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.distid != ((void *)0)) {
    void * tmp_id = ((void *)0);
    size_t tmp_idlen = 0;
    if (!psm2ctx->flag_compute_z_digest)
      return 0;
    if ((p.distid->data != ((void *)0)) && !OSSL_PARAM_get_octet_string(p.distid, &tmp_id, 0, &tmp_idlen))
      return 0;
    CRYPTO_free(psm2ctx->id, "providers/implementations/signature/sm2_sig.c", 472);
    psm2ctx->id = tmp_id;
    psm2ctx->id_len = tmp_idlen;
  } else
    if (p.tlsver != ((void *)0)) {
      unsigned int ver = 0;
      if (!psm2ctx->flag_compute_z_digest || !OSSL_PARAM_get_uint(p.tlsver, &ver))
        return 0;
      if (ver == 772) {
        CRYPTO_free(psm2ctx->id, "providers/implementations/signature/sm2_sig.c", 482);
        psm2ctx->id_len = (sizeof((sm2_tls_id)));
        psm2ctx->id = CRYPTO_memdup((sm2_tls_id), psm2ctx->id_len, "providers/implementations/signature/sm2_sig.c", 484);
      }
    }
  if (p.size != ((void *)0) && (!OSSL_PARAM_get_size_t(p.size, &mdsize) || mdsize != psm2ctx->mdsize))
    return 0;
  if (p.digest != ((void *)0)) {
    char * mdname = ((void *)0);
    if (!OSSL_PARAM_get_utf8_string(p.digest, &mdname, 0))
      return 0;
    if (!sm2sig_set_mdname(psm2ctx, mdname)) {
      CRYPTO_free(mdname, "providers/implementations/signature/sm2_sig.c", 503);
      return 0;
    }
    CRYPTO_free(mdname, "providers/implementations/signature/sm2_sig.c", 506);
  }
  return 1;
}

c_fn static const OSSL_PARAM * sm2sig_settable_ctx_params(void * vpsm2ctx, void * provctx) {
  return sm2sig_set_ctx_params_list;
}

c_fn static int sm2sig_get_ctx_md_params(void * vpsm2ctx, OSSL_PARAM * params) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  if (psm2ctx->mdctx == ((void *)0))
    return 0;
  return EVP_MD_CTX_get_params(psm2ctx->mdctx, params);
}

c_fn static const OSSL_PARAM * sm2sig_gettable_ctx_md_params(void * vpsm2ctx) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  if (psm2ctx->md == ((void *)0))
    return 0;
  return EVP_MD_gettable_ctx_params(psm2ctx->md);
}

c_fn static int sm2sig_set_ctx_md_params(void * vpsm2ctx, const OSSL_PARAM * params) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  if (psm2ctx->mdctx == ((void *)0))
    return 0;
  return EVP_MD_CTX_set_params(psm2ctx->mdctx, params);
}

c_fn static const OSSL_PARAM * sm2sig_settable_ctx_md_params(void * vpsm2ctx) {
  PROV_SM2_CTX * psm2ctx = (PROV_SM2_CTX *)vpsm2ctx;
  if (psm2ctx->md == ((void *)0))
    return 0;
  return EVP_MD_settable_ctx_params(psm2ctx->md);
}

c_global const OSSL_DISPATCH ossl_sm2_signature_functions[22] = {
  { 1, (void (*)(void))sm2sig_newctx }, { 2, (void (*)(void))sm2sig_signature_init }, { 3, (void (*)(void))sm2sig_sign }, { 4, (void (*)(void))sm2sig_signature_init }, { 5, (void (*)(void))sm2sig_verify }, { 8, (void (*)(void))sm2sig_digest_signverify_init }, { 9, (void (*)(void))sm2sig_digest_signverify_update }, { 10, (void (*)(void))sm2sig_digest_sign_final },
  { 12, (void (*)(void))sm2sig_digest_signverify_init }, { 13, (void (*)(void))sm2sig_digest_signverify_update }, { 14, (void (*)(void))sm2sig_digest_verify_final }, { 16, (void (*)(void))sm2sig_freectx }, { 17, (void (*)(void))sm2sig_dupctx }, { 18, (void (*)(void))sm2sig_get_ctx_params }, { 19, (void (*)(void))sm2sig_gettable_ctx_params }, { 20, (void (*)(void))sm2sig_set_ctx_params },
  { 21, (void (*)(void))sm2sig_settable_ctx_params }, { 22, (void (*)(void))sm2sig_get_ctx_md_params }, { 23, (void (*)(void))sm2sig_gettable_ctx_md_params }, { 24, (void (*)(void))sm2sig_set_ctx_md_params }, { 25, (void (*)(void))sm2sig_settable_ctx_md_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsSignature.Sm2Sig
