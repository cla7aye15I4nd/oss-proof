import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsSignature.EcdsaSig

open C99

c_tu_begin sourceTU "providers/implementations/signature/ecdsa_sig.c"


c_typedef unsigned long size_t;

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void BN_clear_free(BIGNUM * a);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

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

c_typedef_fn int OSSL_FUNC_signature_digest_sign_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_init_fn(void *, const char *, void *, const OSSL_PARAM *);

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

c_global extern const char *const OSSL_SIGNATURE_PARAM_digest_size;

c_global extern const char *const OSSL_SIGNATURE_PARAM_nonce_type;

c_global extern const char *const OSSL_SIGNATURE_PARAM_properties;

c_global extern const char *const OSSL_SIGNATURE_PARAM_signature;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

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

c_proto extern int ECDSA_sign_ex(int type, const unsigned char * dgst, int dgstlen, unsigned char * sig, unsigned int * siglen, const BIGNUM * kinv, const BIGNUM * rp, EC_KEY * eckey);

c_proto extern int ECDSA_verify(int type, const unsigned char * dgst, int dgstlen, const unsigned char * sig, int siglen, EC_KEY * eckey);

c_proto extern int ECDSA_size(const EC_KEY * eckey);

c_proto int ossl_digest_get_approved_nid(const EVP_MD * md);

c_proto int ossl_ecdsa_deterministic_sign(const unsigned char * dgst, int dlen, unsigned char * sig, unsigned int * siglen, EC_KEY * eckey, unsigned int nonce_type, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq);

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

c_proto int ossl_DER_w_algorithmIdentifier_ECDSA_with_MD(WPACKET * pkt, int cont, EC_KEY * ec, int mdnid);

c_struct ecdsa_all_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * propq;
  OSSL_PARAM * size;
  OSSL_PARAM * nonce;
  OSSL_PARAM * sig;
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ecdsa_get_ctx_params_list[5] = { { (("algorithm-id")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("digest-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("nonce-type")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ecdsa_get_ctx_params_st {
  OSSL_PARAM * algid;
  OSSL_PARAM * digest;
  OSSL_PARAM * nonce;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int ecdsa_get_ctx_params_decoder(const OSSL_PARAM * p, struct ecdsa_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_algorithm_id ? 2481 : s == OSSL_SIGNATURE_PARAM_digest ? 1366 : s == OSSL_SIGNATURE_PARAM_digest_size ? 2948 : s == OSSL_SIGNATURE_PARAM_nonce_type ? 3325 : -1) {
        default:
          break;
        case 2481:
          goto ossl_signature_param_algorithm_id;
        case 1366:
          goto ossl_signature_param_digest;
        case 2948:
          goto ossl_signature_param_digest_size;
        case 3325:
          goto ossl_signature_param_nonce_type;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        if (__builtin_expect(!!(strcmp("lgorithm-id", s + 1) == 0), 1)) {
          ossl_signature_param_algorithm_id:
          if (__builtin_expect(!!(r->algid != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 100, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                        (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 136, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      r->size = (OSSL_PARAM *)p;
                    }
                  break;
                  case '\x00':
                    ossl_signature_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 147, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
      case 'f':
        break;
      case 'n':
        if (__builtin_expect(!!(strcmp("once-type", s + 1) == 0), 1)) {
          ossl_signature_param_nonce_type:
          if (__builtin_expect(!!(r->nonce != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 178, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->nonce = (OSSL_PARAM *)p;
        }
      break;
      case 'v':
        break;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ecdsa_set_ctx_params_list[5] = { { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("nonce-type")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ecdsa_set_ctx_params_decoder(const OSSL_PARAM * p, struct ecdsa_all_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_digest ? 1366 : s == OSSL_SIGNATURE_PARAM_digest_size ? 2948 : s == OSSL_SIGNATURE_PARAM_nonce_type ? 3325 : s == OSSL_SIGNATURE_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1366:
          goto ossl_signature_param_digest;
        case 2948:
          goto ossl_signature_param_digest_size;
        case 3325:
          goto ossl_signature_param_nonce_type;
        case 1599:
          goto ossl_signature_param_properties;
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
                    switch (s[7]) {
                    default:
                      break;
                    case 'c':
                      break;
                    case 's':
                      if (__builtin_expect(!!(strcmp("ize", s + 8) == 0), 1)) {
                        ossl_signature_param_digest_size:
                        if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 341, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->size = (OSSL_PARAM *)p;
                      }
                    }
                  break;
                  case '\x00':
                    ossl_signature_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 353, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'a':
          break;
        case 'e':
          break;
        }
      break;
      case 'n':
        if (__builtin_expect(!!(strcmp("once-type", s + 1) == 0), 1)) {
          ossl_signature_param_nonce_type:
          if (__builtin_expect(!!(r->nonce != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 404, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->nonce = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_signature_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 416, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ecdsa_sigalg_set_ctx_params_list[3] = { { (("signature")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("nonce-type")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ecdsa_sigalg_set_ctx_params_decoder(const OSSL_PARAM * p, struct ecdsa_all_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SIGNATURE_PARAM_nonce_type ? 3325 : s == OSSL_SIGNATURE_PARAM_signature ? 3508 : -1) {
        default:
          break;
        case 3325:
          goto ossl_signature_param_nonce_type;
        case 3508:
          goto ossl_signature_param_signature;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        break;
      case 'k':
        switch (s[1]) {
        default:
          break;
        case 'a':
          break;
        case 'e':
          break;
        }
      break;
      case 'n':
        if (__builtin_expect(!!(strcmp("once-type", s + 1) == 0), 1)) {
          ossl_signature_param_nonce_type:
          if (__builtin_expect(!!(r->nonce != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 560, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->nonce = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ignature", s + 1) == 0), 1)) {
          ossl_signature_param_signature:
          if (__builtin_expect(!!(r->sig != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/signature/ecdsa_sig.inc", 572, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->sig = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * ecdsa_newctx(void * arg0, const char * arg1);

c_proto static int ecdsa_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sign(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int ecdsa_signverify_message_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int ecdsa_sign_message_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int ecdsa_verify(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4);

c_proto static int ecdsa_verify_message_final(void * arg0);

c_proto static int ecdsa_digest_sign_init(void * arg0, const char * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int ecdsa_digest_signverify_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int ecdsa_digest_sign_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int ecdsa_digest_verify_init(void * arg0, const char * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int ecdsa_digest_verify_final(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static void ecdsa_freectx(void * arg0);

c_proto static void * ecdsa_dupctx(void * arg0);

c_proto static const char * * ecdsa_sigalg_query_key_types(void);

c_proto static int ecdsa_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ecdsa_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int ecdsa_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ecdsa_settable_ctx_params(void * arg0, void * arg1);

c_proto static int ecdsa_get_ctx_md_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ecdsa_gettable_ctx_md_params(void * arg0);

c_proto static int ecdsa_set_ctx_md_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ecdsa_settable_ctx_md_params(void * arg0);

c_proto static int ecdsa_sigalg_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ecdsa_sigalg_settable_ctx_params(void * arg0, void * arg1);

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  char * propq;
  EC_KEY * ec;
  int operation;
  unsigned int flag_sigalg : 1;
  unsigned int flag_allow_md : 1;
  unsigned char aid_buf[256];
  size_t aid_len;
  char mdname[50];
  EVP_MD * md;
  EVP_MD_CTX * mdctx;
  size_t mdsize;
  unsigned char * sig;
  size_t siglen;
  BIGNUM * kinv;
  BIGNUM * r;
  unsigned int nonce_type;
} PROV_ECDSA_CTX;

c_fn static void * ecdsa_newctx(void * provctx, const char * propq) {
  PROV_ECDSA_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof(PROV_ECDSA_CTX)), "providers/implementations/signature/ecdsa_sig.c", 176);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->flag_allow_md = 1;
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  if (propq != ((void *)0) && (ctx->propq = CRYPTO_strdup(propq, "providers/implementations/signature/ecdsa_sig.c", 186)) == ((void *)0)) {
    CRYPTO_free(ctx, "providers/implementations/signature/ecdsa_sig.c", 187);
    ctx = ((void *)0);
  }
  return ctx;
}

c_fn static int ecdsa_setup_md(PROV_ECDSA_CTX * ctx, const char * mdname, const char * mdprops, const char * desc) {
  EVP_MD * md = ((void *)0);
  size_t mdname_len;
  int md_nid;
  int md_size;
  WPACKET pkt;
  unsigned char * aid = ((void *)0);
  if (mdname == ((void *)0))
    return 1;
  mdname_len = strlen(mdname);
  if (mdname_len >= (sizeof((ctx->mdname)))) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/ecdsa_sig.c", 208, __func__), ERR_set_error)(57, 122, "%s exceeds name buffer length", mdname);
    return 0;
  }
  if (mdprops == ((void *)0))
    mdprops = ctx->propq;
  md = EVP_MD_fetch(ctx->libctx, mdname, mdprops);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/ecdsa_sig.c", 216, __func__), ERR_set_error)(57, 122, "%s could not be fetched", mdname);
    return 0;
  }
  md_size = EVP_MD_get_size(md);
  if (md_size <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/ecdsa_sig.c", 222, __func__), ERR_set_error)(57, 122, "%s has invalid md size %d", mdname, md_size);
    goto err;
  }
  md_nid = ossl_digest_get_approved_nid(md);
  if (EVP_MD_xof(md)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/ecdsa_sig.c", 236, __func__), ERR_set_error)((57), (183), ((void *)0));
    goto err;
  }
  if (!ctx->flag_allow_md) {
    if (ctx->mdname[0] != '\x00' && !EVP_MD_is_a(md, ctx->mdname)) {
      (ERR_new(), ERR_set_debug("providers/implementations/signature/ecdsa_sig.c", 258, __func__), ERR_set_error)(57, 174, "digest %s != %s", mdname, ctx->mdname);
      goto err;
    }
    EVP_MD_free(md);
    return 1;
  }
  EVP_MD_CTX_free(ctx->mdctx);
  EVP_MD_free(ctx->md);
  ctx->aid_len = 0;
  if (md_nid != 0) {
    if (WPACKET_init_der(&pkt, ctx->aid_buf, (sizeof((ctx->aid_buf)))) && ossl_DER_w_algorithmIdentifier_ECDSA_with_MD(&pkt, -1, ctx->ec, md_nid) && WPACKET_finish(&pkt)) {
      WPACKET_get_total_written(&pkt, &ctx->aid_len);
      aid = WPACKET_get_curr(&pkt);
    }
    WPACKET_cleanup(&pkt);
    if (aid != ((void *)0) && ctx->aid_len != 0)
      memmove(ctx->aid_buf, aid, ctx->aid_len);
  }
  ctx->mdctx = ((void *)0);
  ctx->md = md;
  ctx->mdsize = (size_t)md_size;
  OPENSSL_strlcpy(ctx->mdname, mdname, (sizeof((ctx->mdname))));
  return 1;
  err:
  EVP_MD_free(md);
  return 0;
}

c_fn static int ecdsa_signverify_init(PROV_ECDSA_CTX * ctx, void * ec, OSSL_FUNC_signature_set_ctx_params_fn * set_ctx_params, const OSSL_PARAM * params, int operation, const char * desc) {
  if (!ossl_prov_is_running() || ctx == ((void *)0))
    return 0;
  if (ec == ((void *)0) && ctx->ec == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/ecdsa_sig.c", 309, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (ec != ((void *)0)) {
    if (!EC_KEY_up_ref(ec))
      return 0;
    EC_KEY_free(ctx->ec);
    ctx->ec = ec;
  }
  ctx->operation = operation;
  if (!set_ctx_params(ctx, params))
    return 0;
  return 1;
}

c_fn static int ecdsa_sign_init(void * vctx, void * ec, const OSSL_PARAM * params) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  return ecdsa_signverify_init(ctx, ec, ecdsa_set_ctx_params, params, (1 << 4), "ECDSA Sign Init");
}

c_fn static int ecdsa_sign_directly(void * vctx, unsigned char * sig, size_t * siglen, size_t sigsize, const unsigned char * tbs, size_t tbslen) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  int ret;
  unsigned int sltmp;
  size_t ecsize = ECDSA_size(ctx->ec);
  if (!ossl_prov_is_running())
    return 0;
  if (sig == ((void *)0)) {
    *siglen = ecsize;
    return 1;
  }
  if (sigsize < (size_t)ecsize)
    return 0;
  if (ctx->mdsize != 0 && tbslen != ctx->mdsize)
    return 0;
  if (ctx->nonce_type != 0) {
    const char * mdname = ((void *)0);
    if (ctx->mdname[0] != '\x00')
      mdname = ctx->mdname;
    ret = ossl_ecdsa_deterministic_sign(tbs, (int)tbslen, sig, &sltmp, ctx->ec, ctx->nonce_type, mdname, ctx->libctx, ctx->propq);
  } else {
    ret = ECDSA_sign_ex(0, tbs, (int)tbslen, sig, &sltmp, ctx->kinv, ctx->r, ctx->ec);
  }
  if (ret <= 0)
    return 0;
  *siglen = sltmp;
  return 1;
}

c_fn static int ecdsa_signverify_message_update(void * vctx, const unsigned char * data, size_t datalen) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (ctx == ((void *)0))
    return 0;
  return EVP_DigestUpdate(ctx->mdctx, data, datalen);
}

c_fn static int ecdsa_sign_message_final(void * vctx, unsigned char * sig, size_t * siglen, size_t sigsize) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  unsigned char digest[64];
  unsigned int dlen = 0;
  if (!ossl_prov_is_running() || ctx == ((void *)0))
    return 0;
  if (ctx->mdctx == ((void *)0))
    return 0;
  if (sig != ((void *)0) && !EVP_DigestFinal_ex(ctx->mdctx, digest, &dlen))
    return 0;
  return ecdsa_sign_directly(vctx, sig, siglen, sigsize, digest, dlen);
}

c_fn static int ecdsa_sign(void * vctx, unsigned char * sig, size_t * siglen, size_t sigsize, const unsigned char * tbs, size_t tbslen) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (ctx->operation == (1 << 14)) {
    if (sig == ((void *)0))
      return ecdsa_sign_message_final(ctx, sig, siglen, sigsize);
    if (ecdsa_signverify_message_update(ctx, tbs, tbslen) <= 0)
      return 0;
    return ecdsa_sign_message_final(ctx, sig, siglen, sigsize);
  }
  return ecdsa_sign_directly(ctx, sig, siglen, sigsize, tbs, tbslen);
}

c_fn static int ecdsa_verify_init(void * vctx, void * ec, const OSSL_PARAM * params) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  return ecdsa_signverify_init(ctx, ec, ecdsa_set_ctx_params, params, (1 << 5), "ECDSA Verify Init");
}

c_fn static int ecdsa_verify_directly(void * vctx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (!ossl_prov_is_running() || (ctx->mdsize != 0 && tbslen != ctx->mdsize))
    return 0;
  return ECDSA_verify(0, tbs, (int)tbslen, sig, (int)siglen, ctx->ec);
}

c_fn static int ecdsa_verify_set_sig(void * vctx, const unsigned char * sig, size_t siglen) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  OSSL_PARAM params[2];
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_signature, (unsigned char *)sig, siglen);
  params[1] = OSSL_PARAM_construct_end();
  return ecdsa_sigalg_set_ctx_params(ctx, params);
}

c_fn static int ecdsa_verify_message_final(void * vctx) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  unsigned char digest[64];
  unsigned int dlen = 0;
  if (!ossl_prov_is_running() || ctx == ((void *)0) || ctx->mdctx == ((void *)0))
    return 0;
  if (!EVP_DigestFinal_ex(ctx->mdctx, digest, &dlen))
    return 0;
  return ecdsa_verify_directly(vctx, ctx->sig, ctx->siglen, digest, dlen);
}

c_fn static int ecdsa_verify(void * vctx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (ctx->operation == (1 << 15)) {
    if (ecdsa_verify_set_sig(ctx, sig, siglen) <= 0)
      return 0;
    if (ecdsa_signverify_message_update(ctx, tbs, tbslen) <= 0)
      return 0;
    return ecdsa_verify_message_final(ctx);
  }
  return ecdsa_verify_directly(ctx, sig, siglen, tbs, tbslen);
}

c_fn static int ecdsa_digest_signverify_init(void * vctx, const char * mdname, void * ec, const OSSL_PARAM * params, int operation, const char * desc) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (!ecdsa_signverify_init(vctx, ec, ecdsa_set_ctx_params, params, operation, desc))
    return 0;
  if (mdname != ((void *)0) && (mdname[0] == '\x00' || OPENSSL_strcasecmp(ctx->mdname, mdname) != 0) && !ecdsa_setup_md(ctx, mdname, ((void *)0), desc))
    return 0;
  ctx->flag_allow_md = 0;
  if (ctx->mdctx == ((void *)0)) {
    ctx->mdctx = EVP_MD_CTX_new();
    if (ctx->mdctx == ((void *)0))
      goto error;
  }
  if (!EVP_DigestInit_ex2(ctx->mdctx, ctx->md, params))
    goto error;
  return 1;
  error:
  EVP_MD_CTX_free(ctx->mdctx);
  ctx->mdctx = ((void *)0);
  return 0;
}

c_fn static int ecdsa_digest_sign_init(void * vctx, const char * mdname, void * ec, const OSSL_PARAM * params) {
  return ecdsa_digest_signverify_init(vctx, mdname, ec, params, (1 << 14), "ECDSA Digest Sign Init");
}

c_fn static int ecdsa_digest_signverify_update(void * vctx, const unsigned char * data, size_t datalen) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (ctx == ((void *)0) || ctx->mdctx == ((void *)0))
    return 0;
  if (ctx->flag_sigalg)
    return 0;
  return ecdsa_signverify_message_update(vctx, data, datalen);
}

c_fn static int ecdsa_digest_sign_final(void * vctx, unsigned char * sig, size_t * siglen, size_t sigsize) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  int ok = 0;
  if (ctx == ((void *)0))
    return 0;
  if (ctx->flag_sigalg)
    return 0;
  ok = ecdsa_sign_message_final(ctx, sig, siglen, sigsize);
  ctx->flag_allow_md = 1;
  return ok;
}

c_fn static int ecdsa_digest_verify_init(void * vctx, const char * mdname, void * ec, const OSSL_PARAM * params) {
  return ecdsa_digest_signverify_init(vctx, mdname, ec, params, (1 << 15), "ECDSA Digest Verify Init");
}

c_fn static int ecdsa_digest_verify_final(void * vctx, const unsigned char * sig, size_t siglen) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  int ok = 0;
  if (!ossl_prov_is_running() || ctx == ((void *)0) || ctx->mdctx == ((void *)0))
    return 0;
  if (ctx->flag_sigalg)
    return 0;
  if (ecdsa_verify_set_sig(ctx, sig, siglen))
    ok = ecdsa_verify_message_final(ctx);
  ctx->flag_allow_md = 1;
  return ok;
}

c_fn static void ecdsa_freectx(void * vctx) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  EVP_MD_CTX_free(ctx->mdctx);
  EVP_MD_free(ctx->md);
  CRYPTO_free(ctx->propq, "providers/implementations/signature/ecdsa_sig.c", 647);
  CRYPTO_free(ctx->sig, "providers/implementations/signature/ecdsa_sig.c", 648);
  EC_KEY_free(ctx->ec);
  BN_clear_free(ctx->kinv);
  BN_clear_free(ctx->r);
  CRYPTO_free(ctx, "providers/implementations/signature/ecdsa_sig.c", 652);
}

c_fn static void * ecdsa_dupctx(void * vctx) {
  PROV_ECDSA_CTX * srcctx = (PROV_ECDSA_CTX *)vctx;
  PROV_ECDSA_CTX * dstctx;
  if (!ossl_prov_is_running() || srcctx->kinv != ((void *)0) || srcctx->r != ((void *)0) || (dstctx = CRYPTO_memdup((srcctx), (sizeof((*srcctx))), "providers/implementations/signature/ecdsa_sig.c", 664)) == ((void *)0))
    return ((void *)0);
  dstctx->ec = ((void *)0);
  dstctx->propq = ((void *)0);
  dstctx->md = ((void *)0);
  dstctx->mdctx = ((void *)0);
  dstctx->sig = ((void *)0);
  if (srcctx->ec != ((void *)0) && !EC_KEY_up_ref(srcctx->ec))
    goto err;
  dstctx->ec = srcctx->ec;
  if (srcctx->md != ((void *)0) && !EVP_MD_up_ref(srcctx->md))
    goto err;
  dstctx->md = srcctx->md;
  if (srcctx->mdctx != ((void *)0) && ((dstctx->mdctx = EVP_MD_CTX_new()) == ((void *)0) || !EVP_MD_CTX_copy_ex(dstctx->mdctx, srcctx->mdctx)))
    goto err;
  if (srcctx->propq != ((void *)0) && (dstctx->propq = CRYPTO_strdup(srcctx->propq, "providers/implementations/signature/ecdsa_sig.c", 686)) == ((void *)0))
    goto err;
  if (srcctx->sig != ((void *)0) && (dstctx->sig = CRYPTO_memdup((srcctx->sig), srcctx->siglen, "providers/implementations/signature/ecdsa_sig.c", 689)) == ((void *)0))
    goto err;
  return dstctx;
  err:
  ecdsa_freectx(dstctx);
  return ((void *)0);
}

c_fn static int ecdsa_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  struct ecdsa_get_ctx_params_st p;
  if (ctx == ((void *)0) || !ecdsa_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.algid != ((void *)0) && !OSSL_PARAM_set_octet_string(p.algid, ctx->aid_len == 0 ? ((void *)0) : ctx->aid_buf, ctx->aid_len))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, ctx->mdsize))
    return 0;
  if (p.digest != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.digest, ctx->md == ((void *)0) ? ctx->mdname : EVP_MD_get0_name(ctx->md)))
    return 0;
  if (p.nonce != ((void *)0) && !OSSL_PARAM_set_uint(p.nonce, ctx->nonce_type))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * ecdsa_gettable_ctx_params(void * vctx, void * provctx) {
  return ecdsa_get_ctx_params_list;
}

c_fn static int ecdsa_common_set_ctx_params(PROV_ECDSA_CTX * ctx, const struct ecdsa_all_set_ctx_params_st * p) {
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (p->nonce != ((void *)0) && !OSSL_PARAM_get_uint(p->nonce, &ctx->nonce_type))
    return 0;
  return 1;
}

c_fn static int ecdsa_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  struct ecdsa_all_set_ctx_params_st p;
  size_t mdsize = 0;
  int ret;
  if (ctx == ((void *)0) || !ecdsa_set_ctx_params_decoder(params, &p))
    return 0;
  if ((ret = ecdsa_common_set_ctx_params(ctx, &p)) <= 0)
    return ret;
  if (p.digest != ((void *)0)) {
    char mdname[50] = "";
    char * pmdname = mdname;
    char mdprops[256] = "";
    char * pmdprops = mdprops;
    if (!OSSL_PARAM_get_utf8_string(p.digest, &pmdname, (sizeof((mdname)))))
      return 0;
    if (p.propq != ((void *)0) && !OSSL_PARAM_get_utf8_string(p.propq, &pmdprops, (sizeof((mdprops)))))
      return 0;
    if (!ecdsa_setup_md(ctx, mdname, mdprops, "ECDSA Set Ctx"))
      return 0;
  }
  if (p.size != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.size, &mdsize) || (!ctx->flag_allow_md && mdsize != ctx->mdsize))
      return 0;
    ctx->mdsize = mdsize;
  }
  return 1;
}

c_fn static const OSSL_PARAM * ecdsa_settable_ctx_params(void * vctx, void * provctx) {
  return ecdsa_set_ctx_params_list;
}

c_fn static int ecdsa_get_ctx_md_params(void * vctx, OSSL_PARAM * params) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (ctx->mdctx == ((void *)0))
    return 0;
  return EVP_MD_CTX_get_params(ctx->mdctx, params);
}

c_fn static const OSSL_PARAM * ecdsa_gettable_ctx_md_params(void * vctx) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (ctx->md == ((void *)0))
    return 0;
  return EVP_MD_gettable_ctx_params(ctx->md);
}

c_fn static int ecdsa_set_ctx_md_params(void * vctx, const OSSL_PARAM * params) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (ctx->mdctx == ((void *)0))
    return 0;
  return EVP_MD_CTX_set_params(ctx->mdctx, params);
}

c_fn static const OSSL_PARAM * ecdsa_settable_ctx_md_params(void * vctx) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (ctx->md == ((void *)0))
    return 0;
  return EVP_MD_settable_ctx_params(ctx->md);
}

c_global const OSSL_DISPATCH ossl_ecdsa_signature_functions[22] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 4, (void (*)(void))ecdsa_verify_init }, { 5, (void (*)(void))ecdsa_verify }, { 8, (void (*)(void))ecdsa_digest_sign_init }, { 9, (void (*)(void))ecdsa_digest_signverify_update }, { 10, (void (*)(void))ecdsa_digest_sign_final },
  { 12, (void (*)(void))ecdsa_digest_verify_init }, { 13, (void (*)(void))ecdsa_digest_signverify_update }, { 14, (void (*)(void))ecdsa_digest_verify_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params }, { 20, (void (*)(void))ecdsa_set_ctx_params },
  { 21, (void (*)(void))ecdsa_settable_ctx_params }, { 22, (void (*)(void))ecdsa_get_ctx_md_params }, { 23, (void (*)(void))ecdsa_gettable_ctx_md_params }, { 24, (void (*)(void))ecdsa_set_ctx_md_params }, { 25, (void (*)(void))ecdsa_settable_ctx_md_params }, { 0, ((void *)0) }
};

c_fn static int ecdsa_sigalg_signverify_init(void * vctx, void * vec, OSSL_FUNC_signature_set_ctx_params_fn * set_ctx_params, const OSSL_PARAM * params, const char * mdname, int operation, const char * desc) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (!ecdsa_signverify_init(vctx, vec, set_ctx_params, params, operation, desc))
    return 0;
  if (!ecdsa_setup_md(ctx, mdname, ((void *)0), desc))
    return 0;
  ctx->flag_sigalg = 1;
  ctx->flag_allow_md = 0;
  if (ctx->mdctx == ((void *)0)) {
    ctx->mdctx = EVP_MD_CTX_new();
    if (ctx->mdctx == ((void *)0))
      goto error;
  }
  if (!EVP_DigestInit_ex2(ctx->mdctx, ctx->md, params))
    goto error;
  return 1;
  error:
  EVP_MD_CTX_free(ctx->mdctx);
  ctx->mdctx = ((void *)0);
  return 0;
}

c_fn static const char * * ecdsa_sigalg_query_key_types(void) {
  static const char * keytypes[2] = { "EC", ((void *)0) };
  return keytypes;
}

c_fn static const OSSL_PARAM * ecdsa_sigalg_settable_ctx_params(void * vctx, void * provctx) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  if (ctx != ((void *)0) && ctx->operation == (1 << 15))
    return ecdsa_sigalg_set_ctx_params_list;
  return ((void *)0);
}

c_fn static int ecdsa_sigalg_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_ECDSA_CTX * ctx = (PROV_ECDSA_CTX *)vctx;
  struct ecdsa_all_set_ctx_params_st p;
  int ret;
  if (ctx == ((void *)0) || !ecdsa_sigalg_set_ctx_params_decoder(params, &p))
    return 0;
  if ((ret = ecdsa_common_set_ctx_params(ctx, &p)) <= 0)
    return ret;
  if (ctx->operation == (1 << 15)) {
    if (p.sig != ((void *)0)) {
      CRYPTO_free(ctx->sig, "providers/implementations/signature/ecdsa_sig.c", 966);
      ctx->sig = ((void *)0);
      ctx->siglen = 0;
      if (!OSSL_PARAM_get_octet_string(p.sig, (void * *)&ctx->sig, 0, &ctx->siglen))
        return 0;
      if (ctx->siglen == 0) {
        CRYPTO_free(ctx->sig, "providers/implementations/signature/ecdsa_sig.c", 974);
        ctx->sig = ((void *)0);
        return 0;
      }
    }
  }
  return 1;
}

c_proto static int ecdsa_sha1_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha1_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha1_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha1_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int ecdsa_sha1_sign_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[21] = "ECDSA-SHA1 Sign Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA1", (1 << 4), desc);
}

c_fn static int ecdsa_sha1_sign_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[29] = "ECDSA-SHA1 Sign Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA1", (1 << 14), desc);
}

c_fn static int ecdsa_sha1_verify_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[23] = "ECDSA-SHA1 Verify Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA1", (1 << 5), desc);
}

c_fn static int ecdsa_sha1_verify_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[31] = "ECDSA-SHA1 Verify Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA1", (1 << 15), desc);
}

c_global const OSSL_DISPATCH ossl_ecdsa_sha1_signature_functions[19] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sha1_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 27, (void (*)(void))ecdsa_sha1_sign_message_init }, { 28, (void (*)(void))ecdsa_signverify_message_update }, { 29, (void (*)(void))ecdsa_sign_message_final }, { 4, (void (*)(void))ecdsa_sha1_verify_init }, { 5, (void (*)(void))ecdsa_verify },
  { 30, (void (*)(void))ecdsa_sha1_verify_message_init }, { 31, (void (*)(void))ecdsa_signverify_message_update }, { 32, (void (*)(void))ecdsa_verify_message_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 26, (void (*)(void))ecdsa_sigalg_query_key_types }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params },
  { 20, (void (*)(void))ecdsa_sigalg_set_ctx_params }, { 21, (void (*)(void))ecdsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int ecdsa_sha224_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha224_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha224_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha224_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int ecdsa_sha224_sign_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[25] = "ECDSA-SHA2-224 Sign Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-224", (1 << 4), desc);
}

c_fn static int ecdsa_sha224_sign_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[33] = "ECDSA-SHA2-224 Sign Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-224", (1 << 14), desc);
}

c_fn static int ecdsa_sha224_verify_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[27] = "ECDSA-SHA2-224 Verify Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-224", (1 << 5), desc);
}

c_fn static int ecdsa_sha224_verify_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[35] = "ECDSA-SHA2-224 Verify Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-224", (1 << 15), desc);
}

c_global const OSSL_DISPATCH ossl_ecdsa_sha224_signature_functions[19] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sha224_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 27, (void (*)(void))ecdsa_sha224_sign_message_init }, { 28, (void (*)(void))ecdsa_signverify_message_update }, { 29, (void (*)(void))ecdsa_sign_message_final }, { 4, (void (*)(void))ecdsa_sha224_verify_init }, { 5, (void (*)(void))ecdsa_verify },
  { 30, (void (*)(void))ecdsa_sha224_verify_message_init }, { 31, (void (*)(void))ecdsa_signverify_message_update }, { 32, (void (*)(void))ecdsa_verify_message_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 26, (void (*)(void))ecdsa_sigalg_query_key_types }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params },
  { 20, (void (*)(void))ecdsa_sigalg_set_ctx_params }, { 21, (void (*)(void))ecdsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int ecdsa_sha256_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha256_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha256_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha256_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int ecdsa_sha256_sign_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[25] = "ECDSA-SHA2-256 Sign Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-256", (1 << 4), desc);
}

c_fn static int ecdsa_sha256_sign_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[33] = "ECDSA-SHA2-256 Sign Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-256", (1 << 14), desc);
}

c_fn static int ecdsa_sha256_verify_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[27] = "ECDSA-SHA2-256 Verify Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-256", (1 << 5), desc);
}

c_fn static int ecdsa_sha256_verify_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[35] = "ECDSA-SHA2-256 Verify Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-256", (1 << 15), desc);
}

c_global const OSSL_DISPATCH ossl_ecdsa_sha256_signature_functions[19] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sha256_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 27, (void (*)(void))ecdsa_sha256_sign_message_init }, { 28, (void (*)(void))ecdsa_signverify_message_update }, { 29, (void (*)(void))ecdsa_sign_message_final }, { 4, (void (*)(void))ecdsa_sha256_verify_init }, { 5, (void (*)(void))ecdsa_verify },
  { 30, (void (*)(void))ecdsa_sha256_verify_message_init }, { 31, (void (*)(void))ecdsa_signverify_message_update }, { 32, (void (*)(void))ecdsa_verify_message_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 26, (void (*)(void))ecdsa_sigalg_query_key_types }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params },
  { 20, (void (*)(void))ecdsa_sigalg_set_ctx_params }, { 21, (void (*)(void))ecdsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int ecdsa_sha384_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha384_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha384_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha384_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int ecdsa_sha384_sign_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[25] = "ECDSA-SHA2-384 Sign Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-384", (1 << 4), desc);
}

c_fn static int ecdsa_sha384_sign_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[33] = "ECDSA-SHA2-384 Sign Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-384", (1 << 14), desc);
}

c_fn static int ecdsa_sha384_verify_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[27] = "ECDSA-SHA2-384 Verify Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-384", (1 << 5), desc);
}

c_fn static int ecdsa_sha384_verify_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[35] = "ECDSA-SHA2-384 Verify Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-384", (1 << 15), desc);
}

c_global const OSSL_DISPATCH ossl_ecdsa_sha384_signature_functions[19] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sha384_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 27, (void (*)(void))ecdsa_sha384_sign_message_init }, { 28, (void (*)(void))ecdsa_signverify_message_update }, { 29, (void (*)(void))ecdsa_sign_message_final }, { 4, (void (*)(void))ecdsa_sha384_verify_init }, { 5, (void (*)(void))ecdsa_verify },
  { 30, (void (*)(void))ecdsa_sha384_verify_message_init }, { 31, (void (*)(void))ecdsa_signverify_message_update }, { 32, (void (*)(void))ecdsa_verify_message_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 26, (void (*)(void))ecdsa_sigalg_query_key_types }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params },
  { 20, (void (*)(void))ecdsa_sigalg_set_ctx_params }, { 21, (void (*)(void))ecdsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int ecdsa_sha512_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha512_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha512_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha512_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int ecdsa_sha512_sign_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[25] = "ECDSA-SHA2-512 Sign Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-512", (1 << 4), desc);
}

c_fn static int ecdsa_sha512_sign_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[33] = "ECDSA-SHA2-512 Sign Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-512", (1 << 14), desc);
}

c_fn static int ecdsa_sha512_verify_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[27] = "ECDSA-SHA2-512 Verify Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-512", (1 << 5), desc);
}

c_fn static int ecdsa_sha512_verify_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[35] = "ECDSA-SHA2-512 Verify Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA2-512", (1 << 15), desc);
}

c_global const OSSL_DISPATCH ossl_ecdsa_sha512_signature_functions[19] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sha512_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 27, (void (*)(void))ecdsa_sha512_sign_message_init }, { 28, (void (*)(void))ecdsa_signverify_message_update }, { 29, (void (*)(void))ecdsa_sign_message_final }, { 4, (void (*)(void))ecdsa_sha512_verify_init }, { 5, (void (*)(void))ecdsa_verify },
  { 30, (void (*)(void))ecdsa_sha512_verify_message_init }, { 31, (void (*)(void))ecdsa_signverify_message_update }, { 32, (void (*)(void))ecdsa_verify_message_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 26, (void (*)(void))ecdsa_sigalg_query_key_types }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params },
  { 20, (void (*)(void))ecdsa_sigalg_set_ctx_params }, { 21, (void (*)(void))ecdsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int ecdsa_sha3_224_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_224_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_224_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_224_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int ecdsa_sha3_224_sign_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[25] = "ECDSA-SHA3-224 Sign Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-224", (1 << 4), desc);
}

c_fn static int ecdsa_sha3_224_sign_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[33] = "ECDSA-SHA3-224 Sign Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-224", (1 << 14), desc);
}

c_fn static int ecdsa_sha3_224_verify_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[27] = "ECDSA-SHA3-224 Verify Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-224", (1 << 5), desc);
}

c_fn static int ecdsa_sha3_224_verify_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[35] = "ECDSA-SHA3-224 Verify Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-224", (1 << 15), desc);
}

c_global const OSSL_DISPATCH ossl_ecdsa_sha3_224_signature_functions[19] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sha3_224_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 27, (void (*)(void))ecdsa_sha3_224_sign_message_init }, { 28, (void (*)(void))ecdsa_signverify_message_update }, { 29, (void (*)(void))ecdsa_sign_message_final }, { 4, (void (*)(void))ecdsa_sha3_224_verify_init }, { 5, (void (*)(void))ecdsa_verify },
  { 30, (void (*)(void))ecdsa_sha3_224_verify_message_init }, { 31, (void (*)(void))ecdsa_signverify_message_update }, { 32, (void (*)(void))ecdsa_verify_message_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 26, (void (*)(void))ecdsa_sigalg_query_key_types }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params },
  { 20, (void (*)(void))ecdsa_sigalg_set_ctx_params }, { 21, (void (*)(void))ecdsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int ecdsa_sha3_256_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_256_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_256_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_256_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int ecdsa_sha3_256_sign_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[25] = "ECDSA-SHA3-256 Sign Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-256", (1 << 4), desc);
}

c_fn static int ecdsa_sha3_256_sign_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[33] = "ECDSA-SHA3-256 Sign Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-256", (1 << 14), desc);
}

c_fn static int ecdsa_sha3_256_verify_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[27] = "ECDSA-SHA3-256 Verify Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-256", (1 << 5), desc);
}

c_fn static int ecdsa_sha3_256_verify_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[35] = "ECDSA-SHA3-256 Verify Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-256", (1 << 15), desc);
}

c_global const OSSL_DISPATCH ossl_ecdsa_sha3_256_signature_functions[19] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sha3_256_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 27, (void (*)(void))ecdsa_sha3_256_sign_message_init }, { 28, (void (*)(void))ecdsa_signverify_message_update }, { 29, (void (*)(void))ecdsa_sign_message_final }, { 4, (void (*)(void))ecdsa_sha3_256_verify_init }, { 5, (void (*)(void))ecdsa_verify },
  { 30, (void (*)(void))ecdsa_sha3_256_verify_message_init }, { 31, (void (*)(void))ecdsa_signverify_message_update }, { 32, (void (*)(void))ecdsa_verify_message_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 26, (void (*)(void))ecdsa_sigalg_query_key_types }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params },
  { 20, (void (*)(void))ecdsa_sigalg_set_ctx_params }, { 21, (void (*)(void))ecdsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int ecdsa_sha3_384_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_384_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_384_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_384_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int ecdsa_sha3_384_sign_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[25] = "ECDSA-SHA3-384 Sign Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-384", (1 << 4), desc);
}

c_fn static int ecdsa_sha3_384_sign_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[33] = "ECDSA-SHA3-384 Sign Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-384", (1 << 14), desc);
}

c_fn static int ecdsa_sha3_384_verify_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[27] = "ECDSA-SHA3-384 Verify Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-384", (1 << 5), desc);
}

c_fn static int ecdsa_sha3_384_verify_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[35] = "ECDSA-SHA3-384 Verify Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-384", (1 << 15), desc);
}

c_global const OSSL_DISPATCH ossl_ecdsa_sha3_384_signature_functions[19] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sha3_384_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 27, (void (*)(void))ecdsa_sha3_384_sign_message_init }, { 28, (void (*)(void))ecdsa_signverify_message_update }, { 29, (void (*)(void))ecdsa_sign_message_final }, { 4, (void (*)(void))ecdsa_sha3_384_verify_init }, { 5, (void (*)(void))ecdsa_verify },
  { 30, (void (*)(void))ecdsa_sha3_384_verify_message_init }, { 31, (void (*)(void))ecdsa_signverify_message_update }, { 32, (void (*)(void))ecdsa_verify_message_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 26, (void (*)(void))ecdsa_sigalg_query_key_types }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params },
  { 20, (void (*)(void))ecdsa_sigalg_set_ctx_params }, { 21, (void (*)(void))ecdsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static int ecdsa_sha3_512_sign_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_512_sign_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_512_verify_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int ecdsa_sha3_512_verify_message_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_fn static int ecdsa_sha3_512_sign_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[25] = "ECDSA-SHA3-512 Sign Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-512", (1 << 4), desc);
}

c_fn static int ecdsa_sha3_512_sign_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[33] = "ECDSA-SHA3-512 Sign Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-512", (1 << 14), desc);
}

c_fn static int ecdsa_sha3_512_verify_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[27] = "ECDSA-SHA3-512 Verify Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-512", (1 << 5), desc);
}

c_fn static int ecdsa_sha3_512_verify_message_init(void * vctx, void * vec, const OSSL_PARAM * params) {
  static const char desc[35] = "ECDSA-SHA3-512 Verify Message Init";
  return ecdsa_sigalg_signverify_init(vctx, vec, ecdsa_sigalg_set_ctx_params, params, "SHA3-512", (1 << 15), desc);
}

c_global const OSSL_DISPATCH ossl_ecdsa_sha3_512_signature_functions[19] = {
  { 1, (void (*)(void))ecdsa_newctx }, { 2, (void (*)(void))ecdsa_sha3_512_sign_init }, { 3, (void (*)(void))ecdsa_sign }, { 27, (void (*)(void))ecdsa_sha3_512_sign_message_init }, { 28, (void (*)(void))ecdsa_signverify_message_update }, { 29, (void (*)(void))ecdsa_sign_message_final }, { 4, (void (*)(void))ecdsa_sha3_512_verify_init }, { 5, (void (*)(void))ecdsa_verify },
  { 30, (void (*)(void))ecdsa_sha3_512_verify_message_init }, { 31, (void (*)(void))ecdsa_signverify_message_update }, { 32, (void (*)(void))ecdsa_verify_message_final }, { 16, (void (*)(void))ecdsa_freectx }, { 17, (void (*)(void))ecdsa_dupctx }, { 26, (void (*)(void))ecdsa_sigalg_query_key_types }, { 18, (void (*)(void))ecdsa_get_ctx_params }, { 19, (void (*)(void))ecdsa_gettable_ctx_params },
  { 20, (void (*)(void))ecdsa_sigalg_set_ctx_params }, { 21, (void (*)(void))ecdsa_sigalg_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsSignature.EcdsaSig
