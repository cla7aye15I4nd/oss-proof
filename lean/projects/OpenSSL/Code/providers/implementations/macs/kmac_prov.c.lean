import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsMacs.KmacProv

open C99

c_tu_begin sourceTU "providers/implementations/macs/kmac_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_mac_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_global extern const char *const OSSL_MAC_PARAM_block_size;

c_global extern const char *const OSSL_MAC_PARAM_custom;

c_global extern const char *const OSSL_MAC_PARAM_digest;

c_global extern const char *const OSSL_MAC_PARAM_key;

c_global extern const char *const OSSL_MAC_PARAM_properties;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_global extern const char *const OSSL_MAC_PARAM_xof;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_get_block_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_MD_CTX_copy(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestFinalXOF(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto int ossl_prov_digest_copy(PROV_DIGEST * dst, const PROV_DIGEST * src);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_proto int ossl_prov_is_running(void);

c_struct kmac_new_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int kmac_new_decoder(const OSSL_PARAM * p, struct kmac_new_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_digest ? 1366 : s == OSSL_MAC_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1366:
          goto ossl_mac_param_digest;
        case 1599:
          goto ossl_mac_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_mac_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/kmac_prov.inc", 64, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_mac_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/kmac_prov.inc", 76, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM kmac_get_ctx_params_list[3] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("block-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct kmac_get_ctx_params_st {
  OSSL_PARAM * bsize;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int kmac_get_ctx_params_decoder(const OSSL_PARAM * p, struct kmac_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_block_size ? 3237 : s == OSSL_MAC_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 3237:
          goto ossl_mac_param_block_size;
        case 2294:
          goto ossl_mac_param_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("lock-size", s + 1) == 0), 1)) {
          ossl_mac_param_block_size:
          if (__builtin_expect(!!(r->bsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/kmac_prov.inc", 146, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bsize = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_mac_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/kmac_prov.inc", 172, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM kmac_set_ctx_params_list[5] = { { (("xof")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("custom")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct kmac_set_ctx_params_st {
  OSSL_PARAM * custom;
  OSSL_PARAM * key;
  OSSL_PARAM * size;
  OSSL_PARAM * xof;
};

c_pp "__attribute__((unused))"
c_fn static int kmac_set_ctx_params_decoder(const OSSL_PARAM * p, struct kmac_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_custom ? 3879 : s == OSSL_MAC_PARAM_key ? 1142 : s == OSSL_MAC_PARAM_size ? 2294 : s == OSSL_MAC_PARAM_xof ? 4059 : -1) {
        default:
          break;
        case 3879:
          goto ossl_mac_param_custom;
        case 1142:
          goto ossl_mac_param_key;
        case 2294:
          goto ossl_mac_param_size;
        case 4059:
          goto ossl_mac_param_xof;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ustom", s + 1) == 0), 1)) {
          ossl_mac_param_custom:
          if (__builtin_expect(!!(r->custom != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/kmac_prov.inc", 265, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->custom = (OSSL_PARAM *)p;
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
              ossl_mac_param_key:
              if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/macs/kmac_prov.inc", 302, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->key = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'n':
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_mac_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/kmac_prov.inc", 330, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("of", s + 1) == 0), 1)) {
          ossl_mac_param_xof:
          if (__builtin_expect(!!(r->xof != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/kmac_prov.inc", 342, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xof = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto int ossl_sp800_185_right_encode(unsigned char * out, size_t out_max_len, size_t * out_len, size_t bits);

c_proto int ossl_sp800_185_encode_string(unsigned char * out, size_t out_max_len, size_t * out_len, const unsigned char * in, size_t in_len);

c_proto int ossl_sp800_185_bytepad(unsigned char * out, size_t out_len_max, size_t * out_len, const unsigned char * in1, size_t in1_len, const unsigned char * in2, size_t in2_len, size_t w);

c_proto static void * kmac128_new(void * arg0);

c_proto static void * kmac256_new(void * arg0);

c_proto static void * kmac_dup(void * arg0);

c_proto static void kmac_free(void * arg0);

c_proto static const OSSL_PARAM * kmac_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kmac_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kmac_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kmac_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int kmac_init(void * arg0, const unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static int kmac_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int kmac_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_global static const unsigned char kmac_string[6] = { 1, 32, 75, 77, 65, 67 };

c_struct kmac_data_st {
  void * provctx;
  EVP_MD_CTX * ctx;
  PROV_DIGEST digest;
  size_t out_len;
  size_t key_len;
  size_t custom_len;
  int xof_mode;
  unsigned char key[672];
  unsigned char custom[516];
};

c_proto static int kmac_bytepad_encode_key(unsigned char * out, size_t out_max_len, size_t * out_len, const unsigned char * in, size_t in_len, size_t w);

c_fn static void kmac_free(void * vmacctx) {
  struct kmac_data_st * kctx = vmacctx;
  if (kctx != ((void *)0)) {
    EVP_MD_CTX_free(kctx->ctx);
    ossl_prov_digest_reset(&kctx->digest);
    OPENSSL_cleanse(kctx->key, kctx->key_len);
    OPENSSL_cleanse(kctx->custom, kctx->custom_len);
    CRYPTO_free(kctx, "providers/implementations/macs/kmac_prov.c", 155);
  }
}

c_fn static struct kmac_data_st * kmac_new(void * provctx) {
  struct kmac_data_st * kctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((kctx = CRYPTO_zalloc((sizeof((*kctx))), "providers/implementations/macs/kmac_prov.c", 171)) == ((void *)0) || (kctx->ctx = EVP_MD_CTX_new()) == ((void *)0)) {
    kmac_free(kctx);
    return ((void *)0);
  }
  kctx->provctx = provctx;
  return kctx;
}

c_fn static void * kmac_fetch_new(void * provctx, const OSSL_PARAM * params) {
  struct kmac_data_st * kctx = kmac_new(provctx);
  struct kmac_new_st p;
  int md_size;
  if (kctx == ((void *)0))
    return 0;
  if (!kmac_new_decoder(params, &p))
    goto err;
  if (!ossl_prov_digest_load(&kctx->digest, p.digest, p.propq, ossl_prov_ctx_get0_libctx((provctx))))
    goto err;
  md_size = EVP_MD_get_size(ossl_prov_digest_md(&kctx->digest));
  if (md_size <= 0)
    goto err;
  kctx->out_len = (size_t)md_size;
  return kctx;
  err:
  kmac_free(kctx);
  return ((void *)0);
}

c_fn static void * kmac128_new(void * provctx) {
  static const OSSL_PARAM kmac128_params[2] = { { (("digest")), (4), (("KECCAK-KMAC-128")), ((sizeof(("KECCAK-KMAC-128")))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  return kmac_fetch_new(provctx, kmac128_params);
}

c_fn static void * kmac256_new(void * provctx) {
  static const OSSL_PARAM kmac256_params[2] = { { (("digest")), (4), (("KECCAK-KMAC-256")), ((sizeof(("KECCAK-KMAC-256")))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  return kmac_fetch_new(provctx, kmac256_params);
}

c_fn static void * kmac_dup(void * vsrc) {
  struct kmac_data_st * src = vsrc;
  struct kmac_data_st * dst;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dst = kmac_new(src->provctx);
  if (dst == ((void *)0))
    return ((void *)0);
  if (!EVP_MD_CTX_copy(dst->ctx, src->ctx) || !ossl_prov_digest_copy(&dst->digest, &src->digest)) {
    kmac_free(dst);
    return ((void *)0);
  }
  dst->out_len = src->out_len;
  dst->key_len = src->key_len;
  dst->custom_len = src->custom_len;
  dst->xof_mode = src->xof_mode;
  memcpy(dst->key, src->key, src->key_len);
  memcpy(dst->custom, src->custom, dst->custom_len);
  return dst;
}

c_fn static int kmac_setkey(struct kmac_data_st * kctx, const unsigned char * key, size_t keylen) {
  const EVP_MD * digest = ossl_prov_digest_md(&kctx->digest);
  int w = EVP_MD_get_block_size(digest);
  if (keylen < 4 || keylen > 512) {
    (ERR_new(), ERR_set_debug("providers/implementations/macs/kmac_prov.c", 266, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if (w <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/macs/kmac_prov.c", 289, __func__), ERR_set_error)((57), (166), ((void *)0));
    return 0;
  }
  if (!kmac_bytepad_encode_key(kctx->key, (sizeof((kctx->key))), &kctx->key_len, key, keylen, (size_t)w))
    return 0;
  return 1;
}

c_fn static int kmac_init(void * vmacctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  struct kmac_data_st * kctx = vmacctx;
  EVP_MD_CTX * ctx = kctx->ctx;
  unsigned char * out;
  size_t out_len;
  size_t block_len;
  int res;
  int t;
  if (!ossl_prov_is_running() || !kmac_set_ctx_params(kctx, params))
    return 0;
  if (key != ((void *)0)) {
    if (!kmac_setkey(kctx, key, keylen))
      return 0;
  } else
    if (kctx->key_len == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/macs/kmac_prov.c", 320, __func__), ERR_set_error)((57), (114), ((void *)0));
      return 0;
    }
  if (!EVP_DigestInit_ex(kctx->ctx, ossl_prov_digest_md(&kctx->digest), ((void *)0)))
    return 0;
  t = EVP_MD_get_block_size(ossl_prov_digest_md(&kctx->digest));
  if (t <= 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/macs/kmac_prov.c", 329, __func__), ERR_set_error)((57), (166), ((void *)0));
    return 0;
  }
  block_len = t;
  if (kctx->custom_len == 0) {
    const OSSL_PARAM cparams[2] = { { ((OSSL_MAC_PARAM_custom)), (5), (("")), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    (void)kmac_set_ctx_params(kctx, cparams);
  }
  if (!ossl_sp800_185_bytepad(((void *)0), 0, &out_len, kmac_string, (sizeof((kmac_string))), kctx->custom, kctx->custom_len, block_len)) {
    (ERR_new(), ERR_set_debug("providers/implementations/macs/kmac_prov.c", 345, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  out = CRYPTO_malloc(out_len, "providers/implementations/macs/kmac_prov.c", 348);
  if (out == ((void *)0))
    return 0;
  res = ossl_sp800_185_bytepad(out, out_len, ((void *)0), kmac_string, (sizeof((kmac_string))), kctx->custom, kctx->custom_len, block_len) && EVP_DigestUpdate(ctx, out, out_len) && EVP_DigestUpdate(ctx, kctx->key, kctx->key_len);
  CRYPTO_free(out, "providers/implementations/macs/kmac_prov.c", 355);
  return res;
}

c_fn static int kmac_update(void * vmacctx, const unsigned char * data, size_t datalen) {
  struct kmac_data_st * kctx = vmacctx;
  return EVP_DigestUpdate(kctx->ctx, data, datalen);
}

c_fn static int kmac_final(void * vmacctx, unsigned char * out, size_t * outl, size_t outsize) {
  struct kmac_data_st * kctx = vmacctx;
  EVP_MD_CTX * ctx = kctx->ctx;
  size_t lbits;
  size_t len;
  unsigned char encoded_outlen[4];
  int ok;
  if (!ossl_prov_is_running())
    return 0;
  lbits = (kctx->xof_mode ? 0 : (kctx->out_len * 8));
  ok = ossl_sp800_185_right_encode(encoded_outlen, (sizeof((encoded_outlen))), &len, lbits) && EVP_DigestUpdate(ctx, encoded_outlen, len) && EVP_DigestFinalXOF(ctx, out, kctx->out_len);
  *outl = kctx->out_len;
  return ok;
}

c_fn static const OSSL_PARAM * kmac_gettable_ctx_params(void * ctx, void * provctx) {
  return kmac_get_ctx_params_list;
}

c_fn static int kmac_get_ctx_params(void * vmacctx, OSSL_PARAM * params) {
  struct kmac_data_st * kctx = vmacctx;
  struct kmac_get_ctx_params_st p;
  int sz;
  if (kctx == ((void *)0) || !kmac_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, kctx->out_len))
    return 0;
  if (p.bsize != ((void *)0)) {
    sz = EVP_MD_get_block_size(ossl_prov_digest_md(&kctx->digest));
    if (!OSSL_PARAM_set_int(p.bsize, sz))
      return 0;
  }
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kmac_settable_ctx_params(void * ctx, void * provctx) {
  return kmac_set_ctx_params_list;
}

c_fn static int kmac_set_ctx_params(void * vmacctx, const OSSL_PARAM * params) {
  struct kmac_data_st * kctx = vmacctx;
  struct kmac_set_ctx_params_st p;
  if (kctx == ((void *)0) || !kmac_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (p.xof != ((void *)0) && !OSSL_PARAM_get_int(p.xof, &kctx->xof_mode))
    return 0;
  if (p.size != ((void *)0)) {
    size_t sz = 0;
    if (!OSSL_PARAM_get_size_t(p.size, &sz))
      return 0;
    if (sz > (16777215 / 8)) {
      (ERR_new(), ERR_set_debug("providers/implementations/macs/kmac_prov.c", 457, __func__), ERR_set_error)((57), (217), ((void *)0));
      return 0;
    }
    kctx->out_len = sz;
  }
  if (p.key != ((void *)0))
    if (p.key->data_type != 5 || !kmac_setkey(kctx, p.key->data, p.key->data_size))
      return 0;
  if (p.custom != ((void *)0)) {
    if (p.custom->data_type != 5)
      return 0;
    if (p.custom->data_size > 512) {
      (ERR_new(), ERR_set_debug("providers/implementations/macs/kmac_prov.c", 484, __func__), ERR_set_error)((57), (111), ((void *)0));
      return 0;
    }
    if (!ossl_sp800_185_encode_string(kctx->custom, (sizeof((kctx->custom))), &kctx->custom_len, p.custom->data, p.custom->data_size))
      return 0;
  }
  return 1;
}

c_fn static int kmac_bytepad_encode_key(unsigned char * out, size_t out_max_len, size_t * out_len, const unsigned char * in, size_t in_len, size_t w) {
  unsigned char tmp[516];
  size_t tmp_len;
  if (!ossl_sp800_185_encode_string(tmp, (sizeof((tmp))), &tmp_len, in, in_len))
    return 0;
  if (!ossl_sp800_185_bytepad(((void *)0), out_max_len, out_len, tmp, tmp_len, ((void *)0), 0, w))
    return 0;
  return ossl_sp800_185_bytepad(out, out_max_len, ((void *)0), tmp, tmp_len, ((void *)0), 0, w);
}

c_global const OSSL_DISPATCH ossl_kmac128_functions[11] = {
  { 1, (void (*)(void))kmac128_new }, { 2, (void (*)(void))kmac_dup }, { 3, (void (*)(void))kmac_free }, { 4, (void (*)(void))kmac_init }, { 5, (void (*)(void))kmac_update }, { 6, (void (*)(void))kmac_final }, { 11, (void (*)(void))kmac_gettable_ctx_params }, { 8, (void (*)(void))kmac_get_ctx_params },
  { 12, (void (*)(void))kmac_settable_ctx_params }, { 9, (void (*)(void))kmac_set_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_kmac256_functions[11] = {
  { 1, (void (*)(void))kmac256_new }, { 2, (void (*)(void))kmac_dup }, { 3, (void (*)(void))kmac_free }, { 4, (void (*)(void))kmac_init }, { 5, (void (*)(void))kmac_update }, { 6, (void (*)(void))kmac_final }, { 11, (void (*)(void))kmac_gettable_ctx_params }, { 8, (void (*)(void))kmac_get_ctx_params },
  { 12, (void (*)(void))kmac_settable_ctx_params }, { 9, (void (*)(void))kmac_set_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsMacs.KmacProv
