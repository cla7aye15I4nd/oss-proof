import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsMacs.CmacProv

open C99

c_tu_begin sourceTU "providers/implementations/macs/cmac_prov.c"


c_typedef unsigned long size_t;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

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

c_global extern const char *const OSSL_MAC_PARAM_cipher;

c_global extern const char *const OSSL_MAC_PARAM_key;

c_global extern const char *const OSSL_MAC_PARAM_properties;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx);

c_fwd struct CMAC_CTX_st;

c_typedef struct CMAC_CTX_st CMAC_CTX;

c_proto extern CMAC_CTX * CMAC_CTX_new(void);

c_proto extern void CMAC_CTX_free(CMAC_CTX * ctx);

c_proto extern EVP_CIPHER_CTX * CMAC_CTX_get0_cipher_ctx(CMAC_CTX * ctx);

c_proto extern int CMAC_CTX_copy(CMAC_CTX * out, const CMAC_CTX * in);

c_proto extern int CMAC_Init(CMAC_CTX * ctx, const void * key, size_t keylen, const EVP_CIPHER * cipher, ENGINE * impl);

c_proto extern int CMAC_Update(CMAC_CTX * ctx, const void * data, size_t dlen);

c_proto extern int CMAC_Final(CMAC_CTX * ctx, unsigned char * out, size_t * poutlen);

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
  const EVP_CIPHER * cipher;
  EVP_CIPHER * alloc_cipher;
} PROV_CIPHER;

c_proto int ossl_prov_cipher_load(PROV_CIPHER * pc, const OSSL_PARAM * cipher, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_cipher_reset(PROV_CIPHER * pc);

c_proto int ossl_prov_cipher_copy(PROV_CIPHER * dst, const PROV_CIPHER * src);

c_proto const EVP_CIPHER * ossl_prov_cipher_cipher(const PROV_CIPHER * pc);

c_proto int ossl_prov_is_running(void);

c_proto int ossl_cmac_init(CMAC_CTX * ctx, const void * key, size_t keylen, const EVP_CIPHER * cipher, const OSSL_PARAM * param);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cmac_get_ctx_params_list[3] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("block-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct cmac_get_ctx_params_st {
  OSSL_PARAM * bsize;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int cmac_get_ctx_params_decoder(const OSSL_PARAM * p, struct cmac_get_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/cmac_prov.inc", 77, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/cmac_prov.inc", 103, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cmac_set_ctx_params_list[4] = { { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct cmac_set_ctx_params_st {
  OSSL_PARAM * cipher;
  OSSL_PARAM * key;
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int cmac_set_ctx_params_decoder(const OSSL_PARAM * p, struct cmac_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_cipher ? 3802 : s == OSSL_MAC_PARAM_key ? 1142 : s == OSSL_MAC_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 3802:
          goto ossl_mac_param_cipher;
        case 1142:
          goto ossl_mac_param_key;
        case 1599:
          goto ossl_mac_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ipher", s + 1) == 0), 1)) {
          ossl_mac_param_cipher:
          if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/cmac_prov.inc", 178, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        break;
      case 'k':
        if (__builtin_expect(!!(strcmp("ey", s + 1) == 0), 1)) {
          ossl_mac_param_key:
          if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/cmac_prov.inc", 204, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->key = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_mac_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/cmac_prov.inc", 216, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * cmac_new(void * arg0);

c_proto static void * cmac_dup(void * arg0);

c_proto static void cmac_free(void * arg0);

c_proto static const OSSL_PARAM * cmac_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int cmac_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * cmac_settable_ctx_params(void * arg0, void * arg1);

c_proto static int cmac_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int cmac_init(void * arg0, const unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static int cmac_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int cmac_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_struct cmac_data_st {
  void * provctx;
  CMAC_CTX * ctx;
  PROV_CIPHER cipher;
};

c_fn static void * cmac_new(void * provctx) {
  struct cmac_data_st * macctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((macctx = CRYPTO_zalloc((sizeof((*macctx))), "providers/implementations/macs/cmac_prov.c", 65)) == ((void *)0) || (macctx->ctx = CMAC_CTX_new()) == ((void *)0)) {
    CRYPTO_free(macctx, "providers/implementations/macs/cmac_prov.c", 67);
    macctx = ((void *)0);
  } else {
    macctx->provctx = provctx;
  }
  return macctx;
}

c_fn static void cmac_free(void * vmacctx) {
  struct cmac_data_st * macctx = vmacctx;
  if (macctx != ((void *)0)) {
    CMAC_CTX_free(macctx->ctx);
    ossl_prov_cipher_reset(&macctx->cipher);
    CRYPTO_free(macctx, "providers/implementations/macs/cmac_prov.c", 84);
  }
}

c_fn static void * cmac_dup(void * vsrc) {
  struct cmac_data_st * src = vsrc;
  struct cmac_data_st * dst;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dst = cmac_new(src->provctx);
  if (dst == ((void *)0))
    return ((void *)0);
  if (!CMAC_CTX_copy(dst->ctx, src->ctx) || !ossl_prov_cipher_copy(&dst->cipher, &src->cipher)) {
    cmac_free(dst);
    return ((void *)0);
  }
  return dst;
}

c_fn static size_t cmac_size(void * vmacctx) {
  struct cmac_data_st * macctx = vmacctx;
  const EVP_CIPHER_CTX * cipherctx = CMAC_CTX_get0_cipher_ctx(macctx->ctx);
  if (EVP_CIPHER_CTX_get0_cipher(cipherctx) == ((void *)0))
    return 0;
  return EVP_CIPHER_CTX_get_block_size(cipherctx);
}

c_fn static int cmac_setkey(struct cmac_data_st * macctx, const unsigned char * key, size_t keylen) {
  int rv;
  OSSL_PARAM * p = ((void *)0);
  rv = ossl_cmac_init(macctx->ctx, key, keylen, ossl_prov_cipher_cipher(&macctx->cipher), p);
  ossl_prov_cipher_reset(&macctx->cipher);
  return rv;
}

c_fn static int cmac_init(void * vmacctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  struct cmac_data_st * macctx = vmacctx;
  if (!ossl_prov_is_running() || !cmac_set_ctx_params(macctx, params))
    return 0;
  if (key != ((void *)0))
    return cmac_setkey(macctx, key, keylen);
  return CMAC_Init(macctx->ctx, ((void *)0), 0, ((void *)0), ((void *)0));
}

c_fn static int cmac_update(void * vmacctx, const unsigned char * data, size_t datalen) {
  struct cmac_data_st * macctx = vmacctx;
  return CMAC_Update(macctx->ctx, data, datalen);
}

c_fn static int cmac_final(void * vmacctx, unsigned char * out, size_t * outl, size_t outsize) {
  struct cmac_data_st * macctx = vmacctx;
  if (!ossl_prov_is_running())
    return 0;
  return CMAC_Final(macctx->ctx, out, outl);
}

c_fn static const OSSL_PARAM * cmac_gettable_ctx_params(void * ctx, void * provctx) {
  return cmac_get_ctx_params_list;
}

c_fn static int cmac_get_ctx_params(void * vmacctx, OSSL_PARAM * params) {
  struct cmac_data_st * macctx = vmacctx;
  struct cmac_get_ctx_params_st p;
  if (macctx == ((void *)0) || !cmac_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, cmac_size(vmacctx)))
    return 0;
  if (p.bsize != ((void *)0) && !OSSL_PARAM_set_size_t(p.bsize, cmac_size(vmacctx)))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * cmac_settable_ctx_params(void * ctx, void * provctx) {
  return cmac_set_ctx_params_list;
}

c_fn static int cmac_set_ctx_params(void * vmacctx, const OSSL_PARAM * params) {
  struct cmac_data_st * macctx = vmacctx;
  OSSL_LIB_CTX * ctx;
  struct cmac_set_ctx_params_st p;
  if (macctx == ((void *)0) || !cmac_set_ctx_params_decoder(params, &p))
    return 0;
  ctx = ossl_prov_ctx_get0_libctx((macctx->provctx));
  if (!1)
    return 0;
  if (p.cipher != ((void *)0)) {
    if (!ossl_prov_cipher_load(&macctx->cipher, p.cipher, p.propq, ctx))
      return 0;
    if (EVP_CIPHER_get_mode(ossl_prov_cipher_cipher(&macctx->cipher)) != 2) {
      (ERR_new(), ERR_set_debug("providers/implementations/macs/cmac_prov.c", 258, __func__), ERR_set_error)((57), (125), ((void *)0));
      return 0;
    }
  }
  if (p.key != ((void *)0)) {
    if (p.key->data_type != 5)
      return 0;
    return cmac_setkey(macctx, p.key->data, p.key->data_size);
  }
  return 1;
}

c_global const OSSL_DISPATCH ossl_cmac_functions[11] = {
  { 1, (void (*)(void))cmac_new }, { 2, (void (*)(void))cmac_dup }, { 3, (void (*)(void))cmac_free }, { 4, (void (*)(void))cmac_init }, { 5, (void (*)(void))cmac_update }, { 6, (void (*)(void))cmac_final }, { 11, (void (*)(void))cmac_gettable_ctx_params }, { 8, (void (*)(void))cmac_get_ctx_params },
  { 12, (void (*)(void))cmac_settable_ctx_params }, { 9, (void (*)(void))cmac_set_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsMacs.CmacProv
