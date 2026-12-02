import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsMacs.GmacProv

open C99

c_tu_begin sourceTU "providers/implementations/macs/gmac_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_mac_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tag;

c_global extern const char *const OSSL_MAC_PARAM_cipher;

c_global extern const char *const OSSL_MAC_PARAM_iv;

c_global extern const char *const OSSL_MAC_PARAM_key;

c_global extern const char *const OSSL_MAC_PARAM_properties;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_copy(EVP_CIPHER_CTX * out, const EVP_CIPHER_CTX * in);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto int EVP_CIPHER_CTX_get_params(EVP_CIPHER_CTX * ctx, OSSL_PARAM * params);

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

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM gmac_get_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct gmac_get_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int gmac_get_params_decoder(const OSSL_PARAM * p, struct gmac_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 2294:
          goto ossl_mac_param_size;
        }
      if (__builtin_expect(!!(strcmp("size", s + 0) == 0), 1)) {
        ossl_mac_param_size:
        if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/macs/gmac_prov.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->size = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM gmac_set_ctx_params_list[5] = { { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct gmac_set_ctx_params_st {
  OSSL_PARAM * cipher;
  OSSL_PARAM * iv;
  OSSL_PARAM * key;
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int gmac_set_ctx_params_decoder(const OSSL_PARAM * p, struct gmac_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_cipher ? 3802 : s == OSSL_MAC_PARAM_iv ? 3146 : s == OSSL_MAC_PARAM_key ? 1142 : s == OSSL_MAC_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 3802:
          goto ossl_mac_param_cipher;
        case 3146:
          goto ossl_mac_param_iv;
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
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/gmac_prov.inc", 193, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("v", s + 1) == 0), 1)) {
          ossl_mac_param_iv:
          if (__builtin_expect(!!(r->iv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/gmac_prov.inc", 205, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->iv = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("ey", s + 1) == 0), 1)) {
          ossl_mac_param_key:
          if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/gmac_prov.inc", 217, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->key = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_mac_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/gmac_prov.inc", 229, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * gmac_new(void * arg0);

c_proto static void * gmac_dup(void * arg0);

c_proto static void gmac_free(void * arg0);

c_proto static const OSSL_PARAM * gmac_gettable_params(void * arg0);

c_proto static int gmac_get_params(OSSL_PARAM * arg0);

c_proto static const OSSL_PARAM * gmac_settable_ctx_params(void * arg0, void * arg1);

c_proto static int gmac_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int gmac_init(void * arg0, const unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static int gmac_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int gmac_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_struct gmac_data_st {
  void * provctx;
  EVP_CIPHER_CTX * ctx;
  PROV_CIPHER cipher;
};

c_fn static void gmac_free(void * vmacctx) {
  struct gmac_data_st * macctx = vmacctx;
  if (macctx != ((void *)0)) {
    EVP_CIPHER_CTX_free(macctx->ctx);
    ossl_prov_cipher_reset(&macctx->cipher);
    CRYPTO_free(macctx, "providers/implementations/macs/gmac_prov.c", 61);
  }
}

c_fn static void * gmac_new(void * provctx) {
  struct gmac_data_st * macctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((macctx = CRYPTO_zalloc((sizeof((*macctx))), "providers/implementations/macs/gmac_prov.c", 72)) == ((void *)0) || (macctx->ctx = EVP_CIPHER_CTX_new()) == ((void *)0)) {
    gmac_free(macctx);
    return ((void *)0);
  }
  macctx->provctx = provctx;
  return macctx;
}

c_fn static void * gmac_dup(void * vsrc) {
  struct gmac_data_st * src = vsrc;
  struct gmac_data_st * dst;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dst = gmac_new(src->provctx);
  if (dst == ((void *)0))
    return ((void *)0);
  if (!EVP_CIPHER_CTX_copy(dst->ctx, src->ctx) || !ossl_prov_cipher_copy(&dst->cipher, &src->cipher)) {
    gmac_free(dst);
    return ((void *)0);
  }
  return dst;
}

c_fn static size_t gmac_size(void) {
  return 16;
}

c_fn static int gmac_setkey(struct gmac_data_st * macctx, const unsigned char * key, size_t keylen) {
  EVP_CIPHER_CTX * ctx = macctx->ctx;
  if (keylen != (size_t)EVP_CIPHER_CTX_get_key_length(ctx)) {
    (ERR_new(), ERR_set_debug("providers/implementations/macs/gmac_prov.c", 113, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if (!EVP_EncryptInit_ex(ctx, ((void *)0), ((void *)0), key, ((void *)0)))
    return 0;
  return 1;
}

c_fn static int gmac_init(void * vmacctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  struct gmac_data_st * macctx = vmacctx;
  if (!ossl_prov_is_running() || !gmac_set_ctx_params(macctx, params))
    return 0;
  if (key != ((void *)0))
    return gmac_setkey(macctx, key, keylen);
  return EVP_EncryptInit_ex(macctx->ctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0));
}

c_fn static int gmac_update(void * vmacctx, const unsigned char * data, size_t datalen) {
  struct gmac_data_st * macctx = vmacctx;
  EVP_CIPHER_CTX * ctx = macctx->ctx;
  int outlen;
  if (datalen == 0)
    return 1;
  while (datalen > 2147483647) {
    if (!EVP_EncryptUpdate(ctx, ((void *)0), &outlen, data, 2147483647))
      return 0;
    data += 2147483647;
    datalen -= 2147483647;
  }
  return EVP_EncryptUpdate(ctx, ((void *)0), &outlen, data, (int)datalen);
}

c_fn static int gmac_final(void * vmacctx, unsigned char * out, size_t * outl, size_t outsize) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  struct gmac_data_st * macctx = vmacctx;
  int hlen = 0;
  if (!ossl_prov_is_running())
    return 0;
  if (!EVP_EncryptFinal_ex(macctx->ctx, out, &hlen))
    return 0;
  hlen = (int)gmac_size();
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_aead_tag, out, (size_t)hlen);
  if (!EVP_CIPHER_CTX_get_params(macctx->ctx, params))
    return 0;
  *outl = hlen;
  return 1;
}

c_fn static const OSSL_PARAM * gmac_gettable_params(void * provctx) {
  return gmac_get_params_list;
}

c_fn static int gmac_get_params(OSSL_PARAM * params) {
  struct gmac_get_params_st p;
  if (!gmac_get_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, gmac_size()))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * gmac_settable_ctx_params(void * ctx, void * provctx) {
  return gmac_set_ctx_params_list;
}

c_fn static int gmac_set_ctx_params(void * vmacctx, const OSSL_PARAM * params) {
  struct gmac_data_st * macctx = vmacctx;
  EVP_CIPHER_CTX * ctx;
  OSSL_LIB_CTX * provctx;
  struct gmac_set_ctx_params_st p;
  if (macctx == ((void *)0) || !gmac_set_ctx_params_decoder(params, &p))
    return 0;
  if ((ctx = macctx->ctx) == ((void *)0))
    return 0;
  provctx = ossl_prov_ctx_get0_libctx((macctx->provctx));
  if (p.cipher != ((void *)0)) {
    if (!ossl_prov_cipher_load(&macctx->cipher, p.cipher, p.propq, provctx))
      return 0;
    if (EVP_CIPHER_get_mode(ossl_prov_cipher_cipher(&macctx->cipher)) != 6) {
      (ERR_new(), ERR_set_debug("providers/implementations/macs/gmac_prov.c", 240, __func__), ERR_set_error)((57), (125), ((void *)0));
      return 0;
    }
    if (!EVP_EncryptInit_ex(ctx, ossl_prov_cipher_cipher(&macctx->cipher), ((void *)0), ((void *)0), ((void *)0)))
      return 0;
  }
  if (p.key != ((void *)0))
    if (p.key->data_type != 5 || !gmac_setkey(macctx, p.key->data, p.key->data_size))
      return 0;
  if (p.iv != ((void *)0)) {
    if (p.iv->data_type != 5)
      return 0;
    if (EVP_CIPHER_CTX_ctrl(ctx, 9, (int)p.iv->data_size, ((void *)0)) <= 0 || !EVP_EncryptInit_ex(ctx, ((void *)0), ((void *)0), ((void *)0), p.iv->data))
      return 0;
  }
  return 1;
}

c_global const OSSL_DISPATCH ossl_gmac_functions[11] = {
  { 1, (void (*)(void))gmac_new }, { 2, (void (*)(void))gmac_dup }, { 3, (void (*)(void))gmac_free }, { 4, (void (*)(void))gmac_init }, { 5, (void (*)(void))gmac_update }, { 6, (void (*)(void))gmac_final }, { 10, (void (*)(void))gmac_gettable_params }, { 7, (void (*)(void))gmac_get_params },
  { 12, (void (*)(void))gmac_settable_ctx_params }, { 9, (void (*)(void))gmac_set_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsMacs.GmacProv
