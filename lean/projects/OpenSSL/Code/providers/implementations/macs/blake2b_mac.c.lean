import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsMacs.Blake2bMac

open C99

c_tu_begin sourceTU "providers/implementations/macs/blake2b_mac.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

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

c_global extern const char *const OSSL_MAC_PARAM_key;

c_global extern const char *const OSSL_MAC_PARAM_salt;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct blake2b_param_st {
  uint8_t digest_length;
  uint8_t key_length;
  uint8_t fanout;
  uint8_t depth;
  uint8_t leaf_length[4];
  uint8_t node_offset[8];
  uint8_t node_depth;
  uint8_t inner_length;
  uint8_t reserved[14];
  uint8_t salt[16];
  uint8_t personal[16];
};

c_typedef struct blake2b_param_st BLAKE2B_PARAM;

c_struct blake2b_ctx_st {
  uint64_t h[8];
  uint64_t t[2];
  uint64_t f[2];
  uint8_t buf[128];
  size_t buflen;
  size_t outlen;
};

c_typedef struct blake2b_ctx_st BLAKE2B_CTX;

c_proto int ossl_blake2b_init_key(BLAKE2B_CTX * c, const BLAKE2B_PARAM * P, const void * key);

c_proto int ossl_blake2b_update(BLAKE2B_CTX * c, const void * data, size_t datalen);

c_proto int ossl_blake2b_final(unsigned char * md, BLAKE2B_CTX * c);

c_proto void ossl_blake2b_param_init(BLAKE2B_PARAM * P);

c_proto void ossl_blake2b_param_set_digest_length(BLAKE2B_PARAM * P, uint8_t outlen);

c_proto void ossl_blake2b_param_set_key_length(BLAKE2B_PARAM * P, uint8_t keylen);

c_proto void ossl_blake2b_param_set_personal(BLAKE2B_PARAM * P, const uint8_t * personal, size_t length);

c_proto void ossl_blake2b_param_set_salt(BLAKE2B_PARAM * P, const uint8_t * salt, size_t length);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM blake2_get_ctx_list[3] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("block-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct blake2_get_ctx_st {
  OSSL_PARAM * bsize;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int blake2_get_ctx_decoder(const OSSL_PARAM * p, struct blake2_get_ctx_st * r) {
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
            (ERR_new(), ERR_set_debug("providers/implementations/include/prov/blake2_params.inc", 66, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bsize = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_mac_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("providers/implementations/include/prov/blake2_params.inc", 78, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM blake2_mac_set_ctx_list[5] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("custom")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct blake2_mac_set_ctx_st {
  OSSL_PARAM * cust;
  OSSL_PARAM * key;
  OSSL_PARAM * salt;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int blake2_mac_set_ctx_decoder(const OSSL_PARAM * p, struct blake2_mac_set_ctx_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_custom ? 3879 : s == OSSL_MAC_PARAM_key ? 1142 : s == OSSL_MAC_PARAM_salt ? 4032 : s == OSSL_MAC_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 3879:
          goto ossl_mac_param_custom;
        case 1142:
          goto ossl_mac_param_key;
        case 4032:
          goto ossl_mac_param_salt;
        case 2294:
          goto ossl_mac_param_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ustom", s + 1) == 0), 1)) {
          ossl_mac_param_custom:
          if (__builtin_expect(!!(r->cust != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("providers/implementations/include/prov/blake2_params.inc", 145, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cust = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("ey", s + 1) == 0), 1)) {
          ossl_mac_param_key:
          if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("providers/implementations/include/prov/blake2_params.inc", 157, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->key = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("lt", s + 2) == 0), 1)) {
            ossl_mac_param_salt:
            if (__builtin_expect(!!(r->salt != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("providers/implementations/include/prov/blake2_params.inc", 173, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->salt = (OSSL_PARAM *)p;
          }
        break;
        case 'i':
          if (__builtin_expect(!!(strcmp("ze", s + 2) == 0), 1)) {
            ossl_mac_param_size:
            if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("providers/implementations/include/prov/blake2_params.inc", 185, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->size = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_proto static void * blake2_mac_new(void * arg0);

c_proto static void * blake2_mac_dup(void * arg0);

c_proto static void blake2_mac_free(void * arg0);

c_proto static const OSSL_PARAM * blake2_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int blake2_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * blake2_mac_settable_ctx_params(void * arg0, void * arg1);

c_proto static int blake2_mac_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int blake2_mac_init(void * arg0, const unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static int blake2_mac_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int blake2_mac_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_struct blake2_mac_data_st {
  BLAKE2B_CTX ctx;
  BLAKE2B_PARAM params;
  unsigned char key[64];
};

c_fn static void * blake2_mac_new(void * unused_provctx) {
  struct blake2_mac_data_st * macctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  macctx = CRYPTO_zalloc((sizeof((*macctx))), "providers/implementations/macs/blake2_mac_impl.c", 51);
  if (macctx != ((void *)0)) {
    ossl_blake2b_param_init(&macctx->params);
  }
  return macctx;
}

c_fn static void * blake2_mac_dup(void * vsrc) {
  struct blake2_mac_data_st * dst;
  struct blake2_mac_data_st * src = vsrc;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dst = CRYPTO_zalloc((sizeof((*dst))), "providers/implementations/macs/blake2_mac_impl.c", 67);
  if (dst == ((void *)0))
    return ((void *)0);
  *dst = *src;
  return dst;
}

c_fn static void blake2_mac_free(void * vmacctx) {
  struct blake2_mac_data_st * macctx = vmacctx;
  if (macctx != ((void *)0)) {
    OPENSSL_cleanse(macctx->key, (sizeof((macctx->key))));
    CRYPTO_free(macctx, "providers/implementations/macs/blake2_mac_impl.c", 81);
  }
}

c_fn static size_t blake2_mac_size(void * vmacctx) {
  struct blake2_mac_data_st * macctx = vmacctx;
  return macctx->params.digest_length;
}

c_fn static int blake2_setkey(struct blake2_mac_data_st * macctx, const unsigned char * key, size_t keylen) {
  if (keylen > 64 || keylen == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/macs/blake2_mac_impl.c", 96, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  memcpy(macctx->key, key, keylen);
  if (keylen < 64)
    memset(macctx->key + keylen, 0, 64 - keylen);
  ossl_blake2b_param_set_key_length(&macctx->params, (uint8_t)keylen);
  return 1;
}

c_fn static int blake2_mac_init(void * vmacctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  struct blake2_mac_data_st * macctx = vmacctx;
  if (!ossl_prov_is_running() || !blake2_mac_set_ctx_params(macctx, params))
    return 0;
  if (key != ((void *)0)) {
    if (!blake2_setkey(macctx, key, keylen))
      return 0;
  } else
    if (macctx->params.key_length == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/macs/blake2_mac_impl.c", 119, __func__), ERR_set_error)((57), (114), ((void *)0));
      return 0;
    }
  return ossl_blake2b_init_key(&macctx->ctx, &macctx->params, macctx->key);
}

c_fn static int blake2_mac_update(void * vmacctx, const unsigned char * data, size_t datalen) {
  struct blake2_mac_data_st * macctx = vmacctx;
  if (datalen == 0)
    return 1;
  return ossl_blake2b_update(&macctx->ctx, data, datalen);
}

c_fn static int blake2_mac_final(void * vmacctx, unsigned char * out, size_t * outl, size_t outsize) {
  struct blake2_mac_data_st * macctx = vmacctx;
  if (!ossl_prov_is_running())
    return 0;
  *outl = blake2_mac_size(macctx);
  return ossl_blake2b_final(out, &macctx->ctx);
}

c_fn static const OSSL_PARAM * blake2_gettable_ctx_params(void * ctx, void * provctx) {
  return blake2_get_ctx_list;
}

c_fn static int blake2_get_ctx_params(void * vmacctx, OSSL_PARAM * params) {
  struct blake2_mac_data_st * macctx = vmacctx;
  struct blake2_get_ctx_st p;
  if (macctx == ((void *)0) || !blake2_get_ctx_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, blake2_mac_size(macctx)))
    return 0;
  if (p.bsize != ((void *)0) && !OSSL_PARAM_set_size_t(p.bsize, 128))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * blake2_mac_settable_ctx_params(void * ctx, void * p_ctx) {
  return blake2_mac_set_ctx_list;
}

c_fn static int blake2_mac_set_ctx_params(void * vmacctx, const OSSL_PARAM * params) {
  struct blake2_mac_data_st * macctx = vmacctx;
  struct blake2_mac_set_ctx_st p;
  if (macctx == ((void *)0) || !blake2_mac_set_ctx_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    size_t size;
    if (!OSSL_PARAM_get_size_t(p.size, &size) || size < 1 || size > 64) {
      (ERR_new(), ERR_set_debug("providers/implementations/macs/blake2_mac_impl.c", 197, __func__), ERR_set_error)((57), (113), ((void *)0));
      return 0;
    }
    ossl_blake2b_param_set_digest_length(&macctx->params, (uint8_t)size);
  }
  if (p.key != ((void *)0))
    if (p.key->data_type != 5 || !blake2_setkey(macctx, p.key->data, p.key->data_size))
      return 0;
  if (p.cust != ((void *)0)) {
    if (p.cust->data_type != 5)
      return 0;
    if (p.cust->data_size > 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/macs/blake2_mac_impl.c", 216, __func__), ERR_set_error)((57), (111), ((void *)0));
      return 0;
    }
    ossl_blake2b_param_set_personal(&macctx->params, p.cust->data, p.cust->data_size);
  }
  if (p.salt != ((void *)0)) {
    if (p.salt->data_type != 5)
      return 0;
    if (p.salt->data_size > 16) {
      (ERR_new(), ERR_set_debug("providers/implementations/macs/blake2_mac_impl.c", 231, __func__), ERR_set_error)((57), (112), ((void *)0));
      return 0;
    }
    ossl_blake2b_param_set_salt(&macctx->params, p.salt->data, p.salt->data_size);
  }
  return 1;
}

c_global const OSSL_DISPATCH ossl_blake2bmac_functions[11] = {
  { 1, (void (*)(void))blake2_mac_new }, { 2, (void (*)(void))blake2_mac_dup }, { 3, (void (*)(void))blake2_mac_free }, { 4, (void (*)(void))blake2_mac_init }, { 5, (void (*)(void))blake2_mac_update }, { 6, (void (*)(void))blake2_mac_final }, { 11, (void (*)(void))blake2_gettable_ctx_params }, { 8, (void (*)(void))blake2_get_ctx_params },
  { 12, (void (*)(void))blake2_mac_settable_ctx_params }, { 9, (void (*)(void))blake2_mac_set_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsMacs.Blake2bMac
