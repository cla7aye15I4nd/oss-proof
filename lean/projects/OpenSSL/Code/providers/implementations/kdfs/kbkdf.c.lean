import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Kbkdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/kbkdf.c"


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

c_global extern const char *const OSSL_KDF_PARAM_cipher;

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_info;

c_global extern const char *const OSSL_KDF_PARAM_kbkdf_r;

c_global extern const char *const OSSL_KDF_PARAM_kbkdf_use_l;

c_global extern const char *const OSSL_KDF_PARAM_kbkdf_use_separator;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_mac;

c_global extern const char *const OSSL_KDF_PARAM_mode;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_global extern const char *const OSSL_KDF_PARAM_seed;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_MAC_PARAM_custom;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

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

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_mac_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_init_skey_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int EVP_MAC_is_a(const EVP_MAC * mac, const char * name);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_dup(const EVP_MAC_CTX * src);

c_proto EVP_MAC * EVP_MAC_CTX_get0_mac(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_CTX_set_params(EVP_MAC_CTX * ctx, const OSSL_PARAM * params);

c_proto size_t EVP_MAC_CTX_get_mac_size(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_mac_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_mac_newctx_fn * newctx;
  OSSL_FUNC_mac_dupctx_fn * dupctx;
  OSSL_FUNC_mac_freectx_fn * freectx;
  OSSL_FUNC_mac_init_fn * init;
  OSSL_FUNC_mac_update_fn * update;
  OSSL_FUNC_mac_final_fn * final;
  OSSL_FUNC_mac_gettable_params_fn * gettable_params;
  OSSL_FUNC_mac_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_mac_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_mac_get_params_fn * get_params;
  OSSL_FUNC_mac_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_mac_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_mac_init_skey_fn * init_skey;
};

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_macctx_load(EVP_MAC_CTX * * macctx, const OSSL_PARAM * pmac, const OSSL_PARAM * pcipher, const OSSL_PARAM * pdigest, const OSSL_PARAM * propq, const char * macname, const char * ciphername, const char * mdname, OSSL_LIB_CTX * libctx);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_proto int ossl_prov_is_running(void);

c_proto int ossl_param_get1_octet_string_from_param(const OSSL_PARAM * p, unsigned char * * out, size_t * out_len);

c_proto int ossl_param_get1_concat_octet_string(size_t n, OSSL_PARAM * * params, unsigned char * * out, size_t * out_len);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM kbkdf_set_ctx_params_list[13] = {
  { (("info")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("seed")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mac")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mode")), (4), ((((void *)0))), (0), ((size_t)-1) },
  { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("use-l")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("use-separator")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("r")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct kbkdf_set_ctx_params_st {
  OSSL_PARAM * cipher;
  OSSL_PARAM * digest;
  OSSL_PARAM * info[5];
  int num_info;
  OSSL_PARAM * key;
  OSSL_PARAM * mac;
  OSSL_PARAM * mode;
  OSSL_PARAM * propq;
  OSSL_PARAM * r;
  OSSL_PARAM * salt;
  OSSL_PARAM * seed;
  OSSL_PARAM * sep;
  OSSL_PARAM * use_l;
};

c_pp "__attribute__((unused))"
c_fn static int kbkdf_set_ctx_params_decoder(const OSSL_PARAM * p, struct kbkdf_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_cipher ? 3802 : s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_info ? 2252 : s == OSSL_KDF_PARAM_kbkdf_r ? 744 : s == OSSL_KDF_PARAM_kbkdf_use_l ? 3953 : s == OSSL_KDF_PARAM_kbkdf_use_separator ? 2229 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_mac ? 1284 : s == OSSL_KDF_PARAM_mode ? 934 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_salt ? 4032 : s == OSSL_KDF_PARAM_seed ? 953 : -1) {
        default:
          break;
        case 3802:
          goto ossl_kdf_param_cipher;
        case 1366:
          goto ossl_kdf_param_digest;
        case 2252:
          goto ossl_kdf_param_info;
        case 744:
          goto ossl_kdf_param_kbkdf_r;
        case 3953:
          goto ossl_kdf_param_kbkdf_use_l;
        case 2229:
          goto ossl_kdf_param_kbkdf_use_separator;
        case 1142:
          goto ossl_kdf_param_key;
        case 1284:
          goto ossl_kdf_param_mac;
        case 934:
          goto ossl_kdf_param_mode;
        case 1599:
          goto ossl_kdf_param_properties;
        case 4032:
          goto ossl_kdf_param_salt;
        case 953:
          goto ossl_kdf_param_seed;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ipher", s + 1) == 0), 1)) {
          ossl_kdf_param_cipher:
          if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 128, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 140, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nfo", s + 1) == 0), 1)) {
          ossl_kdf_param_info:
          if (__builtin_expect(!!(r->num_info >= 5), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 152, __func__), ERR_set_error)(57, 126, "param %s present >%d times", s, 5);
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
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 189, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->key = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("c", s + 2) == 0), 1)) {
            ossl_kdf_param_mac:
            if (__builtin_expect(!!(r->mac != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 207, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->mac = (OSSL_PARAM *)p;
          }
        break;
        case 'o':
          if (__builtin_expect(!!(strcmp("de", s + 2) == 0), 1)) {
            ossl_kdf_param_mode:
            if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 219, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->mode = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 232, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 'r':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_kdf_param_kbkdf_r:
          if (__builtin_expect(!!(r->r != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 247, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->r = (OSSL_PARAM *)p;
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
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 263, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->salt = (OSSL_PARAM *)p;
          }
        break;
        case 'e':
          if (__builtin_expect(!!(strcmp("ed", s + 2) == 0), 1)) {
            ossl_kdf_param_seed:
            if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 275, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->seed = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'u':
        switch (s[1]) {
        default:
          break;
        case 's':
          switch (s[2]) {
          default:
            break;
          case 'e':
            switch (s[3]) {
            default:
              break;
            case '-':
              switch (s[4]) {
              default:
                break;
              case 'l':
                switch (s[5]) {
                default:
                  break;
                case '\x00':
                  ossl_kdf_param_kbkdf_use_l:
                  if (__builtin_expect(!!(r->use_l != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 307, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->use_l = (OSSL_PARAM *)p;
                }
              break;
              case 's':
                if (__builtin_expect(!!(strcmp("eparator", s + 5) == 0), 1)) {
                  ossl_kdf_param_kbkdf_use_separator:
                  if (__builtin_expect(!!(r->sep != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 319, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->sep = (OSSL_PARAM *)p;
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
c_global static const OSSL_PARAM kbkdf_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct kbkdf_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int kbkdf_get_ctx_params_decoder(const OSSL_PARAM * p, struct kbkdf_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 2294:
          goto ossl_kdf_param_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'f':
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_kdf_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/kbkdf.inc", 402, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_typedef enum { COUNTER = 0, FEEDBACK } kbkdf_mode;

c_typedef struct {
  void * provctx;
  kbkdf_mode mode;
  EVP_MAC_CTX * ctx_init;
  int r;
  unsigned char * ki;
  size_t ki_len;
  unsigned char * label;
  size_t label_len;
  unsigned char * context;
  size_t context_len;
  unsigned char * iv;
  size_t iv_len;
  int use_l;
  int is_kmac;
  int use_separator;
} KBKDF;

c_proto static void * kbkdf_new(void * arg0);

c_proto static void * kbkdf_dup(void * arg0);

c_proto static void kbkdf_free(void * arg0);

c_proto static void kbkdf_reset(void * arg0);

c_proto static int kbkdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kbkdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kbkdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kbkdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kbkdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_fn static uint32_t be32(uint32_t host) {
  uint32_t big = 0;
  const int ossl_is_little_endian = 1234 == 1234;
  if (!(ossl_is_little_endian))
    return host;
  big |= (host & 4278190080U) >> 24;
  big |= (host & 16711680) >> 8;
  big |= (host & 65280) << 8;
  big |= (host & 255) << 24;
  return big;
}

c_fn static void init(KBKDF * ctx) {
  ctx->r = 32;
  ctx->use_l = 1;
  ctx->use_separator = 1;
  ctx->is_kmac = 0;
}

c_fn static void * kbkdf_new(void * provctx) {
  KBKDF * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/kbkdf.c", 132);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->provctx = provctx;
  init(ctx);
  return ctx;
}

c_fn static void kbkdf_free(void * vctx) {
  KBKDF * ctx = (KBKDF *)vctx;
  if (ctx != ((void *)0)) {
    kbkdf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/kbkdf.c", 148);
  }
}

c_fn static void kbkdf_reset(void * vctx) {
  KBKDF * ctx = (KBKDF *)vctx;
  void * provctx = ctx->provctx;
  EVP_MAC_CTX_free(ctx->ctx_init);
  CRYPTO_clear_free(ctx->context, ctx->context_len, "providers/implementations/kdfs/kbkdf.c", 158);
  CRYPTO_clear_free(ctx->label, ctx->label_len, "providers/implementations/kdfs/kbkdf.c", 159);
  CRYPTO_clear_free(ctx->ki, ctx->ki_len, "providers/implementations/kdfs/kbkdf.c", 160);
  CRYPTO_clear_free(ctx->iv, ctx->iv_len, "providers/implementations/kdfs/kbkdf.c", 161);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->provctx = provctx;
  init(ctx);
}

c_fn static void * kbkdf_dup(void * vctx) {
  const KBKDF * src = (const KBKDF *)vctx;
  KBKDF * dest;
  dest = kbkdf_new(src->provctx);
  if (dest != ((void *)0)) {
    dest->ctx_init = EVP_MAC_CTX_dup(src->ctx_init);
    if (dest->ctx_init == ((void *)0) || !ossl_prov_memdup(src->ki, src->ki_len, &dest->ki, &dest->ki_len) || !ossl_prov_memdup(src->label, src->label_len, &dest->label, &dest->label_len) || !ossl_prov_memdup(src->context, src->context_len, &dest->context, &dest->context_len) || !ossl_prov_memdup(src->iv, src->iv_len, &dest->iv, &dest->iv_len))
      goto err;
    dest->mode = src->mode;
    dest->r = src->r;
    dest->use_l = src->use_l;
    dest->use_separator = src->use_separator;
    dest->is_kmac = src->is_kmac;
  }
  return dest;
  err:
  kbkdf_free(dest);
  return ((void *)0);
}

c_fn static int derive(EVP_MAC_CTX * ctx_init, kbkdf_mode mode, unsigned char * iv, size_t iv_len, unsigned char * label, size_t label_len, unsigned char * context, size_t context_len, unsigned char * k_i, size_t h, uint32_t l, int has_separator, unsigned char * ko, size_t ko_len, int r) {
  int ret = 0;
  EVP_MAC_CTX * ctx = ((void *)0);
  size_t written = 0;
  size_t to_write;
  size_t k_i_len = iv_len;
  const unsigned char zero = 0;
  uint32_t counter;
  uint32_t i;
  int has_l = (l != 0);
  if (iv_len > 0)
    memcpy(k_i, iv, iv_len);
  for (counter = 1; written < ko_len; counter++) {
    i = be32(counter);
    ctx = EVP_MAC_CTX_dup(ctx_init);
    if (ctx == ((void *)0))
      goto done;
    if (mode == FEEDBACK && !EVP_MAC_update(ctx, k_i, k_i_len))
      goto done;
    if (!EVP_MAC_update(ctx, 4 - (r / 8) + (unsigned char *)&i, r / 8) || !EVP_MAC_update(ctx, label, label_len) || (has_separator && !EVP_MAC_update(ctx, &zero, 1)) || !EVP_MAC_update(ctx, context, context_len) || (has_l && !EVP_MAC_update(ctx, (unsigned char *)&l, 4)) || !EVP_MAC_final(ctx, k_i, ((void *)0), h))
      goto done;
    to_write = ko_len - written;
    memcpy(ko + written, k_i, ((to_write) < (h)) ? (to_write) : (h));
    written += h;
    k_i_len = h;
    EVP_MAC_CTX_free(ctx);
    ctx = ((void *)0);
  }
  ret = 1;
  done:
  EVP_MAC_CTX_free(ctx);
  return ret;
}

c_fn static int kmac_init(EVP_MAC_CTX * ctx, const unsigned char * custom, size_t customlen) {
  OSSL_PARAM params[2];
  if (custom == ((void *)0) || customlen == 0)
    return 1;
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_MAC_PARAM_custom, (void *)custom, customlen);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_MAC_CTX_set_params(ctx, params) > 0;
}

c_fn static int kmac_derive(EVP_MAC_CTX * ctx, unsigned char * out, size_t outlen, const unsigned char * context, size_t contextlen) {
  OSSL_PARAM params[2];
  params[0] = OSSL_PARAM_construct_size_t(OSSL_MAC_PARAM_size, &outlen);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_MAC_CTX_set_params(ctx, params) > 0 && EVP_MAC_update(ctx, context, contextlen) && EVP_MAC_final(ctx, out, ((void *)0), outlen);
}

c_fn static int kbkdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KBKDF * ctx = (KBKDF *)vctx;
  int ret = 0;
  unsigned char * k_i = ((void *)0);
  uint32_t l = 0;
  size_t h = 0;
  uint64_t counter_max;
  if (!ossl_prov_is_running() || !kbkdf_set_ctx_params(ctx, params))
    return 0;
  if (ctx->ctx_init == ((void *)0)) {
    if (ctx->ki_len == 0 || ctx->ki == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/kbkdf.c", 321, __func__), ERR_set_error)((57), (114), ((void *)0));
      return 0;
    }
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/kbkdf.c", 326, __func__), ERR_set_error)((57), (150), ((void *)0));
    return 0;
  }
  if (keylen == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/kbkdf.c", 332, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if (ctx->is_kmac) {
    ret = kmac_derive(ctx->ctx_init, key, keylen, ctx->context, ctx->context_len);
    goto done;
  }
  h = EVP_MAC_CTX_get_mac_size(ctx->ctx_init);
  if (h == 0)
    goto done;
  if (ctx->iv_len != 0 && ctx->iv_len != h) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/kbkdf.c", 347, __func__), ERR_set_error)((57), (154), ((void *)0));
    goto done;
  }
  if (ctx->mode == COUNTER) {
    counter_max = (uint64_t)1 << (uint64_t)ctx->r;
    if ((uint64_t)(keylen / h) >= counter_max) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/kbkdf.c", 355, __func__), ERR_set_error)((57), (105), ((void *)0));
      goto done;
    }
  }
  if (ctx->use_l != 0)
    l = be32((uint32_t)(keylen * 8));
  k_i = CRYPTO_zalloc(h, "providers/implementations/kdfs/kbkdf.c", 363);
  if (k_i == ((void *)0))
    goto done;
  ret = derive(ctx->ctx_init, ctx->mode, ctx->iv, ctx->iv_len, ctx->label, ctx->label_len, ctx->context, ctx->context_len, k_i, h, l, ctx->use_separator, key, keylen, ctx->r);
  done:
  if (ret != 1)
    OPENSSL_cleanse(key, keylen);
  CRYPTO_clear_free(k_i, h, "providers/implementations/kdfs/kbkdf.c", 373);
  return ret;
}

c_fn static int kbkdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  KBKDF * ctx = (KBKDF *)vctx;
  OSSL_LIB_CTX * libctx;
  struct kbkdf_set_ctx_params_st p;
  const char * s;
  if (ctx == ((void *)0) || !kbkdf_set_ctx_params_decoder(params, &p))
    return 0;
  libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (!1)
    return 0;
  if (!ossl_prov_macctx_load(&ctx->ctx_init, p.mac, p.cipher, p.digest, p.propq, ((void *)0), ((void *)0), ((void *)0), libctx))
    return 0;
  if (ctx->ctx_init != ((void *)0)) {
    ctx->is_kmac = 0;
    if (EVP_MAC_is_a(EVP_MAC_CTX_get0_mac(ctx->ctx_init), "KMAC128") || EVP_MAC_is_a(EVP_MAC_CTX_get0_mac(ctx->ctx_init), "KMAC256")) {
      ctx->is_kmac = 1;
    } else
      if (!EVP_MAC_is_a(EVP_MAC_CTX_get0_mac(ctx->ctx_init), "HMAC") && !EVP_MAC_is_a(EVP_MAC_CTX_get0_mac(ctx->ctx_init), "CMAC")) {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/kbkdf.c", 407, __func__), ERR_set_error)((57), (151), ((void *)0));
        return 0;
      }
  }
  if (p.mode != ((void *)0)) {
    if (!OSSL_PARAM_get_utf8_string_ptr(p.mode, &s))
      return 0;
    if (OPENSSL_strncasecmp("counter", s, p.mode->data_size) == 0) {
      ctx->mode = COUNTER;
    } else
      if (OPENSSL_strncasecmp("feedback", s, p.mode->data_size) == 0) {
        ctx->mode = FEEDBACK;
      } else {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/kbkdf.c", 420, __func__), ERR_set_error)((57), (125), ((void *)0));
        return 0;
      }
  }
  if (ossl_param_get1_octet_string_from_param(p.key, &ctx->ki, &ctx->ki_len) == 0)
    return 0;
  if (ossl_param_get1_octet_string_from_param(p.salt, &ctx->label, &ctx->label_len) == 0)
    return 0;
  if (ossl_param_get1_concat_octet_string(p.num_info, p.info, &ctx->context, &ctx->context_len) == 0)
    return 0;
  if (ossl_param_get1_octet_string_from_param(p.seed, &ctx->iv, &ctx->iv_len) == 0)
    return 0;
  if (p.use_l != ((void *)0) && !OSSL_PARAM_get_int(p.use_l, &ctx->use_l))
    return 0;
  if (p.r != ((void *)0)) {
    int new_r = 0;
    if (!OSSL_PARAM_get_int(p.r, &new_r))
      return 0;
    if (new_r != 8 && new_r != 16 && new_r != 24 && new_r != 32)
      return 0;
    ctx->r = new_r;
  }
  if (p.sep != ((void *)0) && !OSSL_PARAM_get_int(p.sep, &ctx->use_separator))
    return 0;
  if (ctx->ctx_init != ((void *)0) && ctx->ki_len != 0) {
    if ((ctx->is_kmac && !kmac_init(ctx->ctx_init, ctx->label, ctx->label_len)) || !EVP_MAC_init(ctx->ctx_init, ctx->ki, ctx->ki_len, ((void *)0)))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * kbkdf_settable_ctx_params(void * ctx, void * provctx) {
  return kbkdf_set_ctx_params_list;
}

c_fn static int kbkdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct kbkdf_get_ctx_params_st p;
  KBKDF * ctx = (KBKDF *)vctx;
  if (ctx == ((void *)0) || !kbkdf_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, (18446744073709551615UL)))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * kbkdf_gettable_ctx_params(void * ctx, void * provctx) {
  return kbkdf_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_kbkdf_functions[10] = {
  { 1, (void (*)(void))kbkdf_new }, { 2, (void (*)(void))kbkdf_dup }, { 3, (void (*)(void))kbkdf_free }, { 4, (void (*)(void))kbkdf_reset }, { 5, (void (*)(void))kbkdf_derive }, { 8, (void (*)(void))kbkdf_settable_ctx_params }, { 11, (void (*)(void))kbkdf_set_ctx_params }, { 7, (void (*)(void))kbkdf_gettable_ctx_params },
  { 10, (void (*)(void))kbkdf_get_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Kbkdf
