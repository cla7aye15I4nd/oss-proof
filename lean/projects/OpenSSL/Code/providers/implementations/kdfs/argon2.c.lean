import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Argon2

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/argon2.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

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

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_uint32(const OSSL_PARAM * p, uint32_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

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

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex2(EVP_MD_CTX * ctx, const EVP_MD * type, const OSSL_PARAM * params);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_CTX_set_params(EVP_MAC_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern const char *const OSSL_DIGEST_PARAM_size;

c_global extern const char *const OSSL_KDF_PARAM_argon2_ad;

c_global extern const char *const OSSL_KDF_PARAM_argon2_lanes;

c_global extern const char *const OSSL_KDF_PARAM_argon2_memcost;

c_global extern const char *const OSSL_KDF_PARAM_argon2_version;

c_global extern const char *const OSSL_KDF_PARAM_early_clean;

c_global extern const char *const OSSL_KDF_PARAM_iter;

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_global extern const char *const OSSL_KDF_PARAM_secret;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_KDF_PARAM_threads;

c_global extern const char *const OSSL_MAC_PARAM_key;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_typedef uint32_t CRYPTO_THREAD_RETVAL;

c_typedef CRYPTO_THREAD_RETVAL (*CRYPTO_THREAD_ROUTINE)(void *);

c_proto void * ossl_crypto_thread_start(OSSL_LIB_CTX * ctx, CRYPTO_THREAD_ROUTINE start, void * data);

c_proto int ossl_crypto_thread_join(void * task, CRYPTO_THREAD_RETVAL * retval);

c_proto int ossl_crypto_thread_clean(void * vhandle);

c_proto uint64_t ossl_get_avail_threads(OSSL_LIB_CTX * ctx);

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

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM argon2_set_ctx_params_list[13] = {
  { (("pass")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("secret")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("ad")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("iter")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("threads")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("lanes")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) },
  { (("memcost")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("early_clean")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("version")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct argon2_set_ctx_params_st {
  OSSL_PARAM * ad;
  OSSL_PARAM * eclean;
  OSSL_PARAM * iter;
  OSSL_PARAM * lanes;
  OSSL_PARAM * mem;
  OSSL_PARAM * propq;
  OSSL_PARAM * pw;
  OSSL_PARAM * salt;
  OSSL_PARAM * secret;
  OSSL_PARAM * size;
  OSSL_PARAM * thrds;
  OSSL_PARAM * vers;
};

c_pp "__attribute__((unused))"
c_fn static int argon2_set_ctx_params_decoder(const OSSL_PARAM * p, struct argon2_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_argon2_ad ? 2142 : s == OSSL_KDF_PARAM_argon2_lanes ? 3947 : s == OSSL_KDF_PARAM_argon2_memcost ? 3714 : s == OSSL_KDF_PARAM_argon2_version ? 139 : s == OSSL_KDF_PARAM_early_clean ? 2888 : s == OSSL_KDF_PARAM_iter ? 4022 : s == OSSL_KDF_PARAM_password ? 4027 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_salt ? 4032 : s == OSSL_KDF_PARAM_secret ? 3872 : s == OSSL_KDF_PARAM_size ? 2294 : s == OSSL_KDF_PARAM_threads ? 3730 : -1) {
        default:
          break;
        case 2142:
          goto ossl_kdf_param_argon2_ad;
        case 3947:
          goto ossl_kdf_param_argon2_lanes;
        case 3714:
          goto ossl_kdf_param_argon2_memcost;
        case 139:
          goto ossl_kdf_param_argon2_version;
        case 2888:
          goto ossl_kdf_param_early_clean;
        case 4022:
          goto ossl_kdf_param_iter;
        case 4027:
          goto ossl_kdf_param_password;
        case 1599:
          goto ossl_kdf_param_properties;
        case 4032:
          goto ossl_kdf_param_salt;
        case 3872:
          goto ossl_kdf_param_secret;
        case 2294:
          goto ossl_kdf_param_size;
        case 3730:
          goto ossl_kdf_param_threads;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        if (__builtin_expect(!!(strcmp("d", s + 1) == 0), 1)) {
          ossl_kdf_param_argon2_ad:
          if (__builtin_expect(!!(r->ad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 114, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ad = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("arly_clean", s + 1) == 0), 1)) {
          ossl_kdf_param_early_clean:
          if (__builtin_expect(!!(r->eclean != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 126, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->eclean = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("ter", s + 1) == 0), 1)) {
          ossl_kdf_param_iter:
          if (__builtin_expect(!!(r->iter != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 138, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->iter = (OSSL_PARAM *)p;
        }
      break;
      case 'l':
        if (__builtin_expect(!!(strcmp("anes", s + 1) == 0), 1)) {
          ossl_kdf_param_argon2_lanes:
          if (__builtin_expect(!!(r->lanes != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 150, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->lanes = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("emcost", s + 1) == 0), 1)) {
          ossl_kdf_param_argon2_memcost:
          if (__builtin_expect(!!(r->mem != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 162, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mem = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("ss", s + 2) == 0), 1)) {
            ossl_kdf_param_password:
            if (__builtin_expect(!!(r->pw != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 178, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pw = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("operties", s + 2) == 0), 1)) {
            ossl_kdf_param_properties:
            if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 190, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->propq = (OSSL_PARAM *)p;
          }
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
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 207, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->salt = (OSSL_PARAM *)p;
          }
        break;
        case 'e':
          if (__builtin_expect(!!(strcmp("cret", s + 2) == 0), 1)) {
            ossl_kdf_param_secret:
            if (__builtin_expect(!!(r->secret != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 219, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->secret = (OSSL_PARAM *)p;
          }
        break;
        case 'i':
          if (__builtin_expect(!!(strcmp("ze", s + 2) == 0), 1)) {
            ossl_kdf_param_size:
            if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 231, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->size = (OSSL_PARAM *)p;
          }
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("hreads", s + 1) == 0), 1)) {
          ossl_kdf_param_threads:
          if (__builtin_expect(!!(r->thrds != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 244, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->thrds = (OSSL_PARAM *)p;
        }
      break;
      case 'v':
        if (__builtin_expect(!!(strcmp("ersion", s + 1) == 0), 1)) {
          ossl_kdf_param_argon2_version:
          if (__builtin_expect(!!(r->vers != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 256, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->vers = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM argon2_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct argon2_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int argon2_get_ctx_params_decoder(const OSSL_PARAM * p, struct argon2_get_ctx_params_st * r) {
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
      if (__builtin_expect(!!(strcmp("size", s + 0) == 0), 1)) {
        ossl_kdf_param_size:
        if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/argon2.inc", 304, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->size = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_typedef struct {
  uint64_t v[128];
} BLOCK;

c_typedef enum { ARGON2_VERSION_10 = 16, ARGON2_VERSION_13 = 19, ARGON2_VERSION_NUMBER = 19 } ARGON2_VERSION;

c_typedef enum { ARGON2_D = 0, ARGON2_I = 1, ARGON2_ID = 2 } ARGON2_TYPE;

c_typedef struct {
  uint32_t pass;
  uint32_t lane;
  uint8_t slice;
  uint32_t index;
} ARGON2_POS;

c_typedef struct {
  void * provctx;
  uint32_t outlen;
  uint8_t * pwd;
  uint32_t pwdlen;
  uint8_t * salt;
  uint32_t saltlen;
  uint8_t * secret;
  uint32_t secretlen;
  uint8_t * ad;
  uint32_t adlen;
  uint32_t t_cost;
  uint32_t m_cost;
  uint32_t lanes;
  uint32_t threads;
  uint32_t version;
  uint32_t early_clean;
  ARGON2_TYPE type;
  BLOCK * memory;
  uint32_t passes;
  uint32_t memory_blocks;
  uint32_t segment_length;
  uint32_t lane_length;
  OSSL_LIB_CTX * libctx;
  EVP_MD * md;
  EVP_MAC * mac;
  char * propq;
} KDF_ARGON2;

c_typedef struct {
  ARGON2_POS pos;
  KDF_ARGON2 * ctx;
} ARGON2_THREAD_DATA;

c_proto static void * kdf_argon2i_new(void * arg0);

c_proto static void * kdf_argon2d_new(void * arg0);

c_proto static void * kdf_argon2id_new(void * arg0);

c_proto static void kdf_argon2_free(void * arg0);

c_proto static void kdf_argon2_reset(void * arg0);

c_proto static int kdf_argon2_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * kdf_argon2_settable_ctx_params(void * arg0, void * arg1);

c_proto static int kdf_argon2_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static void kdf_argon2_init(KDF_ARGON2 * ctx, ARGON2_TYPE t);

c_proto static int kdf_argon2_ctx_set_threads(KDF_ARGON2 * ctx, uint32_t threads);

c_proto static int kdf_argon2_ctx_set_lanes(KDF_ARGON2 * ctx, uint32_t lanes);

c_proto static int kdf_argon2_ctx_set_t_cost(KDF_ARGON2 * ctx, uint32_t t_cost);

c_proto static int kdf_argon2_ctx_set_m_cost(KDF_ARGON2 * ctx, uint32_t m_cost);

c_proto static int kdf_argon2_ctx_set_out_length(KDF_ARGON2 * ctx, uint32_t outlen);

c_proto static int kdf_argon2_ctx_set_secret(KDF_ARGON2 * ctx, const OSSL_PARAM * p);

c_proto static int kdf_argon2_ctx_set_pwd(KDF_ARGON2 * ctx, const OSSL_PARAM * p);

c_proto static int kdf_argon2_ctx_set_salt(KDF_ARGON2 * ctx, const OSSL_PARAM * p);

c_proto static int kdf_argon2_ctx_set_ad(KDF_ARGON2 * ctx, const OSSL_PARAM * p);

c_proto static int kdf_argon2_get_ctx_params(void * vctx, OSSL_PARAM * params);

c_proto static int kdf_argon2_ctx_set_version(KDF_ARGON2 * ctx, uint32_t version);

c_proto static const OSSL_PARAM * kdf_argon2_gettable_ctx_params(void * ctx, void * p_ctx);

c_proto static int argon2_set_ctx_params(KDF_ARGON2 * ctx, const OSSL_PARAM * params, OSSL_PARAM * * size_param_ptr);

c_proto static inline uint64_t load64(const uint8_t * src);

c_proto static inline void store32(uint8_t * dst, uint32_t w);

c_proto static inline void store64(uint8_t * dst, uint64_t w);

c_proto static inline uint64_t rotr64(const uint64_t w, const unsigned int c);

c_proto static inline uint64_t mul_lower(uint64_t x, uint64_t y);

c_proto static void init_block_value(BLOCK * b, uint8_t in);

c_proto static void copy_block(BLOCK * dst, const BLOCK * src);

c_proto static void xor_block(BLOCK * dst, const BLOCK * src);

c_proto static void load_block(BLOCK * dst, const void * input);

c_proto static void store_block(void * output, const BLOCK * src);

c_proto static void fill_first_blocks(uint8_t * blockhash, const KDF_ARGON2 * ctx);

c_proto static void fill_block(const BLOCK * prev, const BLOCK * ref, BLOCK * next, int with_xor);

c_proto static void next_addresses(BLOCK * address_block, BLOCK * input_block, const BLOCK * zero_block);

c_proto static int data_indep_addressing(const KDF_ARGON2 * ctx, uint32_t pass, uint8_t slice);

c_proto static uint32_t index_alpha(const KDF_ARGON2 * ctx, uint32_t pass, uint8_t slice, uint32_t index, uint32_t pseudo_rand, int same_lane);

c_proto static void fill_segment(const KDF_ARGON2 * ctx, uint32_t pass, uint32_t lane, uint8_t slice);

c_proto static uint32_t fill_segment_thr(void * thread_data);

c_proto static int fill_mem_blocks_mt(KDF_ARGON2 * ctx);

c_proto static int fill_mem_blocks_st(KDF_ARGON2 * ctx);

c_proto static inline int fill_memory_blocks(KDF_ARGON2 * ctx);

c_proto static void initial_hash(uint8_t * blockhash, KDF_ARGON2 * ctx);

c_proto static int initialize(KDF_ARGON2 * ctx);

c_proto static void finalize(const KDF_ARGON2 * ctx, void * out);

c_proto static int blake2b(EVP_MD * md, EVP_MAC * mac, void * out, size_t outlen, const void * in, size_t inlen, const void * key, size_t keylen);

c_proto static int blake2b_long(EVP_MD * md, EVP_MAC * mac, unsigned char * out, size_t outlen, const void * in, size_t inlen);

c_fn static inline uint64_t load64(const uint8_t * src) {
  return (((uint64_t)src[0]) << 0) | (((uint64_t)src[1]) << 8) | (((uint64_t)src[2]) << 16) | (((uint64_t)src[3]) << 24) | (((uint64_t)src[4]) << 32) | (((uint64_t)src[5]) << 40) | (((uint64_t)src[6]) << 48) | (((uint64_t)src[7]) << 56);
}

c_fn static inline void store32(uint8_t * dst, uint32_t w) {
  dst[0] = (uint8_t)(w >> 0);
  dst[1] = (uint8_t)(w >> 8);
  dst[2] = (uint8_t)(w >> 16);
  dst[3] = (uint8_t)(w >> 24);
}

c_fn static inline void store64(uint8_t * dst, uint64_t w) {
  dst[0] = (uint8_t)(w >> 0);
  dst[1] = (uint8_t)(w >> 8);
  dst[2] = (uint8_t)(w >> 16);
  dst[3] = (uint8_t)(w >> 24);
  dst[4] = (uint8_t)(w >> 32);
  dst[5] = (uint8_t)(w >> 40);
  dst[6] = (uint8_t)(w >> 48);
  dst[7] = (uint8_t)(w >> 56);
}

c_fn static inline uint64_t rotr64(const uint64_t w, const unsigned int c) {
  return (w >> c) | (w << (64 - c));
}

c_fn static inline uint64_t mul_lower(uint64_t x, uint64_t y) {
  const uint64_t m = 4294967295UL;
  return (x & m) * (y & m);
}

c_fn static void init_block_value(BLOCK * b, uint8_t in) {
  memset(b->v, in, (sizeof((b->v))));
}

c_fn static void copy_block(BLOCK * dst, const BLOCK * src) {
  memcpy(dst->v, src->v, (sizeof(uint64_t)) * ((1024) / 8));
}

c_fn static void xor_block(BLOCK * dst, const BLOCK * src) {
  int i;
  for (i = 0; i < ((1024) / 8); ++i)
    dst->v[i] ^= src->v[i];
}

c_fn static void load_block(BLOCK * dst, const void * input) {
  unsigned int i;
  for (i = 0; i < ((1024) / 8); ++i)
    dst->v[i] = load64((const uint8_t *)input + i * (sizeof((dst->v[i]))));
}

c_fn static void store_block(void * output, const BLOCK * src) {
  unsigned int i;
  for (i = 0; i < ((1024) / 8); ++i)
    store64((uint8_t *)output + i * (sizeof((src->v[i]))), src->v[i]);
}

c_fn static void fill_first_blocks(uint8_t * blockhash, const KDF_ARGON2 * ctx) {
  uint32_t l;
  uint8_t blockhash_bytes[1024];
  for (l = 0; l < ctx->lanes; ++l) {
    store32(blockhash + 64, 0);
    store32(blockhash + 64 + 4, l);
    blake2b_long(ctx->md, ctx->mac, blockhash_bytes, 1024, blockhash, (64 + (2 * (sizeof(uint32_t)))));
    load_block(&ctx->memory[l * ctx->lane_length + 0], blockhash_bytes);
    store32(blockhash + 64, 1);
    blake2b_long(ctx->md, ctx->mac, blockhash_bytes, 1024, blockhash, (64 + (2 * (sizeof(uint32_t)))));
    load_block(&ctx->memory[l * ctx->lane_length + 1], blockhash_bytes);
  }
  OPENSSL_cleanse(blockhash_bytes, 1024);
}

c_fn static void fill_block(const BLOCK * prev, const BLOCK * ref, BLOCK * next, int with_xor) {
  BLOCK blockR;
  BLOCK tmp;
  unsigned int i;
  copy_block(&blockR, ref);
  xor_block(&blockR, prev);
  copy_block(&tmp, &blockR);
  if (with_xor)
    xor_block(&tmp, next);
  for (i = 0; i < 8; ++i)
    do {
      uint64_t * base = &blockR.v[16 * i];
      do {
        do {
          *base = *base + *(base + 4) + 2 * mul_lower(*base, *(base + 4));
          *(base + 12) = rotr64(*(base + 12) ^ *base, 32);
          *(base + 8) = *(base + 8) + *(base + 12) + 2 * mul_lower(*(base + 8), *(base + 12));
          *(base + 4) = rotr64(*(base + 4) ^ *(base + 8), 24);
          *base = *base + *(base + 4) + 2 * mul_lower(*base, *(base + 4));
          *(base + 12) = rotr64(*(base + 12) ^ *base, 16);
          *(base + 8) = *(base + 8) + *(base + 12) + 2 * mul_lower(*(base + 8), *(base + 12));
          *(base + 4) = rotr64(*(base + 4) ^ *(base + 8), 63);
        } while ((void)0, 0);
        do {
          *(base + 1) = *(base + 1) + *(base + 5) + 2 * mul_lower(*(base + 1), *(base + 5));
          *(base + 13) = rotr64(*(base + 13) ^ *(base + 1), 32);
          *(base + 9) = *(base + 9) + *(base + 13) + 2 * mul_lower(*(base + 9), *(base + 13));
          *(base + 5) = rotr64(*(base + 5) ^ *(base + 9), 24);
          *(base + 1) = *(base + 1) + *(base + 5) + 2 * mul_lower(*(base + 1), *(base + 5));
          *(base + 13) = rotr64(*(base + 13) ^ *(base + 1), 16);
          *(base + 9) = *(base + 9) + *(base + 13) + 2 * mul_lower(*(base + 9), *(base + 13));
          *(base + 5) = rotr64(*(base + 5) ^ *(base + 9), 63);
        } while ((void)0, 0);
        do {
          *(base + 2) = *(base + 2) + *(base + 6) + 2 * mul_lower(*(base + 2), *(base + 6));
          *(base + 14) = rotr64(*(base + 14) ^ *(base + 2), 32);
          *(base + 10) = *(base + 10) + *(base + 14) + 2 * mul_lower(*(base + 10), *(base + 14));
          *(base + 6) = rotr64(*(base + 6) ^ *(base + 10), 24);
          *(base + 2) = *(base + 2) + *(base + 6) + 2 * mul_lower(*(base + 2), *(base + 6));
          *(base + 14) = rotr64(*(base + 14) ^ *(base + 2), 16);
          *(base + 10) = *(base + 10) + *(base + 14) + 2 * mul_lower(*(base + 10), *(base + 14));
          *(base + 6) = rotr64(*(base + 6) ^ *(base + 10), 63);
        } while ((void)0, 0);
        do {
          *(base + 3) = *(base + 3) + *(base + 7) + 2 * mul_lower(*(base + 3), *(base + 7));
          *(base + 15) = rotr64(*(base + 15) ^ *(base + 3), 32);
          *(base + 11) = *(base + 11) + *(base + 15) + 2 * mul_lower(*(base + 11), *(base + 15));
          *(base + 7) = rotr64(*(base + 7) ^ *(base + 11), 24);
          *(base + 3) = *(base + 3) + *(base + 7) + 2 * mul_lower(*(base + 3), *(base + 7));
          *(base + 15) = rotr64(*(base + 15) ^ *(base + 3), 16);
          *(base + 11) = *(base + 11) + *(base + 15) + 2 * mul_lower(*(base + 11), *(base + 15));
          *(base + 7) = rotr64(*(base + 7) ^ *(base + 11), 63);
        } while ((void)0, 0);
        do {
          *base = *base + *(base + 5) + 2 * mul_lower(*base, *(base + 5));
          *(base + 15) = rotr64(*(base + 15) ^ *base, 32);
          *(base + 10) = *(base + 10) + *(base + 15) + 2 * mul_lower(*(base + 10), *(base + 15));
          *(base + 5) = rotr64(*(base + 5) ^ *(base + 10), 24);
          *base = *base + *(base + 5) + 2 * mul_lower(*base, *(base + 5));
          *(base + 15) = rotr64(*(base + 15) ^ *base, 16);
          *(base + 10) = *(base + 10) + *(base + 15) + 2 * mul_lower(*(base + 10), *(base + 15));
          *(base + 5) = rotr64(*(base + 5) ^ *(base + 10), 63);
        } while ((void)0, 0);
        do {
          *(base + 1) = *(base + 1) + *(base + 6) + 2 * mul_lower(*(base + 1), *(base + 6));
          *(base + 12) = rotr64(*(base + 12) ^ *(base + 1), 32);
          *(base + 11) = *(base + 11) + *(base + 12) + 2 * mul_lower(*(base + 11), *(base + 12));
          *(base + 6) = rotr64(*(base + 6) ^ *(base + 11), 24);
          *(base + 1) = *(base + 1) + *(base + 6) + 2 * mul_lower(*(base + 1), *(base + 6));
          *(base + 12) = rotr64(*(base + 12) ^ *(base + 1), 16);
          *(base + 11) = *(base + 11) + *(base + 12) + 2 * mul_lower(*(base + 11), *(base + 12));
          *(base + 6) = rotr64(*(base + 6) ^ *(base + 11), 63);
        } while ((void)0, 0);
        do {
          *(base + 2) = *(base + 2) + *(base + 7) + 2 * mul_lower(*(base + 2), *(base + 7));
          *(base + 13) = rotr64(*(base + 13) ^ *(base + 2), 32);
          *(base + 8) = *(base + 8) + *(base + 13) + 2 * mul_lower(*(base + 8), *(base + 13));
          *(base + 7) = rotr64(*(base + 7) ^ *(base + 8), 24);
          *(base + 2) = *(base + 2) + *(base + 7) + 2 * mul_lower(*(base + 2), *(base + 7));
          *(base + 13) = rotr64(*(base + 13) ^ *(base + 2), 16);
          *(base + 8) = *(base + 8) + *(base + 13) + 2 * mul_lower(*(base + 8), *(base + 13));
          *(base + 7) = rotr64(*(base + 7) ^ *(base + 8), 63);
        } while ((void)0, 0);
        do {
          *(base + 3) = *(base + 3) + *(base + 4) + 2 * mul_lower(*(base + 3), *(base + 4));
          *(base + 14) = rotr64(*(base + 14) ^ *(base + 3), 32);
          *(base + 9) = *(base + 9) + *(base + 14) + 2 * mul_lower(*(base + 9), *(base + 14));
          *(base + 4) = rotr64(*(base + 4) ^ *(base + 9), 24);
          *(base + 3) = *(base + 3) + *(base + 4) + 2 * mul_lower(*(base + 3), *(base + 4));
          *(base + 14) = rotr64(*(base + 14) ^ *(base + 3), 16);
          *(base + 9) = *(base + 9) + *(base + 14) + 2 * mul_lower(*(base + 9), *(base + 14));
          *(base + 4) = rotr64(*(base + 4) ^ *(base + 9), 63);
        } while ((void)0, 0);
      } while ((void)0, 0);
    } while ((void)0, 0);
  for (i = 0; i < 8; ++i)
    do {
      uint64_t * base = &blockR.v[2 * i];
      do {
        do {
          *base = *base + *(base + 32) + 2 * mul_lower(*base, *(base + 32));
          *(base + 96) = rotr64(*(base + 96) ^ *base, 32);
          *(base + 64) = *(base + 64) + *(base + 96) + 2 * mul_lower(*(base + 64), *(base + 96));
          *(base + 32) = rotr64(*(base + 32) ^ *(base + 64), 24);
          *base = *base + *(base + 32) + 2 * mul_lower(*base, *(base + 32));
          *(base + 96) = rotr64(*(base + 96) ^ *base, 16);
          *(base + 64) = *(base + 64) + *(base + 96) + 2 * mul_lower(*(base + 64), *(base + 96));
          *(base + 32) = rotr64(*(base + 32) ^ *(base + 64), 63);
        } while ((void)0, 0);
        do {
          *(base + 1) = *(base + 1) + *(base + 33) + 2 * mul_lower(*(base + 1), *(base + 33));
          *(base + 97) = rotr64(*(base + 97) ^ *(base + 1), 32);
          *(base + 65) = *(base + 65) + *(base + 97) + 2 * mul_lower(*(base + 65), *(base + 97));
          *(base + 33) = rotr64(*(base + 33) ^ *(base + 65), 24);
          *(base + 1) = *(base + 1) + *(base + 33) + 2 * mul_lower(*(base + 1), *(base + 33));
          *(base + 97) = rotr64(*(base + 97) ^ *(base + 1), 16);
          *(base + 65) = *(base + 65) + *(base + 97) + 2 * mul_lower(*(base + 65), *(base + 97));
          *(base + 33) = rotr64(*(base + 33) ^ *(base + 65), 63);
        } while ((void)0, 0);
        do {
          *(base + 16) = *(base + 16) + *(base + 48) + 2 * mul_lower(*(base + 16), *(base + 48));
          *(base + 112) = rotr64(*(base + 112) ^ *(base + 16), 32);
          *(base + 80) = *(base + 80) + *(base + 112) + 2 * mul_lower(*(base + 80), *(base + 112));
          *(base + 48) = rotr64(*(base + 48) ^ *(base + 80), 24);
          *(base + 16) = *(base + 16) + *(base + 48) + 2 * mul_lower(*(base + 16), *(base + 48));
          *(base + 112) = rotr64(*(base + 112) ^ *(base + 16), 16);
          *(base + 80) = *(base + 80) + *(base + 112) + 2 * mul_lower(*(base + 80), *(base + 112));
          *(base + 48) = rotr64(*(base + 48) ^ *(base + 80), 63);
        } while ((void)0, 0);
        do {
          *(base + 17) = *(base + 17) + *(base + 49) + 2 * mul_lower(*(base + 17), *(base + 49));
          *(base + 113) = rotr64(*(base + 113) ^ *(base + 17), 32);
          *(base + 81) = *(base + 81) + *(base + 113) + 2 * mul_lower(*(base + 81), *(base + 113));
          *(base + 49) = rotr64(*(base + 49) ^ *(base + 81), 24);
          *(base + 17) = *(base + 17) + *(base + 49) + 2 * mul_lower(*(base + 17), *(base + 49));
          *(base + 113) = rotr64(*(base + 113) ^ *(base + 17), 16);
          *(base + 81) = *(base + 81) + *(base + 113) + 2 * mul_lower(*(base + 81), *(base + 113));
          *(base + 49) = rotr64(*(base + 49) ^ *(base + 81), 63);
        } while ((void)0, 0);
        do {
          *base = *base + *(base + 33) + 2 * mul_lower(*base, *(base + 33));
          *(base + 113) = rotr64(*(base + 113) ^ *base, 32);
          *(base + 80) = *(base + 80) + *(base + 113) + 2 * mul_lower(*(base + 80), *(base + 113));
          *(base + 33) = rotr64(*(base + 33) ^ *(base + 80), 24);
          *base = *base + *(base + 33) + 2 * mul_lower(*base, *(base + 33));
          *(base + 113) = rotr64(*(base + 113) ^ *base, 16);
          *(base + 80) = *(base + 80) + *(base + 113) + 2 * mul_lower(*(base + 80), *(base + 113));
          *(base + 33) = rotr64(*(base + 33) ^ *(base + 80), 63);
        } while ((void)0, 0);
        do {
          *(base + 1) = *(base + 1) + *(base + 48) + 2 * mul_lower(*(base + 1), *(base + 48));
          *(base + 96) = rotr64(*(base + 96) ^ *(base + 1), 32);
          *(base + 81) = *(base + 81) + *(base + 96) + 2 * mul_lower(*(base + 81), *(base + 96));
          *(base + 48) = rotr64(*(base + 48) ^ *(base + 81), 24);
          *(base + 1) = *(base + 1) + *(base + 48) + 2 * mul_lower(*(base + 1), *(base + 48));
          *(base + 96) = rotr64(*(base + 96) ^ *(base + 1), 16);
          *(base + 81) = *(base + 81) + *(base + 96) + 2 * mul_lower(*(base + 81), *(base + 96));
          *(base + 48) = rotr64(*(base + 48) ^ *(base + 81), 63);
        } while ((void)0, 0);
        do {
          *(base + 16) = *(base + 16) + *(base + 49) + 2 * mul_lower(*(base + 16), *(base + 49));
          *(base + 97) = rotr64(*(base + 97) ^ *(base + 16), 32);
          *(base + 64) = *(base + 64) + *(base + 97) + 2 * mul_lower(*(base + 64), *(base + 97));
          *(base + 49) = rotr64(*(base + 49) ^ *(base + 64), 24);
          *(base + 16) = *(base + 16) + *(base + 49) + 2 * mul_lower(*(base + 16), *(base + 49));
          *(base + 97) = rotr64(*(base + 97) ^ *(base + 16), 16);
          *(base + 64) = *(base + 64) + *(base + 97) + 2 * mul_lower(*(base + 64), *(base + 97));
          *(base + 49) = rotr64(*(base + 49) ^ *(base + 64), 63);
        } while ((void)0, 0);
        do {
          *(base + 17) = *(base + 17) + *(base + 32) + 2 * mul_lower(*(base + 17), *(base + 32));
          *(base + 112) = rotr64(*(base + 112) ^ *(base + 17), 32);
          *(base + 65) = *(base + 65) + *(base + 112) + 2 * mul_lower(*(base + 65), *(base + 112));
          *(base + 32) = rotr64(*(base + 32) ^ *(base + 65), 24);
          *(base + 17) = *(base + 17) + *(base + 32) + 2 * mul_lower(*(base + 17), *(base + 32));
          *(base + 112) = rotr64(*(base + 112) ^ *(base + 17), 16);
          *(base + 65) = *(base + 65) + *(base + 112) + 2 * mul_lower(*(base + 65), *(base + 112));
          *(base + 32) = rotr64(*(base + 32) ^ *(base + 65), 63);
        } while ((void)0, 0);
      } while ((void)0, 0);
    } while ((void)0, 0);
  copy_block(next, &tmp);
  xor_block(next, &blockR);
}

c_fn static void next_addresses(BLOCK * address_block, BLOCK * input_block, const BLOCK * zero_block) {
  input_block->v[6]++;
  fill_block(zero_block, input_block, address_block, 0);
  fill_block(zero_block, address_block, address_block, 0);
}

c_fn static int data_indep_addressing(const KDF_ARGON2 * ctx, uint32_t pass, uint8_t slice) {
  switch (ctx->type) {
  case ARGON2_I:
    return 1;
  case ARGON2_ID:
    return (pass == 0) && (slice < 4U / 2);
  case ARGON2_D:
  default:
    return 0;
  }
}

c_fn static uint32_t index_alpha(const KDF_ARGON2 * ctx, uint32_t pass, uint8_t slice, uint32_t index, uint32_t pseudo_rand, int same_lane) {
  uint32_t ref_area_sz;
  uint64_t rel_pos;
  uint32_t start_pos;
  uint32_t abs_pos;
  start_pos = 0;
  switch (pass) {
  case 0:
    if (slice == 0)
      ref_area_sz = index - 1;
    else
      if (same_lane)
        ref_area_sz = slice * ctx->segment_length + index - 1;
      else
        ref_area_sz = slice * ctx->segment_length + ((index == 0) ? (-1) : 0);
  break;
  default:
    if (same_lane)
      ref_area_sz = ctx->lane_length - ctx->segment_length + index - 1;
    else
      ref_area_sz = ctx->lane_length - ctx->segment_length + ((index == 0) ? (-1) : 0);
  if (slice != 4U - 1)
    start_pos = (slice + 1) * ctx->segment_length;
  break;
  }
  rel_pos = pseudo_rand;
  rel_pos = rel_pos * rel_pos >> 32;
  rel_pos = ref_area_sz - 1 - (ref_area_sz * rel_pos >> 32);
  abs_pos = (start_pos + rel_pos) % ctx->lane_length;
  return abs_pos;
}

c_fn static void fill_segment(const KDF_ARGON2 * ctx, uint32_t pass, uint32_t lane, uint8_t slice) {
  BLOCK * ref_block = ((void *)0);
  BLOCK * curr_block = ((void *)0);
  BLOCK address_block;
  BLOCK input_block;
  BLOCK zero_block;
  uint64_t rnd;
  uint64_t ref_index;
  uint64_t ref_lane;
  uint32_t prev_offset;
  uint32_t start_idx;
  uint32_t j;
  uint32_t curr_offset;
  memset(&input_block, 0, (sizeof(BLOCK)));
  if (ctx == ((void *)0))
    return;
  if (data_indep_addressing(ctx, pass, slice)) {
    init_block_value(&zero_block, 0);
    init_block_value(&input_block, 0);
    input_block.v[0] = pass;
    input_block.v[1] = lane;
    input_block.v[2] = slice;
    input_block.v[3] = ctx->memory_blocks;
    input_block.v[4] = ctx->passes;
    input_block.v[5] = ctx->type;
  }
  start_idx = 0;
  if ((pass == 0) && (slice == 0)) {
    start_idx = 2;
    if (data_indep_addressing(ctx, pass, slice))
      next_addresses(&address_block, &input_block, &zero_block);
  }
  curr_offset = lane * ctx->lane_length + slice * ctx->segment_length + start_idx;
  if ((curr_offset % ctx->lane_length) == 0)
    prev_offset = curr_offset + ctx->lane_length - 1;
  else
    prev_offset = curr_offset - 1;
  for (j = start_idx; j < ctx->segment_length; ++j, ++curr_offset, ++prev_offset) {
    if (curr_offset % ctx->lane_length == 1)
      prev_offset = curr_offset - 1;
    if (data_indep_addressing(ctx, pass, slice)) {
      if (j % 128 == 0)
        next_addresses(&address_block, &input_block, &zero_block);
      rnd = address_block.v[j % 128];
    } else {
      rnd = ctx->memory[prev_offset].v[0];
    }
    ref_lane = ((rnd >> 32)) % ctx->lanes;
    if ((pass == 0) && (slice == 0))
      ref_lane = lane;
    ref_index = index_alpha(ctx, pass, slice, j, rnd & 4294967295U, ref_lane == lane);
    ref_block = ctx->memory + ctx->lane_length * ref_lane + ref_index;
    curr_block = ctx->memory + curr_offset;
    if (ARGON2_VERSION_10 == ctx->version) {
      fill_block(ctx->memory + prev_offset, ref_block, curr_block, 0);
      continue;
    }
    fill_block(ctx->memory + prev_offset, ref_block, curr_block, pass == 0 ? 0 : 1);
  }
}

c_fn static uint32_t fill_segment_thr(void * thread_data) {
  ARGON2_THREAD_DATA * my_data;
  my_data = (ARGON2_THREAD_DATA *)thread_data;
  fill_segment(my_data->ctx, my_data->pos.pass, my_data->pos.lane, my_data->pos.slice);
  return 0;
}

c_fn static int fill_mem_blocks_mt(KDF_ARGON2 * ctx) {
  uint32_t r;
  uint32_t s;
  uint32_t l;
  uint32_t ll;
  void * * t;
  ARGON2_THREAD_DATA * t_data;
  t = CRYPTO_calloc(ctx->lanes, (sizeof(void *)), "providers/implementations/kdfs/argon2.c", 566);
  t_data = CRYPTO_calloc(ctx->lanes, (sizeof(ARGON2_THREAD_DATA)), "providers/implementations/kdfs/argon2.c", 567);
  if (t == ((void *)0) || t_data == ((void *)0))
    goto fail;
  for (r = 0; r < ctx->passes; ++r) {
    for (s = 0; s < 4U; ++s) {
      for (l = 0; l < ctx->lanes; ++l) {
        ARGON2_POS p;
        if (l >= ctx->threads) {
          void * thr = t[l - ctx->threads];
          if (ossl_crypto_thread_join(thr, ((void *)0)) == 0)
            goto fail;
          t[l - ctx->threads] = ((void *)0);
          if (ossl_crypto_thread_clean(thr) == 0)
            goto fail;
        }
        p.pass = r;
        p.lane = l;
        p.slice = (uint8_t)s;
        p.index = 0;
        t_data[l].ctx = ctx;
        memcpy(&(t_data[l].pos), &p, (sizeof(ARGON2_POS)));
        t[l] = ossl_crypto_thread_start(ctx->libctx, &fill_segment_thr, (void *)&t_data[l]);
        if (t[l] == ((void *)0)) {
          goto fail;
        }
      }
      for (l = ctx->lanes - ctx->threads; l < ctx->lanes; ++l) {
        void * thr = t[l];
        if (ossl_crypto_thread_join(thr, ((void *)0)) == 0)
          goto fail;
        t[l] = ((void *)0);
        if (ossl_crypto_thread_clean(thr) == 0)
          goto fail;
      }
    }
  }
  CRYPTO_free(t_data, "providers/implementations/kdfs/argon2.c", 609);
  CRYPTO_free(t, "providers/implementations/kdfs/argon2.c", 610);
  return 1;
  fail:
  if (t != ((void *)0)) {
    for (ll = 0; ll < ctx->lanes; ++ll) {
      if (t[ll] == ((void *)0))
        continue;
      if (ossl_crypto_thread_join(t[ll], ((void *)0)) != 0)
        (void)ossl_crypto_thread_clean(t[ll]);
      t[ll] = ((void *)0);
    }
  }
  CRYPTO_free(t_data, "providers/implementations/kdfs/argon2.c", 625);
  CRYPTO_free(t, "providers/implementations/kdfs/argon2.c", 626);
  return 0;
}

c_fn static int fill_mem_blocks_st(KDF_ARGON2 * ctx) {
  uint32_t r;
  uint32_t s;
  uint32_t l;
  for (r = 0; r < ctx->passes; ++r)
    for (s = 0; s < 4U; ++s)
      for (l = 0; l < ctx->lanes; ++l)
        fill_segment(ctx, r, l, s);
  return 1;
}

c_fn static inline int fill_memory_blocks(KDF_ARGON2 * ctx) {
  return ctx->threads == 1 ? fill_mem_blocks_st(ctx) : fill_mem_blocks_mt(ctx);
}

c_fn static void initial_hash(uint8_t * blockhash, KDF_ARGON2 * ctx) {
  EVP_MD_CTX * mdctx;
  uint8_t value[4];
  unsigned int tmp;
  uint32_t args[7];
  if (ctx == ((void *)0) || blockhash == ((void *)0))
    return;
  args[0] = ctx->lanes;
  args[1] = ctx->outlen;
  args[2] = ctx->m_cost;
  args[3] = ctx->t_cost;
  args[4] = ctx->version;
  args[5] = (uint32_t)ctx->type;
  args[6] = ctx->pwdlen;
  mdctx = EVP_MD_CTX_new();
  if (mdctx == ((void *)0) || EVP_DigestInit_ex(mdctx, ctx->md, ((void *)0)) != 1)
    goto fail;
  for (tmp = 0; tmp < (sizeof((args))) / (sizeof(uint32_t)); ++tmp) {
    store32((uint8_t *)&value, args[tmp]);
    if (EVP_DigestUpdate(mdctx, &value, (sizeof((value)))) != 1)
      goto fail;
  }
  if (ctx->pwd != ((void *)0)) {
    if (EVP_DigestUpdate(mdctx, ctx->pwd, ctx->pwdlen) != 1)
      goto fail;
    if (ctx->early_clean) {
      OPENSSL_cleanse(ctx->pwd, ctx->pwdlen);
      ctx->pwdlen = 0;
    }
  }
  store32((uint8_t *)&value, ctx->saltlen);
  if (EVP_DigestUpdate(mdctx, &value, (sizeof((value)))) != 1)
    goto fail;
  if (ctx->salt != ((void *)0))
    if (EVP_DigestUpdate(mdctx, ctx->salt, ctx->saltlen) != 1)
      goto fail;
  store32((uint8_t *)&value, ctx->secretlen);
  if (EVP_DigestUpdate(mdctx, &value, (sizeof((value)))) != 1)
    goto fail;
  if (ctx->secret != ((void *)0)) {
    if (EVP_DigestUpdate(mdctx, ctx->secret, ctx->secretlen) != 1)
      goto fail;
    if (ctx->early_clean) {
      OPENSSL_cleanse(ctx->secret, ctx->secretlen);
      ctx->secretlen = 0;
    }
  }
  store32((uint8_t *)&value, ctx->adlen);
  if (EVP_DigestUpdate(mdctx, &value, (sizeof((value)))) != 1)
    goto fail;
  if (ctx->ad != ((void *)0))
    if (EVP_DigestUpdate(mdctx, ctx->ad, ctx->adlen) != 1)
      goto fail;
  tmp = 64;
  if (EVP_DigestFinal_ex(mdctx, blockhash, &tmp) != 1)
    goto fail;
  fail:
  EVP_MD_CTX_free((mdctx));
}

c_fn static int initialize(KDF_ARGON2 * ctx) {
  uint8_t blockhash[72];
  if (ctx == ((void *)0))
    return 0;
  if (ctx->memory_blocks * (sizeof(BLOCK)) / (sizeof(BLOCK)) != ctx->memory_blocks)
    return 0;
  if (ctx->type != ARGON2_D)
    ctx->memory = CRYPTO_secure_calloc(ctx->memory_blocks, (sizeof(BLOCK)), "providers/implementations/kdfs/argon2.c", 738);
  else
    ctx->memory = CRYPTO_calloc(ctx->memory_blocks, (sizeof(BLOCK)), "providers/implementations/kdfs/argon2.c", 740);
  if (ctx->memory == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 743, __func__), ERR_set_error)(57, 235, "cannot allocate required memory");
    return 0;
  }
  initial_hash(blockhash, ctx);
  OPENSSL_cleanse(blockhash + 64, (64 + (2 * (sizeof(uint32_t)))) - 64);
  fill_first_blocks(blockhash, ctx);
  OPENSSL_cleanse(blockhash, (64 + (2 * (sizeof(uint32_t)))));
  return 1;
}

c_fn static void finalize(const KDF_ARGON2 * ctx, void * out) {
  BLOCK blockhash;
  uint8_t blockhash_bytes[1024];
  uint32_t last_block_in_lane;
  uint32_t l;
  if (ctx == ((void *)0))
    return;
  copy_block(&blockhash, ctx->memory + ctx->lane_length - 1);
  for (l = 1; l < ctx->lanes; ++l) {
    last_block_in_lane = l * ctx->lane_length + (ctx->lane_length - 1);
    xor_block(&blockhash, ctx->memory + last_block_in_lane);
  }
  store_block(blockhash_bytes, &blockhash);
  blake2b_long(ctx->md, ctx->mac, out, ctx->outlen, blockhash_bytes, 1024);
  OPENSSL_cleanse(blockhash.v, 1024);
  OPENSSL_cleanse(blockhash_bytes, 1024);
  if (ctx->type != ARGON2_D)
    CRYPTO_secure_clear_free(ctx->memory, ctx->memory_blocks * (sizeof(BLOCK)), "providers/implementations/kdfs/argon2.c", 784);
  else
    CRYPTO_clear_free(ctx->memory, ctx->memory_blocks * (sizeof(BLOCK)), "providers/implementations/kdfs/argon2.c", 787);
}

c_fn static int blake2b_mac(EVP_MAC * mac, void * out, size_t outlen, const void * in, size_t inlen, const void * key, size_t keylen) {
  int ret = 0;
  size_t par_n = 0;
  size_t out_written;
  EVP_MAC_CTX * ctx = ((void *)0);
  OSSL_PARAM par[3];
  if ((ctx = EVP_MAC_CTX_new(mac)) == ((void *)0))
    goto fail;
  par[par_n++] = OSSL_PARAM_construct_octet_string(OSSL_MAC_PARAM_key, (void *)key, keylen);
  par[par_n++] = OSSL_PARAM_construct_size_t(OSSL_MAC_PARAM_size, &outlen);
  par[par_n++] = OSSL_PARAM_construct_end();
  ret = EVP_MAC_CTX_set_params(ctx, par) == 1 && EVP_MAC_init(ctx, ((void *)0), 0, ((void *)0)) == 1 && EVP_MAC_update(ctx, in, inlen) == 1 && EVP_MAC_final(ctx, out, (size_t *)&out_written, outlen) == 1;
  fail:
  EVP_MAC_CTX_free(ctx);
  return ret;
}

c_fn static int blake2b_md(EVP_MD * md, void * out, size_t outlen, const void * in, size_t inlen) {
  int ret = 0;
  EVP_MD_CTX * ctx = ((void *)0);
  OSSL_PARAM par[2];
  if ((ctx = EVP_MD_CTX_new()) == ((void *)0))
    return 0;
  par[0] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_size, &outlen);
  par[1] = OSSL_PARAM_construct_end();
  ret = EVP_DigestInit_ex2(ctx, md, par) == 1 && EVP_DigestUpdate(ctx, in, inlen) == 1 && EVP_DigestFinal_ex(ctx, out, ((void *)0)) == 1;
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_fn static int blake2b(EVP_MD * md, EVP_MAC * mac, void * out, size_t outlen, const void * in, size_t inlen, const void * key, size_t keylen) {
  if (out == ((void *)0) || outlen == 0)
    return 0;
  if (key == ((void *)0) || keylen == 0)
    return blake2b_md(md, out, outlen, in, inlen);
  return blake2b_mac(mac, out, outlen, in, inlen, key, keylen);
}

c_fn static int blake2b_long(EVP_MD * md, EVP_MAC * mac, unsigned char * out, size_t outlen, const void * in, size_t inlen) {
  int ret = 0;
  EVP_MD_CTX * ctx = ((void *)0);
  uint32_t outlen_curr;
  uint8_t outbuf[64];
  uint8_t inbuf[64];
  uint8_t outlen_bytes[4] = { 0 };
  OSSL_PARAM par[2];
  size_t outlen_md;
  if (out == ((void *)0) || outlen == 0)
    return 0;
  store32(outlen_bytes, (uint32_t)outlen);
  if ((ctx = EVP_MD_CTX_new()) == ((void *)0))
    return 0;
  outlen_md = (outlen <= 64) ? outlen : 64;
  par[0] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_size, &outlen_md);
  par[1] = OSSL_PARAM_construct_end();
  ret = EVP_DigestInit_ex2(ctx, md, par) == 1 && EVP_DigestUpdate(ctx, outlen_bytes, (sizeof((outlen_bytes)))) == 1 && EVP_DigestUpdate(ctx, in, inlen) == 1 && EVP_DigestFinal_ex(ctx, (outlen > 64) ? outbuf : out, ((void *)0)) == 1;
  if (ret == 0)
    goto fail;
  if (outlen > 64) {
    memcpy(out, outbuf, 64 / 2);
    out += 64 / 2;
    outlen_curr = (uint32_t)outlen - 64 / 2;
    while (outlen_curr > 64) {
      memcpy(inbuf, outbuf, 64);
      if (blake2b(md, mac, outbuf, 64, inbuf, 64, ((void *)0), 0) != 1)
        goto fail;
      memcpy(out, outbuf, 64 / 2);
      out += 64 / 2;
      outlen_curr -= 64 / 2;
    }
    memcpy(inbuf, outbuf, 64);
    if (blake2b(md, mac, outbuf, outlen_curr, inbuf, 64, ((void *)0), 0) != 1)
      goto fail;
    memcpy(out, outbuf, outlen_curr);
  }
  ret = 1;
  fail:
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_fn static void kdf_argon2_init(KDF_ARGON2 * c, ARGON2_TYPE type) {
  OSSL_LIB_CTX * libctx;
  libctx = c->libctx;
  memset(c, 0, (sizeof((*c))));
  c->libctx = libctx;
  c->outlen = 64U;
  c->t_cost = 3U;
  c->m_cost = (2 * 4U);
  c->lanes = 1U;
  c->threads = 1U;
  c->version = ARGON2_VERSION_NUMBER;
  c->type = type;
}

c_fn static void * kdf_argon2d_new(void * provctx) {
  KDF_ARGON2 * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/argon2.c", 938);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 940, __func__), ERR_set_error)((57), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  kdf_argon2_init(ctx, ARGON2_D);
  return ctx;
}

c_fn static void * kdf_argon2i_new(void * provctx) {
  KDF_ARGON2 * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/argon2.c", 957);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 959, __func__), ERR_set_error)((57), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  kdf_argon2_init(ctx, ARGON2_I);
  return ctx;
}

c_fn static void * kdf_argon2id_new(void * provctx) {
  KDF_ARGON2 * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/argon2.c", 976);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 978, __func__), ERR_set_error)((57), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  kdf_argon2_init(ctx, ARGON2_ID);
  return ctx;
}

c_fn static void kdf_argon2_free(void * vctx) {
  KDF_ARGON2 * ctx = (KDF_ARGON2 *)vctx;
  if (ctx == ((void *)0))
    return;
  if (ctx->pwd != ((void *)0))
    CRYPTO_clear_free(ctx->pwd, ctx->pwdlen, "providers/implementations/kdfs/argon2.c", 996);
  if (ctx->salt != ((void *)0))
    CRYPTO_clear_free(ctx->salt, ctx->saltlen, "providers/implementations/kdfs/argon2.c", 999);
  if (ctx->secret != ((void *)0))
    CRYPTO_clear_free(ctx->secret, ctx->secretlen, "providers/implementations/kdfs/argon2.c", 1002);
  if (ctx->ad != ((void *)0))
    CRYPTO_clear_free(ctx->ad, ctx->adlen, "providers/implementations/kdfs/argon2.c", 1005);
  EVP_MD_free(ctx->md);
  EVP_MAC_free(ctx->mac);
  CRYPTO_free(ctx->propq, "providers/implementations/kdfs/argon2.c", 1010);
  memset(ctx, 0, (sizeof((*ctx))));
  CRYPTO_free(ctx, "providers/implementations/kdfs/argon2.c", 1014);
}

c_fn static int kdf_argon2_derive(void * vctx, unsigned char * out, size_t outlen, const OSSL_PARAM * params) {
  KDF_ARGON2 * ctx;
  uint32_t memory_blocks;
  uint32_t segment_length;
  OSSL_PARAM * size_param;
  ctx = (KDF_ARGON2 *)vctx;
  if (!ossl_prov_is_running() || !argon2_set_ctx_params(vctx, params, &size_param))
    return 0;
  if (ctx->mac == ((void *)0))
    ctx->mac = EVP_MAC_fetch(ctx->libctx, "blake2bmac", ctx->propq);
  if (ctx->mac == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1033, __func__), ERR_set_error)(57, 150, "cannot fetch blake2bmac");
    return 0;
  }
  if (ctx->md == ((void *)0))
    ctx->md = EVP_MD_fetch(ctx->libctx, "blake2b512", ctx->propq);
  if (ctx->md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1041, __func__), ERR_set_error)(57, 129, "cannot fetch blake2b512");
    return 0;
  }
  if (ctx->salt == ((void *)0) || ctx->saltlen == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1047, __func__), ERR_set_error)((57), (131), ((void *)0));
    return 0;
  }
  if (outlen != ctx->outlen) {
    if (size_param != ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1054, __func__), ERR_set_error)((57), (106), ((void *)0));
      return 0;
    }
    if (!kdf_argon2_ctx_set_out_length(ctx, (uint32_t)outlen))
      return 0;
  }
  switch (ctx->type) {
  case ARGON2_D:
  case ARGON2_I:
  case ARGON2_ID:
    break;
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1067, __func__), ERR_set_error)(57, 125, "invalid Argon2 type");
  return 0;
  }
  if (ctx->threads > 1) {
    if (ctx->threads > ossl_get_avail_threads(ctx->libctx)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1079, __func__), ERR_set_error)(57, 234, "requested %u threads, available: %u", ctx->threads, ossl_get_avail_threads(ctx->libctx));
      return 0;
    }
    if (ctx->threads > ctx->lanes) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1086, __func__), ERR_set_error)(57, 234, "requested more threads (%u) than lanes (%u)", ctx->threads, ctx->lanes);
      return 0;
    }
  }
  if (ctx->m_cost < 8 * ctx->lanes) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1094, __func__), ERR_set_error)(57, 235, "m_cost must be greater or equal than 8 times the number of lanes");
    return 0;
  }
  memory_blocks = ctx->m_cost;
  if (memory_blocks < 2 * 4U * ctx->lanes)
    memory_blocks = 2 * 4U * ctx->lanes;
  segment_length = memory_blocks / (ctx->lanes * 4U);
  memory_blocks = segment_length * (ctx->lanes * 4U);
  ctx->memory = ((void *)0);
  ctx->memory_blocks = memory_blocks;
  ctx->segment_length = segment_length;
  ctx->passes = ctx->t_cost;
  ctx->lane_length = segment_length * 4U;
  if (initialize(ctx) != 1)
    return 0;
  if (fill_memory_blocks(ctx) != 1) {
    if (ctx->type != ARGON2_D)
      CRYPTO_secure_clear_free(ctx->memory, ctx->memory_blocks * (sizeof(BLOCK)), "providers/implementations/kdfs/argon2.c", 1119);
    else
      CRYPTO_clear_free(ctx->memory, ctx->memory_blocks * (sizeof(BLOCK)), "providers/implementations/kdfs/argon2.c", 1122);
    return 0;
  }
  finalize(ctx, out);
  return 1;
}

c_fn static void kdf_argon2_reset(void * vctx) {
  OSSL_LIB_CTX * libctx;
  KDF_ARGON2 * ctx;
  ARGON2_TYPE type;
  ctx = (KDF_ARGON2 *)vctx;
  type = ctx->type;
  libctx = ctx->libctx;
  EVP_MD_free(ctx->md);
  EVP_MAC_free(ctx->mac);
  CRYPTO_free(ctx->propq, "providers/implementations/kdfs/argon2.c", 1144);
  if (ctx->pwd != ((void *)0))
    CRYPTO_clear_free(ctx->pwd, ctx->pwdlen, "providers/implementations/kdfs/argon2.c", 1147);
  if (ctx->salt != ((void *)0))
    CRYPTO_clear_free(ctx->salt, ctx->saltlen, "providers/implementations/kdfs/argon2.c", 1150);
  if (ctx->secret != ((void *)0))
    CRYPTO_clear_free(ctx->secret, ctx->secretlen, "providers/implementations/kdfs/argon2.c", 1153);
  if (ctx->ad != ((void *)0))
    CRYPTO_clear_free(ctx->ad, ctx->adlen, "providers/implementations/kdfs/argon2.c", 1156);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->libctx = libctx;
  kdf_argon2_init(ctx, type);
}

c_fn static int kdf_argon2_ctx_set_threads(KDF_ARGON2 * ctx, uint32_t threads) {
  if (threads < 1U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1166, __func__), ERR_set_error)(57, 234, "min threads: %u", 1U);
    return 0;
  }
  if (threads > 16777215U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1172, __func__), ERR_set_error)(57, 234, "max threads: %u", 16777215U);
    return 0;
  }
  ctx->threads = threads;
  return 1;
}

c_fn static int kdf_argon2_ctx_set_lanes(KDF_ARGON2 * ctx, uint32_t lanes) {
  if (lanes > 16777215U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1184, __func__), ERR_set_error)(57, 104, "max lanes: %u", 16777215U);
    return 0;
  }
  if (lanes < 1U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1190, __func__), ERR_set_error)(57, 104, "min lanes: %u", 1U);
    return 0;
  }
  ctx->lanes = lanes;
  return 1;
}

c_fn static int kdf_argon2_ctx_set_t_cost(KDF_ARGON2 * ctx, uint32_t t_cost) {
  if (t_cost < 1U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1204, __func__), ERR_set_error)(57, 123, "min: %u", 1U);
    return 0;
  }
  ctx->t_cost = t_cost;
  return 1;
}

c_fn static int kdf_argon2_ctx_set_m_cost(KDF_ARGON2 * ctx, uint32_t m_cost) {
  if (m_cost < (2 * 4U)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1218, __func__), ERR_set_error)(57, 235, "min: %u", (2 * 4U));
    return 0;
  }
  ctx->m_cost = m_cost;
  return 1;
}

c_fn static int kdf_argon2_ctx_set_out_length(KDF_ARGON2 * ctx, uint32_t outlen) {
  if (outlen < 4U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1236, __func__), ERR_set_error)(57, 217, "min: %u", 4U);
    return 0;
  }
  ctx->outlen = outlen;
  return 1;
}

c_fn static int kdf_argon2_ctx_set_secret(KDF_ARGON2 * ctx, const OSSL_PARAM * p) {
  size_t buflen;
  if (p->data == ((void *)0))
    return 0;
  if (ctx->secret != ((void *)0)) {
    CRYPTO_clear_free(ctx->secret, ctx->secretlen, "providers/implementations/kdfs/argon2.c", 1253);
    ctx->secret = ((void *)0);
    ctx->secretlen = 0U;
  }
  if (!OSSL_PARAM_get_octet_string(p, (void * *)&ctx->secret, 0, &buflen))
    return 0;
  if (buflen > 4294967295U) {
    CRYPTO_free(ctx->secret, "providers/implementations/kdfs/argon2.c", 1262);
    ctx->secret = ((void *)0);
    ctx->secretlen = 0U;
    return 0;
  }
  ctx->secretlen = (uint32_t)buflen;
  return 1;
}

c_fn static int kdf_argon2_ctx_set_pwd(KDF_ARGON2 * ctx, const OSSL_PARAM * p) {
  size_t buflen;
  if (p->data == ((void *)0))
    return 0;
  if (ctx->pwd != ((void *)0)) {
    CRYPTO_clear_free(ctx->pwd, ctx->pwdlen, "providers/implementations/kdfs/argon2.c", 1280);
    ctx->pwd = ((void *)0);
    ctx->pwdlen = 0U;
  }
  if (!OSSL_PARAM_get_octet_string(p, (void * *)&ctx->pwd, 0, &buflen))
    return 0;
  if (buflen > 4294967295U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1289, __func__), ERR_set_error)(57, 112, "max: %u", 4294967295U);
    goto fail;
  }
  ctx->pwdlen = (uint32_t)buflen;
  return 1;
  fail:
  CRYPTO_free(ctx->pwd, "providers/implementations/kdfs/argon2.c", 1298);
  ctx->pwd = ((void *)0);
  ctx->pwdlen = 0U;
  return 0;
}

c_fn static int kdf_argon2_ctx_set_salt(KDF_ARGON2 * ctx, const OSSL_PARAM * p) {
  size_t buflen;
  if (p->data == ((void *)0))
    return 0;
  if (ctx->salt != ((void *)0)) {
    CRYPTO_clear_free(ctx->salt, ctx->saltlen, "providers/implementations/kdfs/argon2.c", 1312);
    ctx->salt = ((void *)0);
    ctx->saltlen = 0U;
  }
  if (!OSSL_PARAM_get_octet_string(p, (void * *)&ctx->salt, 0, &buflen))
    return 0;
  if (buflen < 8U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1321, __func__), ERR_set_error)(57, 112, "min: %u", 8U);
    goto fail;
  }
  if (buflen > 4294967295U) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1327, __func__), ERR_set_error)(57, 112, "max: %u", 4294967295U);
    goto fail;
  }
  ctx->saltlen = (uint32_t)buflen;
  return 1;
  fail:
  CRYPTO_free(ctx->salt, "providers/implementations/kdfs/argon2.c", 1336);
  ctx->salt = ((void *)0);
  ctx->saltlen = 0U;
  return 0;
}

c_fn static int kdf_argon2_ctx_set_ad(KDF_ARGON2 * ctx, const OSSL_PARAM * p) {
  size_t buflen;
  if (p->data == ((void *)0))
    return 0;
  if (ctx->ad != ((void *)0)) {
    CRYPTO_clear_free(ctx->ad, ctx->adlen, "providers/implementations/kdfs/argon2.c", 1350);
    ctx->ad = ((void *)0);
    ctx->adlen = 0U;
  }
  if (!OSSL_PARAM_get_octet_string(p, (void * *)&ctx->ad, 0, &buflen))
    return 0;
  if (buflen > 4294967295U) {
    CRYPTO_free(ctx->ad, "providers/implementations/kdfs/argon2.c", 1359);
    ctx->ad = ((void *)0);
    ctx->adlen = 0U;
    return 0;
  }
  ctx->adlen = (uint32_t)buflen;
  return 1;
}

c_fn static void kdf_argon2_ctx_set_flag_early_clean(KDF_ARGON2 * ctx, uint32_t f) {
  ctx->early_clean = !!(f);
}

c_fn static int kdf_argon2_ctx_set_version(KDF_ARGON2 * ctx, uint32_t version) {
  switch (version) {
  case ARGON2_VERSION_10:
  case ARGON2_VERSION_13:
    ctx->version = version;
  return 1;
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/argon2.c", 1382, __func__), ERR_set_error)(57, 125, "invalid Argon2 version");
  return 0;
  }
}

c_fn static int set_property_query(KDF_ARGON2 * ctx, const char * propq) {
  CRYPTO_free(ctx->propq, "providers/implementations/kdfs/argon2.c", 1390);
  ctx->propq = ((void *)0);
  if (propq != ((void *)0)) {
    ctx->propq = CRYPTO_strdup(propq, "providers/implementations/kdfs/argon2.c", 1393);
    if (ctx->propq == ((void *)0))
      return 0;
  }
  EVP_MD_free(ctx->md);
  ctx->md = ((void *)0);
  EVP_MAC_free(ctx->mac);
  ctx->mac = ((void *)0);
  return 1;
}

c_fn static int argon2_set_ctx_params(KDF_ARGON2 * ctx, const OSSL_PARAM * params, OSSL_PARAM * * size_param_ptr) {
  struct argon2_set_ctx_params_st p;
  uint32_t u32_value;
  if (ctx == ((void *)0) || !argon2_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.pw != ((void *)0) && !kdf_argon2_ctx_set_pwd(ctx, p.pw))
    return 0;
  if (p.salt != ((void *)0) && !kdf_argon2_ctx_set_salt(ctx, p.salt))
    return 0;
  if (p.secret != ((void *)0) && !kdf_argon2_ctx_set_secret(ctx, p.secret))
    return 0;
  if (p.ad != ((void *)0) && !kdf_argon2_ctx_set_ad(ctx, p.ad))
    return 0;
  if ((*size_param_ptr = p.size) != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.size, &u32_value))
      return 0;
    if (!kdf_argon2_ctx_set_out_length(ctx, u32_value))
      return 0;
  }
  if (p.iter != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.iter, &u32_value))
      return 0;
    if (!kdf_argon2_ctx_set_t_cost(ctx, u32_value))
      return 0;
  }
  if (p.thrds != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.thrds, &u32_value))
      return 0;
    if (!kdf_argon2_ctx_set_threads(ctx, u32_value))
      return 0;
  }
  if (p.lanes != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.lanes, &u32_value))
      return 0;
    if (!kdf_argon2_ctx_set_lanes(ctx, u32_value))
      return 0;
  }
  if (p.mem != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.mem, &u32_value))
      return 0;
    if (!kdf_argon2_ctx_set_m_cost(ctx, u32_value))
      return 0;
  }
  if (p.eclean != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.eclean, &u32_value))
      return 0;
    kdf_argon2_ctx_set_flag_early_clean(ctx, u32_value);
  }
  if (p.vers != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.vers, &u32_value))
      return 0;
    if (!kdf_argon2_ctx_set_version(ctx, u32_value))
      return 0;
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4 || !set_property_query(ctx, p.propq->data))
      return 0;
  }
  return 1;
}

c_fn static int kdf_argon2_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  KDF_ARGON2 * ctx = (KDF_ARGON2 *)vctx;
  OSSL_PARAM * size_param;
  return argon2_set_ctx_params(ctx, params, &size_param);
}

c_fn static const OSSL_PARAM * kdf_argon2_settable_ctx_params(void * ctx, void * p_ctx) {
  return argon2_set_ctx_params_list;
}

c_fn static int kdf_argon2_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct argon2_get_ctx_params_st p;
  KDF_ARGON2 * ctx = (KDF_ARGON2 *)vctx;
  if (ctx == ((void *)0) || !argon2_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, (18446744073709551615UL)))
    return 0;
  return -2;
}

c_fn static const OSSL_PARAM * kdf_argon2_gettable_ctx_params(void * ctx, void * p_ctx) {
  return argon2_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_argon2i_functions[9] = {
  { 1, (void (*)(void))kdf_argon2i_new }, { 3, (void (*)(void))kdf_argon2_free }, { 4, (void (*)(void))kdf_argon2_reset }, { 5, (void (*)(void))kdf_argon2_derive }, { 8, (void (*)(void))kdf_argon2_settable_ctx_params }, { 11, (void (*)(void))kdf_argon2_set_ctx_params }, { 7, (void (*)(void))kdf_argon2_gettable_ctx_params }, { 10, (void (*)(void))kdf_argon2_get_ctx_params },
  { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_kdf_argon2d_functions[9] = {
  { 1, (void (*)(void))kdf_argon2d_new }, { 3, (void (*)(void))kdf_argon2_free }, { 4, (void (*)(void))kdf_argon2_reset }, { 5, (void (*)(void))kdf_argon2_derive }, { 8, (void (*)(void))kdf_argon2_settable_ctx_params }, { 11, (void (*)(void))kdf_argon2_set_ctx_params }, { 7, (void (*)(void))kdf_argon2_gettable_ctx_params }, { 10, (void (*)(void))kdf_argon2_get_ctx_params },
  { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_kdf_argon2id_functions[9] = {
  { 1, (void (*)(void))kdf_argon2id_new }, { 3, (void (*)(void))kdf_argon2_free }, { 4, (void (*)(void))kdf_argon2_reset }, { 5, (void (*)(void))kdf_argon2_derive }, { 8, (void (*)(void))kdf_argon2_settable_ctx_params }, { 11, (void (*)(void))kdf_argon2_set_ctx_params }, { 7, (void (*)(void))kdf_argon2_gettable_ctx_params }, { 10, (void (*)(void))kdf_argon2_get_ctx_params },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Argon2
