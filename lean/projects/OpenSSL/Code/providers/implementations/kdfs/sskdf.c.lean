import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.Sskdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/sskdf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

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

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_DigestInit(EVP_MD_CTX * ctx, const EVP_MD * type);

c_proto int EVP_MAC_is_a(const EVP_MAC * mac, const char * name);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_dup(const EVP_MAC_CTX * src);

c_proto EVP_MAC * EVP_MAC_CTX_get0_mac(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_CTX_set_params(EVP_MAC_CTX * ctx, const OSSL_PARAM * params);

c_proto size_t EVP_MAC_CTX_get_mac_size(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_info;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_mac;

c_global extern const char *const OSSL_KDF_PARAM_mac_size;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_global extern const char *const OSSL_KDF_PARAM_secret;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_MAC_PARAM_custom;

c_global extern const char *const OSSL_MAC_PARAM_size;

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

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto int ossl_prov_digest_copy(PROV_DIGEST * dst, const PROV_DIGEST * src);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_proto int ossl_prov_macctx_load(EVP_MAC_CTX * * macctx, const OSSL_PARAM * pmac, const OSSL_PARAM * pcipher, const OSSL_PARAM * pdigest, const OSSL_PARAM * propq, const char * macname, const char * ciphername, const char * mdname, OSSL_LIB_CTX * libctx);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_proto int ossl_param_get1_octet_string_from_param(const OSSL_PARAM * p, unsigned char * * out, size_t * out_len);

c_proto int ossl_param_get1_concat_octet_string(size_t n, OSSL_PARAM * * params, unsigned char * * out, size_t * out_len);

c_typedef struct {
  void * provctx;
  EVP_MAC_CTX * macctx;
  PROV_DIGEST digest;
  unsigned char * secret;
  size_t secret_len;
  unsigned char * info;
  size_t info_len;
  unsigned char * salt;
  size_t salt_len;
  size_t out_len;
  int is_kmac;
} KDF_SSKDF;

c_struct sskdf_all_set_ctx_params_st {
  OSSL_PARAM * secret;
  OSSL_PARAM * propq;
  OSSL_PARAM * digest;
  OSSL_PARAM * mac;
  OSSL_PARAM * salt;
  OSSL_PARAM * size;
  OSSL_PARAM * info[5];
  int num_info;
};

c_proto static void * sskdf_common_new(void * arg0);

c_proto static void * sskdf_new(void * arg0);

c_proto static void * x963_new(void * arg0);

c_proto static void * sskdf_dup(void * arg0);

c_proto static void sskdf_free(void * arg0);

c_proto static void sskdf_reset(void * arg0);

c_global static const unsigned char kmac_custom_str[3] = { 75, 68, 70 };

c_proto static int sskdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * sskdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int sskdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sskdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int sskdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sskdf_set_ctx_params_list[9] = {
  { (("secret")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("info")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mac")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("salt")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("maclen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int sskdf_set_ctx_params_decoder(const OSSL_PARAM * p, struct sskdf_all_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_info ? 2252 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_mac ? 1284 : s == OSSL_KDF_PARAM_mac_size ? 3858 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_salt ? 4032 : s == OSSL_KDF_PARAM_secret ? 3872 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 2252:
          goto ossl_kdf_param_info;
        case 1142:
          goto ossl_kdf_param_key;
        case 1284:
          goto ossl_kdf_param_mac;
        case 3858:
          goto ossl_kdf_param_mac_size;
        case 1599:
          goto ossl_kdf_param_properties;
        case 4032:
          goto ossl_kdf_param_salt;
        case 3872:
          goto ossl_kdf_param_secret;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sskdf.inc", 107, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nfo", s + 1) == 0), 1)) {
          ossl_kdf_param_info:
          if (__builtin_expect(!!(r->num_info >= 5), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sskdf.inc", 119, __func__), ERR_set_error)(57, 126, "param %s present >%d times", s, 5);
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
              if (__builtin_expect(!!(r->secret != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sskdf.inc", 156, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->secret = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'a':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'l':
              if (__builtin_expect(!!(strcmp("en", s + 4) == 0), 1)) {
                ossl_kdf_param_mac_size:
                if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sskdf.inc", 182, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->size = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_kdf_param_mac:
              if (__builtin_expect(!!(r->mac != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sskdf.inc", 193, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->mac = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sskdf.inc", 207, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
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
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sskdf.inc", 223, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->salt = (OSSL_PARAM *)p;
          }
        break;
        case 'e':
          if (__builtin_expect(!!(strcmp("cret", s + 2) == 0), 1)) {
            ossl_kdf_param_secret:
            if (__builtin_expect(!!(r->secret != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sskdf.inc", 235, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->secret = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sskdf_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sskdf_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int sskdf_get_ctx_params_decoder(const OSSL_PARAM * p, struct sskdf_get_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/sskdf.inc", 315, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static int x963kdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * x963kdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int x963kdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * x963kdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int x963kdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM x963kdf_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct x963kdf_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int x963kdf_get_ctx_params_decoder(const OSSL_PARAM * p, struct x963kdf_get_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x963kdf.inc", 86, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM x963kdf_set_ctx_params_list[6] = { { (("secret")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("info")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int x963kdf_set_ctx_params_decoder(const OSSL_PARAM * p, struct sskdf_all_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_info ? 2252 : s == OSSL_KDF_PARAM_key ? 1142 : s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_KDF_PARAM_secret ? 3872 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 2252:
          goto ossl_kdf_param_info;
        case 1142:
          goto ossl_kdf_param_key;
        case 1599:
          goto ossl_kdf_param_properties;
        case 3872:
          goto ossl_kdf_param_secret;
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
                    break;
                  case '\x00':
                    ossl_kdf_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x963kdf.inc", 221, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
      case 'i':
        if (__builtin_expect(!!(strcmp("nfo", s + 1) == 0), 1)) {
          ossl_kdf_param_info:
          if (__builtin_expect(!!(r->num_info >= 5), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x963kdf.inc", 238, __func__), ERR_set_error)(57, 126, "param %s present >%d times", s, 5);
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
              if (__builtin_expect(!!(r->secret != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x963kdf.inc", 275, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->secret = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x963kdf.inc", 289, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ecret", s + 1) == 0), 1)) {
          ossl_kdf_param_secret:
          if (__builtin_expect(!!(r->secret != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/x963kdf.inc", 301, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->secret = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_fn static int SSKDF_hash_kdm(const EVP_MD * kdf_md, const unsigned char * z, size_t z_len, const unsigned char * info, size_t info_len, unsigned int append_ctr, unsigned char * derived_key, size_t derived_key_len) {
  int ret = 0;
  int hlen;
  size_t counter;
  size_t out_len;
  size_t len = derived_key_len;
  unsigned char c[4];
  unsigned char mac[64];
  unsigned char * out = derived_key;
  EVP_MD_CTX * ctx = ((void *)0);
  EVP_MD_CTX * ctx_init = ((void *)0);
  if (z_len > (1 << 30) || info_len > (1 << 30) || derived_key_len > (1 << 30) || derived_key_len == 0)
    return 0;
  hlen = EVP_MD_get_size(kdf_md);
  if (hlen <= 0)
    return 0;
  out_len = (size_t)hlen;
  ctx = EVP_MD_CTX_new();
  ctx_init = EVP_MD_CTX_new();
  if (ctx == ((void *)0) || ctx_init == ((void *)0))
    goto end;
  if (!EVP_DigestInit(ctx_init, kdf_md))
    goto end;
  for (counter = 1; ; counter++) {
    c[0] = (unsigned char)((counter >> 24) & 255);
    c[1] = (unsigned char)((counter >> 16) & 255);
    c[2] = (unsigned char)((counter >> 8) & 255);
    c[3] = (unsigned char)(counter & 255);
    if (!(EVP_MD_CTX_copy_ex(ctx, ctx_init) && (append_ctr || EVP_DigestUpdate(ctx, c, (sizeof((c))))) && EVP_DigestUpdate(ctx, z, z_len) && (!append_ctr || EVP_DigestUpdate(ctx, c, (sizeof((c))))) && EVP_DigestUpdate(ctx, info, info_len)))
      goto end;
    if (len >= out_len) {
      if (!EVP_DigestFinal_ex(ctx, out, ((void *)0)))
        goto end;
      out += out_len;
      len -= out_len;
      if (len == 0)
        break;
    } else {
      if (!EVP_DigestFinal_ex(ctx, mac, ((void *)0)))
        goto end;
      memcpy(out, mac, len);
      break;
    }
  }
  ret = 1;
  end:
  EVP_MD_CTX_free((ctx));
  EVP_MD_CTX_free((ctx_init));
  OPENSSL_cleanse(mac, (sizeof((mac))));
  return ret;
}

c_fn static int kmac_init(EVP_MAC_CTX * ctx, const unsigned char * custom, size_t custom_len, size_t kmac_out_len, size_t derived_key_len, unsigned char * * out) {
  OSSL_PARAM params[2];
  if (custom == ((void *)0))
    return 1;
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_MAC_PARAM_custom, (void *)custom, custom_len);
  params[1] = OSSL_PARAM_construct_end();
  if (!EVP_MAC_CTX_set_params(ctx, params))
    return 0;
  if (kmac_out_len == 0)
    kmac_out_len = derived_key_len;
  else
    if (!(kmac_out_len == derived_key_len || kmac_out_len == 20 || kmac_out_len == 28 || kmac_out_len == 32 || kmac_out_len == 48 || kmac_out_len == 64))
      return 0;
  params[0] = OSSL_PARAM_construct_size_t(OSSL_MAC_PARAM_size, &kmac_out_len);
  if (EVP_MAC_CTX_set_params(ctx, params) <= 0)
    return 0;
  if (kmac_out_len > 64) {
    *out = CRYPTO_zalloc(kmac_out_len, "providers/implementations/kdfs/sskdf.c", 239);
    if (*out == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static int SSKDF_mac_kdm(EVP_MAC_CTX * ctx_init, const unsigned char * kmac_custom, size_t kmac_custom_len, size_t kmac_out_len, const unsigned char * salt, size_t salt_len, const unsigned char * z, size_t z_len, const unsigned char * info, size_t info_len, unsigned char * derived_key, size_t derived_key_len) {
  int ret = 0;
  size_t counter;
  size_t out_len;
  size_t len;
  unsigned char c[4];
  unsigned char mac_buf[64];
  unsigned char * out = derived_key;
  EVP_MAC_CTX * ctx = ((void *)0);
  unsigned char * mac = mac_buf;
  unsigned char * kmac_buffer = ((void *)0);
  if (z_len > (1 << 30) || info_len > (1 << 30) || derived_key_len > (1 << 30) || derived_key_len == 0)
    return 0;
  if (!kmac_init(ctx_init, kmac_custom, kmac_custom_len, kmac_out_len, derived_key_len, &kmac_buffer))
    goto end;
  if (kmac_buffer != ((void *)0))
    mac = kmac_buffer;
  if (!EVP_MAC_init(ctx_init, salt, salt_len, ((void *)0)))
    goto end;
  out_len = EVP_MAC_CTX_get_mac_size(ctx_init);
  if (out_len <= 0 || (mac == mac_buf && out_len > (sizeof((mac_buf)))))
    goto end;
  len = derived_key_len;
  for (counter = 1; ; counter++) {
    c[0] = (unsigned char)((counter >> 24) & 255);
    c[1] = (unsigned char)((counter >> 16) & 255);
    c[2] = (unsigned char)((counter >> 8) & 255);
    c[3] = (unsigned char)(counter & 255);
    ctx = EVP_MAC_CTX_dup(ctx_init);
    if (!(ctx != ((void *)0) && EVP_MAC_update(ctx, c, (sizeof((c)))) && EVP_MAC_update(ctx, z, z_len) && EVP_MAC_update(ctx, info, info_len)))
      goto end;
    if (len >= out_len) {
      if (!EVP_MAC_final(ctx, out, ((void *)0), len))
        goto end;
      out += out_len;
      len -= out_len;
      if (len == 0)
        break;
    } else {
      if (!EVP_MAC_final(ctx, mac, ((void *)0), out_len))
        goto end;
      memcpy(out, mac, len);
      break;
    }
    EVP_MAC_CTX_free(ctx);
    ctx = ((void *)0);
  }
  ret = 1;
  end:
  if (kmac_buffer != ((void *)0))
    CRYPTO_clear_free(kmac_buffer, kmac_out_len, "providers/implementations/kdfs/sskdf.c", 318);
  else
    OPENSSL_cleanse(mac_buf, (sizeof((mac_buf))));
  EVP_MAC_CTX_free(ctx);
  return ret;
}

c_fn static void * sskdf_common_new(void * provctx) {
  KDF_SSKDF * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/sskdf.c", 334)) != ((void *)0)) {
    ctx->provctx = provctx;
  }
  return ctx;
}

c_fn static void * sskdf_new(void * provctx) {
  return sskdf_common_new(provctx);
}

c_fn static void * x963_new(void * provctx) {
  return sskdf_common_new(provctx);
}

c_fn static void sskdf_reset(void * vctx) {
  KDF_SSKDF * ctx = (KDF_SSKDF *)vctx;
  void * provctx = ctx->provctx;
  EVP_MAC_CTX_free(ctx->macctx);
  ossl_prov_digest_reset(&ctx->digest);
  CRYPTO_clear_free(ctx->secret, ctx->secret_len, "providers/implementations/kdfs/sskdf.c", 374);
  CRYPTO_clear_free(ctx->info, ctx->info_len, "providers/implementations/kdfs/sskdf.c", 375);
  CRYPTO_clear_free(ctx->salt, ctx->salt_len, "providers/implementations/kdfs/sskdf.c", 376);
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->provctx = provctx;
}

c_fn static void sskdf_free(void * vctx) {
  KDF_SSKDF * ctx = (KDF_SSKDF *)vctx;
  if (ctx != ((void *)0)) {
    sskdf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/sskdf.c", 387);
  }
}

c_fn static void * sskdf_dup(void * vctx) {
  const KDF_SSKDF * src = (const KDF_SSKDF *)vctx;
  KDF_SSKDF * dest;
  dest = sskdf_common_new(src->provctx);
  if (dest != ((void *)0)) {
    if (src->macctx != ((void *)0)) {
      dest->macctx = EVP_MAC_CTX_dup(src->macctx);
      if (dest->macctx == ((void *)0))
        goto err;
    }
    if (!ossl_prov_memdup(src->info, src->info_len, &dest->info, &dest->info_len) || !ossl_prov_memdup(src->salt, src->salt_len, &dest->salt, &dest->salt_len) || !ossl_prov_memdup(src->secret, src->secret_len, &dest->secret, &dest->secret_len) || !ossl_prov_digest_copy(&dest->digest, &src->digest))
      goto err;
    dest->out_len = src->out_len;
    dest->is_kmac = src->is_kmac;
  }
  return dest;
  err:
  sskdf_free(dest);
  return ((void *)0);
}

c_fn static size_t sskdf_size(KDF_SSKDF * ctx) {
  int len;
  const EVP_MD * md = ((void *)0);
  if (ctx->is_kmac)
    return (18446744073709551615UL);
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sskdf.c", 432, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  len = EVP_MD_get_size(md);
  return (len <= 0) ? 0 : (size_t)len;
}

c_fn static int sskdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_SSKDF * ctx = (KDF_SSKDF *)vctx;
  const EVP_MD * md;
  if (!ossl_prov_is_running() || !sskdf_set_ctx_params(ctx, params))
    return 0;
  if (ctx->secret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sskdf.c", 467, __func__), ERR_set_error)((57), (132), ((void *)0));
    return 0;
  }
  md = ossl_prov_digest_md(&ctx->digest);
  if (ctx->macctx != ((void *)0)) {
    int ret;
    const unsigned char * custom = ((void *)0);
    size_t custom_len = 0;
    int default_salt_len;
    EVP_MAC * mac = EVP_MAC_CTX_get0_mac(ctx->macctx);
    if (EVP_MAC_is_a(mac, "HMAC")) {
      if (md == ((void *)0)) {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sskdf.c", 484, __func__), ERR_set_error)((57), (129), ((void *)0));
        return 0;
      }
      default_salt_len = EVP_MD_get_size(md);
      if (default_salt_len <= 0)
        return 0;
    } else
      if (ctx->is_kmac) {
        custom = kmac_custom_str;
        custom_len = (sizeof((kmac_custom_str)));
        if (EVP_MAC_is_a(mac, "KMAC128"))
          default_salt_len = (168 - 4);
        else
          default_salt_len = (136 - 4);
      } else {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sskdf.c", 499, __func__), ERR_set_error)((57), (137), ((void *)0));
        return 0;
      }
    if (ctx->salt == ((void *)0) || ctx->salt_len <= 0) {
      ctx->salt = CRYPTO_zalloc(default_salt_len, "providers/implementations/kdfs/sskdf.c", 504);
      if (ctx->salt == ((void *)0))
        return 0;
      ctx->salt_len = default_salt_len;
    }
    ret = SSKDF_mac_kdm(ctx->macctx, custom, custom_len, ctx->out_len, ctx->salt, ctx->salt_len, ctx->secret, ctx->secret_len, ctx->info, ctx->info_len, key, keylen);
    return ret;
  } else {
    if (md == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sskdf.c", 518, __func__), ERR_set_error)((57), (129), ((void *)0));
      return 0;
    }
    return SSKDF_hash_kdm(md, ctx->secret, ctx->secret_len, ctx->info, ctx->info_len, 0, key, keylen);
  }
}

c_fn static int x963kdf_derive(void * vctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  KDF_SSKDF * ctx = (KDF_SSKDF *)vctx;
  const EVP_MD * md;
  if (!ossl_prov_is_running() || !x963kdf_set_ctx_params(ctx, params))
    return 0;
  if (ctx->secret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sskdf.c", 579, __func__), ERR_set_error)((57), (132), ((void *)0));
    return 0;
  }
  if (ctx->macctx != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sskdf.c", 584, __func__), ERR_set_error)((57), (136), ((void *)0));
    return 0;
  }
  md = ossl_prov_digest_md(&ctx->digest);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sskdf.c", 591, __func__), ERR_set_error)((57), (129), ((void *)0));
    return 0;
  }
  return SSKDF_hash_kdm(md, ctx->secret, ctx->secret_len, ctx->info, ctx->info_len, 1, key, keylen);
}

c_fn static int sskdf_common_set_ctx_params(KDF_SSKDF * ctx, struct sskdf_all_set_ctx_params_st * p, const OSSL_PARAM * params, OSSL_LIB_CTX * libctx) {
  const EVP_MD * md = ((void *)0);
  size_t sz;
  int r;
  if (p->digest != ((void *)0)) {
    if (!ossl_prov_digest_load(&ctx->digest, p->digest, p->propq, libctx))
      return 0;
    md = ossl_prov_digest_md(&ctx->digest);
    if (EVP_MD_xof(md)) {
      (ERR_new(), ERR_set_debug("providers/implementations/kdfs/sskdf.c", 614, __func__), ERR_set_error)((57), (183), ((void *)0));
      return 0;
    }
  }
  r = ossl_param_get1_octet_string_from_param(p->secret, &ctx->secret, &ctx->secret_len);
  if (r == 0)
    return 0;
  if (ossl_param_get1_concat_octet_string(p->num_info, p->info, &ctx->info, &ctx->info_len) == 0)
    return 0;
  if (p->size != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p->size, &sz) || sz == 0)
      return 0;
    ctx->out_len = sz;
  }
  return 1;
}

c_fn static int sskdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  KDF_SSKDF * ctx = (KDF_SSKDF *)vctx;
  OSSL_LIB_CTX * libctx;
  struct sskdf_all_set_ctx_params_st p;
  if (ctx == ((void *)0) || !sskdf_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  if (!ossl_prov_macctx_load(&ctx->macctx, p.mac, ((void *)0), p.digest, p.propq, ((void *)0), ((void *)0), ((void *)0), libctx))
    return 0;
  if (ctx->macctx != ((void *)0)) {
    if (EVP_MAC_is_a(EVP_MAC_CTX_get0_mac(ctx->macctx), "KMAC128") || EVP_MAC_is_a(EVP_MAC_CTX_get0_mac(ctx->macctx), "KMAC256")) {
      ctx->is_kmac = 1;
    }
  }
  if (ossl_param_get1_octet_string_from_param(p.salt, &ctx->salt, &ctx->salt_len) == 0)
    return 0;
  if (!sskdf_common_set_ctx_params(ctx, &p, params, libctx))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * sskdf_settable_ctx_params(void * ctx, void * provctx) {
  return sskdf_set_ctx_params_list;
}

c_fn static int sskdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  KDF_SSKDF * ctx = (KDF_SSKDF *)vctx;
  struct sskdf_get_ctx_params_st p;
  if (ctx == ((void *)0) || !sskdf_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    if (!OSSL_PARAM_set_size_t(p.size, sskdf_size(ctx)))
      return 0;
  }
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * sskdf_gettable_ctx_params(void * ctx, void * provctx) {
  return sskdf_get_ctx_params_list;
}

c_fn static int x963kdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  KDF_SSKDF * ctx = (KDF_SSKDF *)vctx;
  struct sskdf_all_set_ctx_params_st p;
  if (ctx == ((void *)0) || !x963kdf_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (!sskdf_common_set_ctx_params(ctx, &p, params, ossl_prov_ctx_get0_libctx((ctx->provctx))))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * x963kdf_settable_ctx_params(void * ctx, void * provctx) {
  return x963kdf_set_ctx_params_list;
}

c_fn static int x963kdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  KDF_SSKDF * ctx = (KDF_SSKDF *)vctx;
  struct x963kdf_get_ctx_params_st p;
  if (ctx == ((void *)0) || !x963kdf_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    if (!OSSL_PARAM_set_size_t(p.size, sskdf_size(ctx)))
      return 0;
  }
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * x963kdf_gettable_ctx_params(void * ctx, void * provctx) {
  return x963kdf_get_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_sskdf_functions[10] = {
  { 1, (void (*)(void))sskdf_new }, { 2, (void (*)(void))sskdf_dup }, { 3, (void (*)(void))sskdf_free }, { 4, (void (*)(void))sskdf_reset }, { 5, (void (*)(void))sskdf_derive }, { 8, (void (*)(void))sskdf_settable_ctx_params }, { 11, (void (*)(void))sskdf_set_ctx_params }, { 7, (void (*)(void))sskdf_gettable_ctx_params },
  { 10, (void (*)(void))sskdf_get_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_kdf_x963_kdf_functions[10] = {
  { 1, (void (*)(void))x963_new }, { 2, (void (*)(void))sskdf_dup }, { 3, (void (*)(void))sskdf_free }, { 4, (void (*)(void))sskdf_reset }, { 5, (void (*)(void))x963kdf_derive }, { 8, (void (*)(void))x963kdf_settable_ctx_params }, { 11, (void (*)(void))x963kdf_set_ctx_params }, { 7, (void (*)(void))x963kdf_gettable_ctx_params },
  { 10, (void (*)(void))x963kdf_get_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.Sskdf
