import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.MlxKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/mlx_kmgmt.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_keyexch_st;

c_typedef struct evp_keyexch_st EVP_KEYEXCH;

c_fwd struct evp_signature_st;

c_typedef struct evp_signature_st EVP_SIGNATURE;

c_fwd struct evp_asym_cipher_st;

c_typedef struct evp_asym_cipher_st EVP_ASYM_CIPHER;

c_fwd struct evp_kem_st;

c_typedef struct evp_kem_st EVP_KEM;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_get_octet_string_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_typedef void (*OSSL_FUNC)(void);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_settable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_global extern const char *const OSSL_PKEY_PARAM_bits;

c_global extern const char *const OSSL_PKEY_PARAM_encoded_public_key;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_global extern const char *const OSSL_PKEY_PARAM_max_size;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_properties;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_global extern const char *const OSSL_PKEY_PARAM_security_bits;

c_global extern const char *const OSSL_PKEY_PARAM_security_category;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto EVP_PKEY * EVP_PKEY_dup(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_eq(const EVP_PKEY * a, const EVP_PKEY * b);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int EVP_PKEY_fromdata_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_fromdata(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey, int selection, OSSL_PARAM * param);

c_proto int EVP_PKEY_export(const EVP_PKEY * pkey, int selection, OSSL_CALLBACK * export_cb, void * export_cbarg);

c_proto EVP_PKEY * EVP_PKEY_Q_keygen(OSSL_LIB_CTX * libctx, const char * propq, const char * type, ...);

c_proto int ossl_param_build_set_octet_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const unsigned char * data, size_t data_len);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_struct evp_pkey_ctx_st {
  int operation;
  OSSL_LIB_CTX * libctx;
  char * propquery;
  const char * keytype;
  EVP_KEYMGMT * keymgmt;
  union {
    struct {
      void * genctx;
    } keymgmt;
    struct {
      EVP_KEYEXCH * exchange;
      void * algctx;
    } kex;
    struct {
      EVP_SIGNATURE * signature;
      void * algctx;
    } sig;
    struct {
      EVP_ASYM_CIPHER * cipher;
      void * algctx;
    } ciph;
    struct {
      EVP_KEM * kem;
      void * algctx;
    } encap;
  } op;
  struct {
    char * dist_id_name;
    void * dist_id;
    size_t dist_id_len;
    unsigned int dist_id_set : 1;
  } cached_parameters;
  void * app_data;
  EVP_PKEY_gen_cb * pkey_gencb;
  int * keygen_info;
  int keygen_info_count;
  int legacy_keytype;
  EVP_PKEY * pkey;
  EVP_PKEY * peerkey;
  void * data;
  BIGNUM * rsa_pubexp;
};

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_typedef struct {
  const char * algorithm_name;
  size_t prvkey_bytes;
  size_t prvalloc;
  size_t pubkey_bytes;
  size_t puballoc;
  size_t ctext_bytes;
  size_t vector_bytes;
  size_t u_vector_bytes;
  int evp_type;
  int bits;
  int rank;
  int du;
  int dv;
  int secbits;
  int security_category;
} ML_KEM_VINFO;

c_proto const ML_KEM_VINFO * ossl_ml_kem_get_vinfo(int evp_type);

c_struct ecdh_vinfo_st {
  const char * algorithm_name;
  const char * group_name;
  size_t pubkey_bytes;
  size_t prvkey_bytes;
  size_t shsec_bytes;
  int ml_kem_slot;
  int ml_kem_variant;
};

c_typedef struct ecdh_vinfo_st ECDH_VINFO;

c_struct mlx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  const ML_KEM_VINFO * minfo;
  const ECDH_VINFO * xinfo;
  EVP_PKEY * mkey;
  EVP_PKEY * xkey;
  unsigned int state;
};

c_typedef struct mlx_key_st MLX_KEY;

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
c_global static const OSSL_PARAM ml_kem_import_export_list[3] = { { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_kem_import_export_st {
  OSSL_PARAM * privkey;
  OSSL_PARAM * pubkey;
};

c_pp "__attribute__((unused))"
c_fn static int ml_kem_import_export_decoder(const OSSL_PARAM * p, struct ml_kem_import_export_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : -1) {
        default:
          break;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
        }
      switch (s[0]) {
      default:
        break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->privkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 68, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->privkey = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pubkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 80, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pubkey = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM mlx_get_params_list[7] = { { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct mlx_get_params_st {
  OSSL_PARAM * bits;
  OSSL_PARAM * maxsize;
  OSSL_PARAM * priv;
  OSSL_PARAM * pub;
  OSSL_PARAM * secbits;
  OSSL_PARAM * seccat;
};

c_pp "__attribute__((unused))"
c_fn static int mlx_get_params_decoder(const OSSL_PARAM * p, struct mlx_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
        case 3645:
          goto ossl_pkey_param_max_size;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 2439:
          goto ossl_pkey_param_security_bits;
        case 1110:
          goto ossl_pkey_param_security_category;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("its", s + 1) == 0), 1)) {
          ossl_pkey_param_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 158, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoded-pub-key", s + 1) == 0), 1)) {
          ossl_pkey_param_encoded_public_key:
          if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 170, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pub = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax-size", s + 1) == 0), 1)) {
          ossl_pkey_param_max_size:
          if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 182, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->maxsize = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("riv", s + 1) == 0), 1)) {
          ossl_pkey_param_priv_key:
          if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 194, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->priv = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'r':
                switch (s[5]) {
                default:
                  break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 't':
                    switch (s[7]) {
                    default:
                      break;
                    case 'y':
                      switch (s[8]) {
                      default:
                        break;
                      case '-':
                        switch (s[9]) {
                        default:
                          break;
                        case 'b':
                          if (__builtin_expect(!!(strcmp("its", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_bits:
                            if (__builtin_expect(!!(r->secbits != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 242, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 254, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->seccat = (OSSL_PARAM *)p;
                          }
                        }
                      }
                    }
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
c_global static const OSSL_PARAM mlx_set_params_list[3] = { { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct mlx_set_params_st {
  OSSL_PARAM * propq;
  OSSL_PARAM * pub;
};

c_pp "__attribute__((unused))"
c_fn static int mlx_set_params_decoder(const OSSL_PARAM * p, struct mlx_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : s == OSSL_PKEY_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1690:
          goto ossl_pkey_param_encoded_public_key;
        case 1599:
          goto ossl_pkey_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoded-pub-key", s + 1) == 0), 1)) {
          ossl_pkey_param_encoded_public_key:
          if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 320, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pub = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_pkey_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 332, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM mlx_gen_set_params_list[2] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct mlx_gen_set_params_st {
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int mlx_gen_set_params_decoder(const OSSL_PARAM * p, struct mlx_gen_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1599:
          goto ossl_pkey_param_properties;
        }
      if (__builtin_expect(!!(strcmp("properties", s + 0) == 0), 1)) {
        ossl_pkey_param_properties:
        if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mlx_kmgmt.inc", 380, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->propq = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void * mlx_kem_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void mlx_kem_gen_cleanup(void * arg0);

c_proto static int mlx_kem_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mlx_kem_gen_settable_params(void * arg0, void * arg1);

c_proto static int mlx_kem_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mlx_kem_gettable_params(void * arg0);

c_proto static int mlx_kem_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mlx_kem_settable_params(void * arg0);

c_proto static int mlx_kem_has(const void * arg0, int arg1);

c_proto static int mlx_kem_match(const void * arg0, const void * arg1, int arg2);

c_proto static int mlx_kem_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int mlx_kem_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static const OSSL_PARAM * mlx_kem_imexport_types(int arg0);

c_proto static void * mlx_kem_dup(const void * arg0, int arg1);

c_global static const int minimal_selection = 4 | 1;

c_global static const ECDH_VINFO hybrid_vtable[7] = { { "EC", "P-256", 65, 32, 32, 1, 1454 }, { "EC", "P-256", 65, 32, 32, 1, 1455 }, { "EC", "P-384", 97, 48, 48, 1, 1456 }, { "X25519", ((void *)0), 32, 32, 32, 0, 1454 }, { "X25519", ((void *)0), 32, 32, 32, 0, 1455 }, { "X448", ((void *)0), 56, 56, 56, 0, 1456 }, { "curveSM2", "SM2", 65, 32, 32, 1, 1455 } };

c_struct mlx_kem_gen_ctx_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  int selection;
  unsigned int evp_type;
};

c_typedef struct mlx_kem_gen_ctx_st PROV_ML_KEM_GEN_CTX;

c_fn static void mlx_kem_key_free(void * vkey) {
  MLX_KEY * key = vkey;
  if (key == ((void *)0))
    return;
  CRYPTO_free(key->propq, "providers/implementations/keymgmt/mlx_kmgmt.c", 83);
  EVP_PKEY_free(key->mkey);
  EVP_PKEY_free(key->xkey);
  CRYPTO_free(key, "providers/implementations/keymgmt/mlx_kmgmt.c", 86);
}

c_fn static void * mlx_kem_key_new(unsigned int v, OSSL_LIB_CTX * libctx, char * propq) {
  MLX_KEY * key = ((void *)0);
  unsigned int ml_kem_variant;
  if (!ossl_prov_is_running() || v >= ((sizeof((hybrid_vtable))) / (sizeof(((hybrid_vtable)[0])))) || (key = CRYPTO_malloc((sizeof((*key))), "providers/implementations/keymgmt/mlx_kmgmt.c", 98)) == ((void *)0))
    goto err;
  ml_kem_variant = hybrid_vtable[v].ml_kem_variant;
  key->libctx = libctx;
  key->minfo = ossl_ml_kem_get_vinfo(ml_kem_variant);
  key->xinfo = &hybrid_vtable[v];
  key->xkey = key->mkey = ((void *)0);
  key->state = 0;
  key->propq = propq;
  return key;
  err:
  CRYPTO_free(propq, "providers/implementations/keymgmt/mlx_kmgmt.c", 111);
  return ((void *)0);
}

c_fn static int mlx_kem_has(const void * vkey, int selection) {
  const MLX_KEY * key = vkey;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  switch (selection & (1 | 2)) {
  case 0:
    return 1;
  case 2:
    return ((key)->state > 0);
  default:
    return ((key)->state > 1);
  }
}

c_fn static int mlx_kem_match(const void * vkey1, const void * vkey2, int selection) {
  const MLX_KEY * key1 = vkey1;
  const MLX_KEY * key2 = vkey2;
  int have_pub1 = ((key1)->state > 0);
  int have_pub2 = ((key2)->state > 0);
  if (!ossl_prov_is_running())
    return 0;
  if (key1->xinfo != key2->xinfo)
    return 0;
  if (!(selection & (1 | 2)))
    return 1;
  if (have_pub1 ^ have_pub2)
    return 0;
  if (!have_pub1)
    return 1;
  return EVP_PKEY_eq(key1->mkey, key2->mkey) && EVP_PKEY_eq(key1->xkey, key2->xkey);
}

c_struct export_cb_arg_st {
  const char * algorithm_name;
  uint8_t * pubenc;
  uint8_t * prvenc;
  int pubcount;
  int prvcount;
  size_t puboff;
  size_t prvoff;
  size_t publen;
  size_t prvlen;
};

c_typedef struct export_cb_arg_st EXPORT_CB_ARG;

c_fn static int export_sub_cb(const OSSL_PARAM * params, void * varg) {
  EXPORT_CB_ARG * sub_arg = varg;
  struct ml_kem_import_export_st p;
  size_t len;
  if (!ml_kem_import_export_decoder(params, &p))
    return 0;
  if (sub_arg->pubenc != ((void *)0) && p.pubkey != ((void *)0)) {
    void * pub = sub_arg->pubenc + sub_arg->puboff;
    if (OSSL_PARAM_get_octet_string(p.pubkey, &pub, sub_arg->publen, &len) != 1)
      return 0;
    if (len != sub_arg->publen) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 194, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "Unexpected %s public key length %lu != %lu", sub_arg->algorithm_name, (unsigned long)len, sub_arg->publen);
      return 0;
    }
    ++sub_arg->pubcount;
  }
  if (sub_arg->prvenc != ((void *)0) && p.privkey != ((void *)0)) {
    void * prv = sub_arg->prvenc + sub_arg->prvoff;
    if (OSSL_PARAM_get_octet_string(p.privkey, &prv, sub_arg->prvlen, &len) != 1)
      return 0;
    if (len != sub_arg->prvlen) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 208, __func__), ERR_set_error)(57, (259 | ((1 << 18L) | (2 << 18L))), "Unexpected %s private key length %zu != %zu", sub_arg->algorithm_name, len, sub_arg->prvlen);
      return 0;
    }
    ++sub_arg->prvcount;
  }
  return 1;
}

c_fn static int export_sub(EXPORT_CB_ARG * sub_arg, int selection, MLX_KEY * key) {
  int slot;
  sub_arg->pubcount = 0;
  sub_arg->prvcount = 0;
  for (slot = 0; slot < 2; ++slot) {
    int ml_kem_slot = key->xinfo->ml_kem_slot;
    EVP_PKEY * pkey;
    if (slot == ml_kem_slot) {
      pkey = key->mkey;
      sub_arg->algorithm_name = key->minfo->algorithm_name;
      sub_arg->puboff = slot * key->xinfo->pubkey_bytes;
      sub_arg->prvoff = slot * key->xinfo->prvkey_bytes;
      sub_arg->publen = key->minfo->pubkey_bytes;
      sub_arg->prvlen = key->minfo->prvkey_bytes;
    } else {
      pkey = key->xkey;
      sub_arg->algorithm_name = key->xinfo->algorithm_name;
      sub_arg->puboff = (1 - ml_kem_slot) * key->minfo->pubkey_bytes;
      sub_arg->prvoff = (1 - ml_kem_slot) * key->minfo->prvkey_bytes;
      sub_arg->publen = key->xinfo->pubkey_bytes;
      sub_arg->prvlen = key->xinfo->prvkey_bytes;
    }
    if (!EVP_PKEY_export(pkey, selection, export_sub_cb, (void *)sub_arg))
      return 0;
  }
  return 1;
}

c_fn static int mlx_kem_export(void * vkey, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  MLX_KEY * key = vkey;
  OSSL_PARAM_BLD * tmpl = ((void *)0);
  OSSL_PARAM * params = ((void *)0);
  size_t publen;
  size_t prvlen;
  int ret = 0;
  EXPORT_CB_ARG sub_arg;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if ((selection & (1 | 2)) == 0)
    return 0;
  if (!((key)->state > 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 275, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  publen = key->minfo->pubkey_bytes + key->xinfo->pubkey_bytes;
  prvlen = key->minfo->prvkey_bytes + key->xinfo->prvkey_bytes;
  memset(&sub_arg, 0, (sizeof((sub_arg))));
  if ((selection & 2) != 0) {
    sub_arg.pubenc = CRYPTO_malloc(publen, "providers/implementations/keymgmt/mlx_kmgmt.c", 283);
    if (sub_arg.pubenc == ((void *)0))
      goto err;
  }
  if (((key)->state > 1) && (selection & 1) != 0) {
    sub_arg.prvenc = CRYPTO_secure_zalloc(prvlen, "providers/implementations/keymgmt/mlx_kmgmt.c", 295);
    if (sub_arg.prvenc == ((void *)0))
      goto err;
  }
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    goto err;
  if (!export_sub(&sub_arg, selection, key))
    goto err;
  if (sub_arg.pubenc != ((void *)0) && sub_arg.pubcount == 2 && !ossl_param_build_set_octet_string(tmpl, ((void *)0), OSSL_PKEY_PARAM_pub_key, sub_arg.pubenc, publen))
    goto err;
  if (sub_arg.prvenc != ((void *)0) && sub_arg.prvcount == 2 && !ossl_param_build_set_octet_string(tmpl, ((void *)0), OSSL_PKEY_PARAM_priv_key, sub_arg.prvenc, prvlen))
    goto err;
  params = OSSL_PARAM_BLD_to_param(tmpl);
  if (params == ((void *)0))
    goto err;
  ret = param_cb(params, cbarg);
  OSSL_PARAM_clear_free(params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  CRYPTO_secure_clear_free(sub_arg.prvenc, prvlen, "providers/implementations/keymgmt/mlx_kmgmt.c", 327);
  CRYPTO_clear_free(sub_arg.pubenc, publen, "providers/implementations/keymgmt/mlx_kmgmt.c", 328);
  return ret;
}

c_fn static const OSSL_PARAM * mlx_kem_imexport_types(int selection) {
  if ((selection & (1 | 2)) != 0)
    return ml_kem_import_export_list;
  return ((void *)0);
}

c_fn static int load_slot(OSSL_LIB_CTX * libctx, const char * propq, const char * pname, int selection, MLX_KEY * key, int slot, const uint8_t * in, int mbytes, int xbytes) {
  EVP_PKEY_CTX * ctx;
  EVP_PKEY * * ppkey;
  OSSL_PARAM parr[3] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  const char * alg;
  char * group = ((void *)0);
  size_t off;
  size_t len;
  void * val;
  int ml_kem_slot = key->xinfo->ml_kem_slot;
  int ret = 0;
  if (slot == ml_kem_slot) {
    alg = key->minfo->algorithm_name;
    ppkey = &key->mkey;
    off = slot * xbytes;
    len = mbytes;
  } else {
    alg = key->xinfo->algorithm_name;
    group = (char *)key->xinfo->group_name;
    ppkey = &key->xkey;
    off = (1 - ml_kem_slot) * mbytes;
    len = xbytes;
  }
  val = (void *)(in + off);
  if ((ctx = EVP_PKEY_CTX_new_from_name(libctx, alg, propq)) == ((void *)0) || EVP_PKEY_fromdata_init(ctx) <= 0)
    goto err;
  parr[0] = OSSL_PARAM_construct_octet_string(pname, val, len);
  if (group != ((void *)0))
    parr[1] = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_group_name, group, 0);
  if (EVP_PKEY_fromdata(ctx, ppkey, selection, parr) > 0)
    ret = 1;
  err:
  EVP_PKEY_CTX_free(ctx);
  return ret;
}

c_fn static int load_keys(MLX_KEY * key, const uint8_t * pubenc, size_t publen, const uint8_t * prvenc, size_t prvlen) {
  int slot;
  for (slot = 0; slot < 2; ++slot) {
    if (prvlen) {
      if (!load_slot(key->libctx, key->propq, OSSL_PKEY_PARAM_priv_key, minimal_selection, key, slot, prvenc, (int)key->minfo->prvkey_bytes, (int)key->xinfo->prvkey_bytes))
        goto err;
    } else
      if (publen) {
        if (!load_slot(key->libctx, key->propq, OSSL_PKEY_PARAM_pub_key, 4 | 2, key, slot, pubenc, (int)key->minfo->pubkey_bytes, (int)key->xinfo->pubkey_bytes))
          goto err;
      }
  }
  key->state = prvlen ? 2 : 1;
  return 1;
  err:
  EVP_PKEY_free(key->mkey);
  EVP_PKEY_free(key->xkey);
  key->xkey = key->mkey = ((void *)0);
  key->state = 0;
  return 0;
}

c_fn static int mlx_kem_key_fromdata(MLX_KEY * key, const OSSL_PARAM * params, int include_private) {
  struct ml_kem_import_export_st p;
  const void * pubenc = ((void *)0);
  const void * prvenc = ((void *)0);
  size_t pubkey_bytes;
  size_t prvkey_bytes;
  size_t publen = 0;
  size_t prvlen = 0;
  if (key == ((void *)0) || ((key)->state > 0))
    return 0;
  pubkey_bytes = key->minfo->pubkey_bytes + key->xinfo->pubkey_bytes;
  prvkey_bytes = key->minfo->prvkey_bytes + key->xinfo->prvkey_bytes;
  if (!ml_kem_import_export_decoder(params, &p))
    return 0;
  if (p.pubkey != ((void *)0) && OSSL_PARAM_get_octet_string_ptr(p.pubkey, &pubenc, &publen) != 1)
    return 0;
  if (include_private && p.privkey != ((void *)0) && OSSL_PARAM_get_octet_string_ptr(p.privkey, &prvenc, &prvlen) != 1)
    return 0;
  if (publen == 0 && prvlen == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 448, __func__), ERR_set_error)((57), (128), ((void *)0));
    return 0;
  }
  if (publen != 0 && publen != pubkey_bytes) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 458, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  if (prvlen != 0 && prvlen != prvkey_bytes) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 462, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  return load_keys(key, pubenc, publen, prvenc, prvlen);
}

c_fn static int mlx_kem_import(void * vkey, int selection, const OSSL_PARAM * params) {
  MLX_KEY * key = vkey;
  int include_private;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if ((selection & (1 | 2)) == 0)
    return 0;
  include_private = selection & 1 ? 1 : 0;
  return mlx_kem_key_fromdata(key, params, include_private);
}

c_fn static const OSSL_PARAM * mlx_kem_gettable_params(void * provctx) {
  return mlx_get_params_list;
}

c_fn static int mlx_kem_get_params(void * vkey, OSSL_PARAM * params) {
  MLX_KEY * key = vkey;
  OSSL_PARAM * pub;
  OSSL_PARAM * prv = ((void *)0);
  EXPORT_CB_ARG sub_arg;
  int selection;
  struct mlx_get_params_st p;
  if (key == ((void *)0) || !mlx_get_params_decoder(params, &p))
    return 0;
  if (p.bits != ((void *)0))
    if (!OSSL_PARAM_set_int(p.bits, key->minfo->bits))
      return 0;
  if (p.secbits != ((void *)0))
    if (!OSSL_PARAM_set_int(p.secbits, key->minfo->secbits))
      return 0;
  if (p.seccat != ((void *)0))
    if (!OSSL_PARAM_set_int(p.seccat, key->minfo->security_category))
      return 0;
  if (p.maxsize != ((void *)0))
    if (!OSSL_PARAM_set_size_t(p.maxsize, key->minfo->ctext_bytes + key->xinfo->pubkey_bytes))
      return 0;
  if (!((key)->state > 0))
    return 1;
  memset(&sub_arg, 0, (sizeof((sub_arg))));
  if ((pub = p.pub) != ((void *)0)) {
    size_t publen = key->minfo->pubkey_bytes + key->xinfo->pubkey_bytes;
    if (pub->data_type != 5)
      return 0;
    pub->return_size = publen;
    if (pub->data == ((void *)0)) {
      pub = ((void *)0);
    } else
      if (pub->data_size < publen) {
        (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 536, __func__), ERR_set_error)(57, 106, "public key output buffer too short: %lu < %lu", (unsigned long)pub->data_size, (unsigned long)publen);
        return 0;
      } else {
        sub_arg.pubenc = pub->data;
      }
  }
  if (((key)->state > 1)) {
    if ((prv = p.priv) != ((void *)0)) {
      size_t prvlen = key->minfo->prvkey_bytes + key->xinfo->prvkey_bytes;
      if (prv->data_type != 5)
        return 0;
      prv->return_size = prvlen;
      if (prv->data == ((void *)0)) {
        prv = ((void *)0);
      } else
        if (prv->data_size < prvlen) {
          (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 555, __func__), ERR_set_error)(57, 106, "private key output buffer too short: %lu < %lu", (unsigned long)prv->data_size, (unsigned long)prvlen);
          return 0;
        } else {
          sub_arg.prvenc = prv->data;
        }
    }
  }
  if (pub == ((void *)0) && prv == ((void *)0))
    return 1;
  selection = prv == ((void *)0) ? 0 : 1;
  selection |= pub == ((void *)0) ? 0 : 2;
  if (key->xinfo->group_name != ((void *)0))
    selection |= 4;
  if (!export_sub(&sub_arg, selection, key) || (pub != ((void *)0) && sub_arg.pubcount != 2) || (prv != ((void *)0) && sub_arg.prvcount != 2)) {
    if (sub_arg.pubenc != ((void *)0))
      OPENSSL_cleanse(sub_arg.pubenc, key->minfo->pubkey_bytes + key->xinfo->pubkey_bytes);
    if (sub_arg.prvenc != ((void *)0))
      OPENSSL_cleanse(sub_arg.prvenc, key->minfo->prvkey_bytes + key->xinfo->prvkey_bytes);
    return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * mlx_kem_settable_params(void * provctx) {
  return mlx_set_params_list;
}

c_fn static int mlx_kem_set_params(void * vkey, const OSSL_PARAM * params) {
  MLX_KEY * key = vkey;
  struct mlx_set_params_st p;
  const void * pubenc = ((void *)0);
  size_t publen = 0;
  if (key == ((void *)0) || !mlx_set_params_decoder(params, &p))
    return 0;
  if (p.propq == ((void *)0) && p.pub == ((void *)0))
    return 1;
  if (((key)->state > 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 610, __func__), ERR_set_error)(57, 266, "Keys are immutable once key material has been loaded or generated");
    return 0;
  }
  if (p.propq != ((void *)0)) {
    char * propq = ((void *)0);
    if (!OSSL_PARAM_get_utf8_string(p.propq, &propq, 0))
      return 0;
    CRYPTO_free(key->propq, "providers/implementations/keymgmt/mlx_kmgmt.c", 620);
    key->propq = propq;
  }
  if (p.pub == ((void *)0))
    return 1;
  if (!OSSL_PARAM_get_octet_string_ptr(p.pub, &pubenc, &publen))
    return 0;
  if (publen != key->minfo->pubkey_bytes + key->xinfo->pubkey_bytes) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 632, __func__), ERR_set_error)((57), (158), ((void *)0));
    return 0;
  }
  return load_keys(key, pubenc, publen, ((void *)0), 0);
}

c_fn static int mlx_kem_gen_set_params(void * vgctx, const OSSL_PARAM * params) {
  PROV_ML_KEM_GEN_CTX * gctx = vgctx;
  struct mlx_gen_set_params_st p;
  if (gctx == ((void *)0) || !mlx_gen_set_params_decoder(params, &p))
    return 0;
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4)
      return 0;
    CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/mlx_kmgmt.c", 650);
    if ((gctx->propq = CRYPTO_strdup(p.propq->data, "providers/implementations/keymgmt/mlx_kmgmt.c", 651)) == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static void * mlx_kem_gen_init(int evp_type, OSSL_LIB_CTX * libctx, int selection, const OSSL_PARAM * params) {
  PROV_ML_KEM_GEN_CTX * gctx = ((void *)0);
  if (!ossl_prov_is_running() || (selection & minimal_selection) == 0 || (gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/mlx_kmgmt.c", 668)) == ((void *)0))
    return ((void *)0);
  gctx->evp_type = evp_type;
  gctx->libctx = libctx;
  gctx->selection = selection;
  if (mlx_kem_gen_set_params(gctx, params))
    return gctx;
  mlx_kem_gen_cleanup(gctx);
  return ((void *)0);
}

c_fn static const OSSL_PARAM * mlx_kem_gen_settable_params(void * vgctx, void * provctx) {
  return mlx_gen_set_params_list;
}

c_fn static void * mlx_kem_gen(void * vgctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  PROV_ML_KEM_GEN_CTX * gctx = vgctx;
  MLX_KEY * key;
  char * propq;
  if (gctx == ((void *)0) || (gctx->selection & (1 | 2)) == 2)
    return ((void *)0);
  propq = gctx->propq;
  gctx->propq = ((void *)0);
  if ((key = mlx_kem_key_new(gctx->evp_type, gctx->libctx, propq)) == ((void *)0))
    return ((void *)0);
  if ((gctx->selection & (1 | 2)) == 0)
    return key;
  key->mkey = EVP_PKEY_Q_keygen(key->libctx, key->propq, key->minfo->algorithm_name);
  key->xkey = EVP_PKEY_Q_keygen(key->libctx, key->propq, key->xinfo->algorithm_name, key->xinfo->group_name);
  if (key->mkey != ((void *)0) && key->xkey != ((void *)0)) {
    key->state = 2;
    return key;
  }
  mlx_kem_key_free(key);
  return ((void *)0);
}

c_fn static void mlx_kem_gen_cleanup(void * vgctx) {
  PROV_ML_KEM_GEN_CTX * gctx = vgctx;
  if (gctx == ((void *)0))
    return;
  CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/mlx_kmgmt.c", 744);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/mlx_kmgmt.c", 745);
}

c_fn static void * mlx_kem_dup(const void * vkey, int selection) {
  const MLX_KEY * key = vkey;
  MLX_KEY * ret;
  if (!ossl_prov_is_running() || (ret = CRYPTO_memdup((key), (sizeof((*ret))), "providers/implementations/keymgmt/mlx_kmgmt.c", 754)) == ((void *)0))
    return ((void *)0);
  ret->mkey = ret->xkey = ((void *)0);
  if (key->propq != ((void *)0) && (ret->propq = CRYPTO_strdup(key->propq, "providers/implementations/keymgmt/mlx_kmgmt.c", 760)) == ((void *)0)) {
    CRYPTO_free(ret, "providers/implementations/keymgmt/mlx_kmgmt.c", 761);
    return ((void *)0);
  }
  if (key->mkey == ((void *)0)) {
    if (key->xkey == ((void *)0))
      return ret;
    CRYPTO_free(ret->propq, "providers/implementations/keymgmt/mlx_kmgmt.c", 770);
    CRYPTO_free(ret, "providers/implementations/keymgmt/mlx_kmgmt.c", 771);
    return ((void *)0);
  }
  switch (selection & (1 | 2)) {
  case 0:
    ret->state = 0;
  return ret;
  case (1 | 2):
    ret->mkey = EVP_PKEY_dup(key->mkey);
  ret->xkey = EVP_PKEY_dup(key->xkey);
  if (ret->xkey != ((void *)0) && ret->mkey != ((void *)0))
    return ret;
  break;
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mlx_kmgmt.c", 786, __func__), ERR_set_error)(57, 250, "duplication of partial key material not supported");
  break;
  }
  mlx_kem_key_free(ret);
  return ((void *)0);
}

c_proto static void * mlx_p256_512_kem_new(void * arg0);

c_fn static void * mlx_p256_512_kem_new(void * provctx) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_key_new(0, libctx, ((void *)0));
}

c_proto static void * mlx_p256_512_kem_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_fn static void * mlx_p256_512_kem_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_gen_init(0, libctx, selection, params);
}

c_global const OSSL_DISPATCH ossl_mlx_p256_512_kem_kmgmt_functions[19] = {
  { 1, (OSSL_FUNC)mlx_p256_512_kem_new }, { 10, (OSSL_FUNC)mlx_kem_key_free }, { 11, (OSSL_FUNC)mlx_kem_get_params }, { 12, (OSSL_FUNC)mlx_kem_gettable_params }, { 13, (OSSL_FUNC)mlx_kem_set_params }, { 14, (OSSL_FUNC)mlx_kem_settable_params }, { 21, (OSSL_FUNC)mlx_kem_has }, { 23, (OSSL_FUNC)mlx_kem_match },
  { 2, (OSSL_FUNC)mlx_p256_512_kem_gen_init }, { 4, (OSSL_FUNC)mlx_kem_gen_set_params }, { 5, (OSSL_FUNC)mlx_kem_gen_settable_params }, { 6, (OSSL_FUNC)mlx_kem_gen }, { 7, (OSSL_FUNC)mlx_kem_gen_cleanup }, { 44, (OSSL_FUNC)mlx_kem_dup }, { 40, (OSSL_FUNC)mlx_kem_import }, { 41, (OSSL_FUNC)mlx_kem_imexport_types },
  { 42, (OSSL_FUNC)mlx_kem_export }, { 43, (OSSL_FUNC)mlx_kem_imexport_types }, { 0, ((void *)0) }
};

c_proto static void * mlx_p256_kem_new(void * arg0);

c_fn static void * mlx_p256_kem_new(void * provctx) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_key_new(1, libctx, ((void *)0));
}

c_proto static void * mlx_p256_kem_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_fn static void * mlx_p256_kem_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_gen_init(1, libctx, selection, params);
}

c_global const OSSL_DISPATCH ossl_mlx_p256_kem_kmgmt_functions[19] = {
  { 1, (OSSL_FUNC)mlx_p256_kem_new }, { 10, (OSSL_FUNC)mlx_kem_key_free }, { 11, (OSSL_FUNC)mlx_kem_get_params }, { 12, (OSSL_FUNC)mlx_kem_gettable_params }, { 13, (OSSL_FUNC)mlx_kem_set_params }, { 14, (OSSL_FUNC)mlx_kem_settable_params }, { 21, (OSSL_FUNC)mlx_kem_has }, { 23, (OSSL_FUNC)mlx_kem_match },
  { 2, (OSSL_FUNC)mlx_p256_kem_gen_init }, { 4, (OSSL_FUNC)mlx_kem_gen_set_params }, { 5, (OSSL_FUNC)mlx_kem_gen_settable_params }, { 6, (OSSL_FUNC)mlx_kem_gen }, { 7, (OSSL_FUNC)mlx_kem_gen_cleanup }, { 44, (OSSL_FUNC)mlx_kem_dup }, { 40, (OSSL_FUNC)mlx_kem_import }, { 41, (OSSL_FUNC)mlx_kem_imexport_types },
  { 42, (OSSL_FUNC)mlx_kem_export }, { 43, (OSSL_FUNC)mlx_kem_imexport_types }, { 0, ((void *)0) }
};

c_proto static void * mlx_p384_kem_new(void * arg0);

c_fn static void * mlx_p384_kem_new(void * provctx) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_key_new(2, libctx, ((void *)0));
}

c_proto static void * mlx_p384_kem_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_fn static void * mlx_p384_kem_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_gen_init(2, libctx, selection, params);
}

c_global const OSSL_DISPATCH ossl_mlx_p384_kem_kmgmt_functions[19] = {
  { 1, (OSSL_FUNC)mlx_p384_kem_new }, { 10, (OSSL_FUNC)mlx_kem_key_free }, { 11, (OSSL_FUNC)mlx_kem_get_params }, { 12, (OSSL_FUNC)mlx_kem_gettable_params }, { 13, (OSSL_FUNC)mlx_kem_set_params }, { 14, (OSSL_FUNC)mlx_kem_settable_params }, { 21, (OSSL_FUNC)mlx_kem_has }, { 23, (OSSL_FUNC)mlx_kem_match },
  { 2, (OSSL_FUNC)mlx_p384_kem_gen_init }, { 4, (OSSL_FUNC)mlx_kem_gen_set_params }, { 5, (OSSL_FUNC)mlx_kem_gen_settable_params }, { 6, (OSSL_FUNC)mlx_kem_gen }, { 7, (OSSL_FUNC)mlx_kem_gen_cleanup }, { 44, (OSSL_FUNC)mlx_kem_dup }, { 40, (OSSL_FUNC)mlx_kem_import }, { 41, (OSSL_FUNC)mlx_kem_imexport_types },
  { 42, (OSSL_FUNC)mlx_kem_export }, { 43, (OSSL_FUNC)mlx_kem_imexport_types }, { 0, ((void *)0) }
};

c_proto static void * mlx_x25519_512_kem_new(void * arg0);

c_fn static void * mlx_x25519_512_kem_new(void * provctx) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_key_new(3, libctx, ((void *)0));
}

c_proto static void * mlx_x25519_512_kem_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_fn static void * mlx_x25519_512_kem_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_gen_init(3, libctx, selection, params);
}

c_global const OSSL_DISPATCH ossl_mlx_x25519_512_kem_kmgmt_functions[19] = {
  { 1, (OSSL_FUNC)mlx_x25519_512_kem_new }, { 10, (OSSL_FUNC)mlx_kem_key_free }, { 11, (OSSL_FUNC)mlx_kem_get_params }, { 12, (OSSL_FUNC)mlx_kem_gettable_params }, { 13, (OSSL_FUNC)mlx_kem_set_params }, { 14, (OSSL_FUNC)mlx_kem_settable_params }, { 21, (OSSL_FUNC)mlx_kem_has }, { 23, (OSSL_FUNC)mlx_kem_match },
  { 2, (OSSL_FUNC)mlx_x25519_512_kem_gen_init }, { 4, (OSSL_FUNC)mlx_kem_gen_set_params }, { 5, (OSSL_FUNC)mlx_kem_gen_settable_params }, { 6, (OSSL_FUNC)mlx_kem_gen }, { 7, (OSSL_FUNC)mlx_kem_gen_cleanup }, { 44, (OSSL_FUNC)mlx_kem_dup }, { 40, (OSSL_FUNC)mlx_kem_import }, { 41, (OSSL_FUNC)mlx_kem_imexport_types },
  { 42, (OSSL_FUNC)mlx_kem_export }, { 43, (OSSL_FUNC)mlx_kem_imexport_types }, { 0, ((void *)0) }
};

c_proto static void * mlx_x25519_kem_new(void * arg0);

c_fn static void * mlx_x25519_kem_new(void * provctx) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_key_new(4, libctx, ((void *)0));
}

c_proto static void * mlx_x25519_kem_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_fn static void * mlx_x25519_kem_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_gen_init(4, libctx, selection, params);
}

c_global const OSSL_DISPATCH ossl_mlx_x25519_kem_kmgmt_functions[19] = {
  { 1, (OSSL_FUNC)mlx_x25519_kem_new }, { 10, (OSSL_FUNC)mlx_kem_key_free }, { 11, (OSSL_FUNC)mlx_kem_get_params }, { 12, (OSSL_FUNC)mlx_kem_gettable_params }, { 13, (OSSL_FUNC)mlx_kem_set_params }, { 14, (OSSL_FUNC)mlx_kem_settable_params }, { 21, (OSSL_FUNC)mlx_kem_has }, { 23, (OSSL_FUNC)mlx_kem_match },
  { 2, (OSSL_FUNC)mlx_x25519_kem_gen_init }, { 4, (OSSL_FUNC)mlx_kem_gen_set_params }, { 5, (OSSL_FUNC)mlx_kem_gen_settable_params }, { 6, (OSSL_FUNC)mlx_kem_gen }, { 7, (OSSL_FUNC)mlx_kem_gen_cleanup }, { 44, (OSSL_FUNC)mlx_kem_dup }, { 40, (OSSL_FUNC)mlx_kem_import }, { 41, (OSSL_FUNC)mlx_kem_imexport_types },
  { 42, (OSSL_FUNC)mlx_kem_export }, { 43, (OSSL_FUNC)mlx_kem_imexport_types }, { 0, ((void *)0) }
};

c_proto static void * mlx_x448_kem_new(void * arg0);

c_fn static void * mlx_x448_kem_new(void * provctx) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_key_new(5, libctx, ((void *)0));
}

c_proto static void * mlx_x448_kem_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_fn static void * mlx_x448_kem_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_gen_init(5, libctx, selection, params);
}

c_global const OSSL_DISPATCH ossl_mlx_x448_kem_kmgmt_functions[19] = {
  { 1, (OSSL_FUNC)mlx_x448_kem_new }, { 10, (OSSL_FUNC)mlx_kem_key_free }, { 11, (OSSL_FUNC)mlx_kem_get_params }, { 12, (OSSL_FUNC)mlx_kem_gettable_params }, { 13, (OSSL_FUNC)mlx_kem_set_params }, { 14, (OSSL_FUNC)mlx_kem_settable_params }, { 21, (OSSL_FUNC)mlx_kem_has }, { 23, (OSSL_FUNC)mlx_kem_match },
  { 2, (OSSL_FUNC)mlx_x448_kem_gen_init }, { 4, (OSSL_FUNC)mlx_kem_gen_set_params }, { 5, (OSSL_FUNC)mlx_kem_gen_settable_params }, { 6, (OSSL_FUNC)mlx_kem_gen }, { 7, (OSSL_FUNC)mlx_kem_gen_cleanup }, { 44, (OSSL_FUNC)mlx_kem_dup }, { 40, (OSSL_FUNC)mlx_kem_import }, { 41, (OSSL_FUNC)mlx_kem_imexport_types },
  { 42, (OSSL_FUNC)mlx_kem_export }, { 43, (OSSL_FUNC)mlx_kem_imexport_types }, { 0, ((void *)0) }
};

c_proto static void * mlx_curve_sm2_kem_new(void * arg0);

c_fn static void * mlx_curve_sm2_kem_new(void * provctx) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_key_new(6, libctx, ((void *)0));
}

c_proto static void * mlx_curve_sm2_kem_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_fn static void * mlx_curve_sm2_kem_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx;
  libctx = provctx == ((void *)0) ? ((void *)0) : ossl_prov_ctx_get0_libctx((provctx));
  return mlx_kem_gen_init(6, libctx, selection, params);
}

c_global const OSSL_DISPATCH ossl_mlx_curve_sm2_kem_kmgmt_functions[19] = {
  { 1, (OSSL_FUNC)mlx_curve_sm2_kem_new }, { 10, (OSSL_FUNC)mlx_kem_key_free }, { 11, (OSSL_FUNC)mlx_kem_get_params }, { 12, (OSSL_FUNC)mlx_kem_gettable_params }, { 13, (OSSL_FUNC)mlx_kem_set_params }, { 14, (OSSL_FUNC)mlx_kem_settable_params }, { 21, (OSSL_FUNC)mlx_kem_has }, { 23, (OSSL_FUNC)mlx_kem_match },
  { 2, (OSSL_FUNC)mlx_curve_sm2_kem_gen_init }, { 4, (OSSL_FUNC)mlx_kem_gen_set_params }, { 5, (OSSL_FUNC)mlx_kem_gen_settable_params }, { 6, (OSSL_FUNC)mlx_kem_gen }, { 7, (OSSL_FUNC)mlx_kem_gen_cleanup }, { 44, (OSSL_FUNC)mlx_kem_dup }, { 40, (OSSL_FUNC)mlx_kem_import }, { 41, (OSSL_FUNC)mlx_kem_imexport_types },
  { 42, (OSSL_FUNC)mlx_kem_export }, { 43, (OSSL_FUNC)mlx_kem_imexport_types }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.MlxKmgmt
