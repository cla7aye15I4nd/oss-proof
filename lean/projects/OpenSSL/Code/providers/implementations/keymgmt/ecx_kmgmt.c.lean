import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/ecx_kmgmt.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_settable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_global extern const char *const OSSL_PKEY_PARAM_bits;

c_global extern const char *const OSSL_PKEY_PARAM_dhkem_ikm;

c_global extern const char *const OSSL_PKEY_PARAM_encoded_public_key;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_global extern const char *const OSSL_PKEY_PARAM_mandatory_digest;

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

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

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

c_proto ECX_KEY * ossl_ecx_key_new(OSSL_LIB_CTX * libctx, ECX_KEY_TYPE type, int haspubkey, const char * propq);

c_proto unsigned char * ossl_ecx_key_allocate_privkey(ECX_KEY * key);

c_proto void ossl_ecx_key_free(ECX_KEY * key);

c_proto ECX_KEY * ossl_ecx_key_dup(const ECX_KEY * key, int selection);

c_proto void ossl_x25519_public_from_private(uint8_t * out_public_value, const uint8_t * private_key);

c_proto int ossl_ed25519_public_from_private(OSSL_LIB_CTX * ctx, uint8_t * out_public_key, const uint8_t * private_key, const char * propq);

c_proto int ossl_ed448_public_from_private(OSSL_LIB_CTX * ctx, uint8_t * out_public_key, const uint8_t * private_key, const char * propq);

c_proto void ossl_x448_public_from_private(uint8_t * out_public_value, const uint8_t * private_key);

c_proto int ossl_ecx_key_fromdata(ECX_KEY * ecx, const OSSL_PARAM * param_pub_key, const OSSL_PARAM * param_priv_key, int include_private);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_ecx_dhkem_derive_private(ECX_KEY * ecx, unsigned char * privout, const unsigned char * ikm, size_t ikmlen);

c_proto static void * x25519_new_key(void * arg0);

c_proto static void * x448_new_key(void * arg0);

c_proto static void * ed25519_new_key(void * arg0);

c_proto static void * ed448_new_key(void * arg0);

c_proto static void ecx_free_key(void * arg0);

c_proto static void * x25519_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void * x448_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void * ed25519_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void * ed448_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void * x25519_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void * x448_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void * ed25519_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void * ed448_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void ecx_gen_cleanup(void * arg0);

c_proto static int ecx_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * ecx_gen_settable_params(void * arg0, void * arg1);

c_proto static void * ecx_load(const void * arg0, size_t arg1);

c_proto static int x25519_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int x448_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int ed25519_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int ed448_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * x25519_gettable_params(void * arg0);

c_proto static const OSSL_PARAM * x448_gettable_params(void * arg0);

c_proto static const OSSL_PARAM * ed25519_gettable_params(void * arg0);

c_proto static const OSSL_PARAM * ed448_gettable_params(void * arg0);

c_proto static int x25519_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int x448_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int ed25519_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int ed448_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * x25519_settable_params(void * arg0);

c_proto static const OSSL_PARAM * x448_settable_params(void * arg0);

c_proto static const OSSL_PARAM * ed25519_settable_params(void * arg0);

c_proto static const OSSL_PARAM * ed448_settable_params(void * arg0);

c_proto static int ecx_has(const void * arg0, int arg1);

c_proto static int ecx_match(const void * arg0, const void * arg1, int arg2);

c_proto static int x25519_validate(const void * arg0, int arg1, int arg2);

c_proto static int x448_validate(const void * arg0, int arg1, int arg2);

c_proto static int ed25519_validate(const void * arg0, int arg1, int arg2);

c_proto static int ed448_validate(const void * arg0, int arg1, int arg2);

c_proto static int ecx_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static const OSSL_PARAM * ecx_imexport_types(int arg0);

c_proto static int ecx_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static void * ecx_dup(const void * arg0, int arg1);

c_struct ecx_gen_ctx {
  OSSL_LIB_CTX * libctx;
  char * propq;
  ECX_KEY_TYPE type;
  int selection;
  unsigned char * dhkem_ikm;
  size_t dhkem_ikmlen;
};

c_fn static inline int ecx_key_type_is_ed(ECX_KEY_TYPE type) {
  return type == ECX_KEY_TYPE_ED25519 || type == ECX_KEY_TYPE_ED448;
}

c_fn static void * x25519_new_key(void * provctx) {
  if (!ossl_prov_is_running())
    return 0;
  return ossl_ecx_key_new(ossl_prov_ctx_get0_libctx((provctx)), ECX_KEY_TYPE_X25519, 0, ((void *)0));
}

c_fn static void * x448_new_key(void * provctx) {
  if (!ossl_prov_is_running())
    return 0;
  return ossl_ecx_key_new(ossl_prov_ctx_get0_libctx((provctx)), ECX_KEY_TYPE_X448, 0, ((void *)0));
}

c_fn static void * ed25519_new_key(void * provctx) {
  if (!ossl_prov_is_running())
    return 0;
  return ossl_ecx_key_new(ossl_prov_ctx_get0_libctx((provctx)), ECX_KEY_TYPE_ED25519, 0, ((void *)0));
}

c_fn static void * ed448_new_key(void * provctx) {
  if (!ossl_prov_is_running())
    return 0;
  return ossl_ecx_key_new(ossl_prov_ctx_get0_libctx((provctx)), ECX_KEY_TYPE_ED448, 0, ((void *)0));
}

c_fn static int ecx_has(const void * keydata, int selection) {
  const ECX_KEY * key = keydata;
  int ok = 0;
  if (ossl_prov_is_running() && key != ((void *)0)) {
    ok = 1;
    if ((selection & 2) != 0)
      ok = ok && key->haspubkey;
    if ((selection & 1) != 0)
      ok = ok && key->privkey != ((void *)0);
  }
  return ok;
}

c_fn static int ecx_match(const void * keydata1, const void * keydata2, int selection) {
  const ECX_KEY * key1 = keydata1;
  const ECX_KEY * key2 = keydata2;
  int ok = 1;
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & 4) != 0)
    ok = ok && key1->type == key2->type;
  if ((selection & (1 | 2)) != 0) {
    int key_checked = 0;
    if ((selection & 2) != 0) {
      const unsigned char * pa = key1->haspubkey ? key1->pubkey : ((void *)0);
      const unsigned char * pb = key2->haspubkey ? key2->pubkey : ((void *)0);
      size_t pal = key1->keylen;
      size_t pbl = key2->keylen;
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && key1->type == key2->type && pal == pbl && CRYPTO_memcmp(pa, pb, pal) == 0;
        key_checked = 1;
      }
    }
    if (!key_checked && (selection & 1) != 0) {
      const unsigned char * pa = key1->privkey;
      const unsigned char * pb = key2->privkey;
      size_t pal = key1->keylen;
      size_t pbl = key2->keylen;
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && key1->type == key2->type && pal == pbl && CRYPTO_memcmp(pa, pb, pal) == 0;
        key_checked = 1;
      }
    }
    ok = ok && key_checked;
  }
  return ok;
}

c_struct ecx_ed_common_get_params_st {
  OSSL_PARAM * bits;
  OSSL_PARAM * secbits;
  OSSL_PARAM * size;
  OSSL_PARAM * seccat;
  OSSL_PARAM * pub;
  OSSL_PARAM * priv;
  OSSL_PARAM * encpub;
  OSSL_PARAM * ind;
  OSSL_PARAM * digest;
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ecx_imexport_types_list[3] = { { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ecx_imexport_types_st {
  OSSL_PARAM * priv;
  OSSL_PARAM * pub;
};

c_pp "__attribute__((unused))"
c_fn static int ecx_imexport_types_decoder(const OSSL_PARAM * p, struct ecx_imexport_types_st * r) {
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
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 68, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 80, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ecx_get_params_list[8] = { { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ecx_get_params_decoder(const OSSL_PARAM * p, struct ecx_ed_common_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_encoded_public_key ? 1690 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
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
        case 4055:
          goto ossl_pkey_param_pub_key;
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
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 176, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoded-pub-key", s + 1) == 0), 1)) {
          ossl_pkey_param_encoded_public_key:
          if (__builtin_expect(!!(r->encpub != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 188, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encpub = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax-size", s + 1) == 0), 1)) {
          ossl_pkey_param_max_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 214, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 230, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 242, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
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
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 291, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 303, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM ed_get_params_list[8] = { { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("mandatory-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int ed_get_params_decoder(const OSSL_PARAM * p, struct ecx_ed_common_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_mandatory_digest ? 1356 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 1356:
          goto ossl_pkey_param_mandatory_digest;
        case 3645:
          goto ossl_pkey_param_max_size;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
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
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 394, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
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
          case 'n':
            if (__builtin_expect(!!(strcmp("datory-digest", s + 3) == 0), 1)) {
              ossl_pkey_param_mandatory_digest:
              if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 414, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->digest = (OSSL_PARAM *)p;
            }
          break;
          case 'x':
            if (__builtin_expect(!!(strcmp("-size", s + 3) == 0), 1)) {
              ossl_pkey_param_max_size:
              if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 426, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->size = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 444, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 456, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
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
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 505, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 517, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM ecx_set_params_list[3] = { { (("encoded-pub-key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ecx_set_params_st {
  OSSL_PARAM * propq;
  OSSL_PARAM * pub;
};

c_pp "__attribute__((unused))"
c_fn static int ecx_set_params_decoder(const OSSL_PARAM * p, struct ecx_set_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 583, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pub = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_pkey_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 595, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ecx_gen_set_params_list[4] = { { (("group")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("dhkem-ikm")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ecx_gen_set_params_st {
  OSSL_PARAM * group;
  OSSL_PARAM * ikm;
  OSSL_PARAM * kdfpropq;
};

c_pp "__attribute__((unused))"
c_fn static int ecx_gen_set_params_decoder(const OSSL_PARAM * p, struct ecx_gen_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_properties ? 1599 : s == OSSL_PKEY_PARAM_dhkem_ikm ? 3488 : s == OSSL_PKEY_PARAM_group_name ? 3983 : -1) {
        default:
          break;
        case 1599:
          goto ossl_kdf_param_properties;
        case 3488:
          goto ossl_pkey_param_dhkem_ikm;
        case 3983:
          goto ossl_pkey_param_group_name;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("hkem-ikm", s + 1) == 0), 1)) {
          ossl_pkey_param_dhkem_ikm:
          if (__builtin_expect(!!(r->ikm != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 657, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ikm = (OSSL_PARAM *)p;
        }
      break;
      case 'g':
        if (__builtin_expect(!!(strcmp("roup", s + 1) == 0), 1)) {
          ossl_pkey_param_group_name:
          if (__builtin_expect(!!(r->group != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 669, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->group = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->kdfpropq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/ecx_kmgmt.inc", 681, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->kdfpropq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_fn static int ecx_import(void * keydata, int selection, const OSSL_PARAM * params) {
  ECX_KEY * key = keydata;
  int ok = 1;
  int include_private;
  struct ecx_imexport_types_st p;
  if (!ossl_prov_is_running() || key == ((void *)0) || !ecx_imexport_types_decoder(params, &p))
    return 0;
  if ((selection & (1 | 2)) == 0)
    return 0;
  include_private = selection & 1 ? 1 : 0;
  ok = ok && ossl_ecx_key_fromdata(key, p.pub, p.priv, include_private);
  return ok;
}

c_fn static int key_to_params(ECX_KEY * key, OSSL_PARAM_BLD * tmpl, OSSL_PARAM * pub, OSSL_PARAM * priv, int include_private) {
  if (key == ((void *)0))
    return 0;
  if (!ossl_param_build_set_octet_string(tmpl, pub, OSSL_PKEY_PARAM_pub_key, key->pubkey, key->keylen))
    return 0;
  if (include_private && key->privkey != ((void *)0) && !ossl_param_build_set_octet_string(tmpl, priv, OSSL_PKEY_PARAM_priv_key, key->privkey, key->keylen))
    return 0;
  return 1;
}

c_fn static int ecx_export(void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  ECX_KEY * key = keydata;
  OSSL_PARAM_BLD * tmpl;
  OSSL_PARAM * params = ((void *)0);
  int ret = 0;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if ((selection & (1 | 2)) == 0)
    return 0;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    return 0;
  if ((selection & (1 | 2)) != 0) {
    int include_private = ((selection & 1) != 0);
    if (!key_to_params(key, tmpl, ((void *)0), ((void *)0), include_private))
      goto err;
  }
  params = OSSL_PARAM_BLD_to_param(tmpl);
  if (params == ((void *)0))
    goto err;
  ret = param_cb(params, cbarg);
  OSSL_PARAM_clear_free(params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  return ret;
}

c_fn static const OSSL_PARAM * ecx_imexport_types(int selection) {
  if ((selection & (1 | 2)) != 0)
    return ecx_imexport_types_list;
  return ((void *)0);
}

c_fn static int ecx_ed_common_get_params(void * key, const struct ecx_ed_common_get_params_st * p, int bits, int secbits, int size) {
  ECX_KEY * ecx = key;
  if (p->bits != ((void *)0) && !OSSL_PARAM_set_int(p->bits, bits))
    return 0;
  if (p->secbits != ((void *)0) && !OSSL_PARAM_set_int(p->secbits, secbits))
    return 0;
  if (p->size != ((void *)0) && !OSSL_PARAM_set_int(p->size, size))
    return 0;
  if (p->seccat != ((void *)0) && !OSSL_PARAM_set_int(p->seccat, 0))
    return 0;
  return key_to_params(ecx, ((void *)0), p->pub, p->priv, 1);
}

c_fn static int ecx_get_params(void * key, OSSL_PARAM * params, int bits, int secbits, int size) {
  ECX_KEY * ecx = key;
  struct ecx_ed_common_get_params_st p;
  if (key == ((void *)0) || !ecx_get_params_decoder(params, &p))
    return 0;
  if (p.encpub != ((void *)0) && !OSSL_PARAM_set_octet_string(p.encpub, ecx->pubkey, ecx->keylen))
    return 0;
  return ecx_ed_common_get_params(key, &p, bits, secbits, size);
}

c_fn static int ed_get_params(void * key, OSSL_PARAM * params, int bits, int secbits, int size) {
  struct ecx_ed_common_get_params_st p;
  if (key == ((void *)0) || !ed_get_params_decoder(params, &p))
    return 0;
  if (p.digest != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.digest, ""))
    return 0;
  return ecx_ed_common_get_params(key, &p, bits, secbits, size);
}

c_fn static int x25519_get_params(void * key, OSSL_PARAM * params) {
  return ecx_get_params(key, params, 253, 128, 32);
}

c_fn static int x448_get_params(void * key, OSSL_PARAM * params) {
  return ecx_get_params(key, params, 448, 224, 56);
}

c_fn static int ed25519_get_params(void * key, OSSL_PARAM * params) {
  return ed_get_params(key, params, 256, 128, 64);
}

c_fn static int ed448_get_params(void * key, OSSL_PARAM * params) {
  return ed_get_params(key, params, 456, 224, 114);
}

c_fn static const OSSL_PARAM * x25519_gettable_params(void * provctx) {
  return ecx_get_params_list;
}

c_fn static const OSSL_PARAM * x448_gettable_params(void * provctx) {
  return ecx_get_params_list;
}

c_fn static const OSSL_PARAM * ed25519_gettable_params(void * provctx) {
  return ed_get_params_list;
}

c_fn static const OSSL_PARAM * ed448_gettable_params(void * provctx) {
  return ed_get_params_list;
}

c_fn static int set_property_query(ECX_KEY * ecxkey, const char * propq) {
  CRYPTO_free(ecxkey->propq, "providers/implementations/keymgmt/ecx_kmgmt.c", 427);
  ecxkey->propq = ((void *)0);
  if (propq != ((void *)0)) {
    ecxkey->propq = CRYPTO_strdup(propq, "providers/implementations/keymgmt/ecx_kmgmt.c", 430);
    if (ecxkey->propq == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static int ecx_set_params(void * key, const OSSL_PARAM * params) {
  ECX_KEY * ecxkey = key;
  struct ecx_set_params_st p;
  if (key == ((void *)0) || !ecx_set_params_decoder(params, &p))
    return 0;
  if (p.pub != ((void *)0)) {
    void * buf = ecxkey->pubkey;
    if (p.pub->data_size != ecxkey->keylen || !OSSL_PARAM_get_octet_string(p.pub, &buf, (sizeof((ecxkey->pubkey))), ((void *)0)))
      return 0;
    CRYPTO_secure_clear_free(ecxkey->privkey, ecxkey->keylen, "providers/implementations/keymgmt/ecx_kmgmt.c", 452);
    ecxkey->privkey = ((void *)0);
    ecxkey->haspubkey = 1;
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4 || !set_property_query(ecxkey, p.propq->data))
      return 0;
  }
  return 1;
}

c_fn static int x25519_set_params(void * key, const OSSL_PARAM * params) {
  return ecx_set_params(key, params);
}

c_fn static int x448_set_params(void * key, const OSSL_PARAM * params) {
  return ecx_set_params(key, params);
}

c_fn static int ed25519_set_params(void * key, const OSSL_PARAM * params) {
  return 1;
}

c_fn static int ed448_set_params(void * key, const OSSL_PARAM * params) {
  return 1;
}

c_global static const OSSL_PARAM ed_settable_params[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };

c_fn static const OSSL_PARAM * x25519_settable_params(void * provctx) {
  return ecx_set_params_list;
}

c_fn static const OSSL_PARAM * x448_settable_params(void * provctx) {
  return ecx_set_params_list;
}

c_fn static const OSSL_PARAM * ed25519_settable_params(void * provctx) {
  return ed_settable_params;
}

c_fn static const OSSL_PARAM * ed448_settable_params(void * provctx) {
  return ed_settable_params;
}

c_fn static void * ecx_gen_init(void * provctx, int selection, const OSSL_PARAM * params, ECX_KEY_TYPE type, const char * algdesc) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  struct ecx_gen_ctx * gctx = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/ecx_kmgmt.c", 520)) != ((void *)0)) {
    gctx->libctx = libctx;
    gctx->type = type;
    gctx->selection = selection;
  } else {
    return ((void *)0);
  }
  if (!ecx_gen_set_params(gctx, params)) {
    ecx_gen_cleanup(gctx);
    gctx = ((void *)0);
  }
  return gctx;
}

c_fn static void * x25519_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return ecx_gen_init(provctx, selection, params, ECX_KEY_TYPE_X25519, "X25519");
}

c_fn static void * x448_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return ecx_gen_init(provctx, selection, params, ECX_KEY_TYPE_X448, "X448");
}

c_fn static void * ed25519_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return ecx_gen_init(provctx, selection, params, ECX_KEY_TYPE_ED25519, ((void *)0));
}

c_fn static void * ed448_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return ecx_gen_init(provctx, selection, params, ECX_KEY_TYPE_ED448, ((void *)0));
}

c_fn static int ecx_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  struct ecx_gen_ctx * gctx = genctx;
  struct ecx_gen_set_params_st p;
  if (gctx == ((void *)0) || !ecx_gen_set_params_decoder(params, &p))
    return 0;
  if (p.group != ((void *)0)) {
    const char * groupname = ((void *)0);
    switch (gctx->type) {
    case ECX_KEY_TYPE_X25519:
      groupname = "x25519";
    break;
    case ECX_KEY_TYPE_X448:
      groupname = "x448";
    break;
    default:
      break;
    }
    if (p.group->data_type != 4 || groupname == ((void *)0) || OPENSSL_strcasecmp(p.group->data, groupname) != 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ecx_kmgmt.c", 596, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  if (p.kdfpropq != ((void *)0)) {
    if (p.kdfpropq->data_type != 4)
      return 0;
    CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/ecx_kmgmt.c", 604);
    gctx->propq = CRYPTO_strdup(p.kdfpropq->data, "providers/implementations/keymgmt/ecx_kmgmt.c", 605);
    if (gctx->propq == ((void *)0))
      return 0;
  }
  if (p.ikm != ((void *)0)) {
    if (p.ikm->data_size != 0 && p.ikm->data != ((void *)0)) {
      CRYPTO_free(gctx->dhkem_ikm, "providers/implementations/keymgmt/ecx_kmgmt.c", 612);
      gctx->dhkem_ikm = ((void *)0);
      if (!OSSL_PARAM_get_octet_string(p.ikm, (void * *)&gctx->dhkem_ikm, 0, &gctx->dhkem_ikmlen))
        return 0;
    }
  }
  return 1;
}

c_fn static const OSSL_PARAM * ecx_gen_settable_params(void * genctx, void * provctx) {
  return ecx_gen_set_params_list;
}

c_fn static void * ecx_gen(struct ecx_gen_ctx * gctx) {
  ECX_KEY * key;
  unsigned char * privkey;
  if (gctx == ((void *)0))
    return ((void *)0);
  if ((key = ossl_ecx_key_new(gctx->libctx, gctx->type, 0, gctx->propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ecx_kmgmt.c", 707, __func__), ERR_set_error)((57), ((16 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if ((gctx->selection & (1 | 2)) == 0)
    return key;
  if ((privkey = ossl_ecx_key_allocate_privkey(key)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ecx_kmgmt.c", 716, __func__), ERR_set_error)((57), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (gctx->dhkem_ikm != ((void *)0) && gctx->dhkem_ikmlen != 0) {
    if (ecx_key_type_is_ed(gctx->type))
      goto err;
    if (!ossl_ecx_dhkem_derive_private(key, privkey, gctx->dhkem_ikm, gctx->dhkem_ikmlen))
      goto err;
  } else {
    if (RAND_priv_bytes_ex(gctx->libctx, privkey, key->keylen, 0) <= 0)
      goto err;
  }
  switch (gctx->type) {
  case ECX_KEY_TYPE_X25519:
    privkey[0] &= 248;
  privkey[32 - 1] &= 127;
  privkey[32 - 1] |= 64;
  ossl_x25519_public_from_private(key->pubkey, privkey);
  break;
  case ECX_KEY_TYPE_X448:
    privkey[0] &= 252;
  privkey[56 - 1] |= 128;
  ossl_x448_public_from_private(key->pubkey, privkey);
  break;
  case ECX_KEY_TYPE_ED25519:
    if (!ossl_ed25519_public_from_private(gctx->libctx, key->pubkey, privkey, gctx->propq))
      goto err;
  break;
  case ECX_KEY_TYPE_ED448:
    if (!ossl_ed448_public_from_private(gctx->libctx, key->pubkey, privkey, gctx->propq))
      goto err;
  break;
  }
  key->haspubkey = 1;
  return key;
  err:
  ossl_ecx_key_free(key);
  return ((void *)0);
}

c_fn static void * x25519_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  struct ecx_gen_ctx * gctx = genctx;
  if (!ossl_prov_is_running())
    return 0;
  return ecx_gen(gctx);
}

c_fn static void * x448_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  struct ecx_gen_ctx * gctx = genctx;
  if (!ossl_prov_is_running())
    return 0;
  return ecx_gen(gctx);
}

c_fn static void * ed25519_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  ECX_KEY * key = ((void *)0);
  struct ecx_gen_ctx * gctx = genctx;
  if (!ossl_prov_is_running())
    return 0;
  {
    key = ecx_gen(gctx);
  }
  return key;
}

c_fn static void * ed448_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  ECX_KEY * key = ((void *)0);
  struct ecx_gen_ctx * gctx = genctx;
  if (!ossl_prov_is_running())
    return 0;
  {
    key = ecx_gen(gctx);
  }
  return key;
}

c_fn static void ecx_gen_cleanup(void * genctx) {
  struct ecx_gen_ctx * gctx = genctx;
  if (gctx == ((void *)0))
    return;
  CRYPTO_clear_free(gctx->dhkem_ikm, gctx->dhkem_ikmlen, "providers/implementations/keymgmt/ecx_kmgmt.c", 863);
  CRYPTO_free(gctx->propq, "providers/implementations/keymgmt/ecx_kmgmt.c", 864);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/ecx_kmgmt.c", 865);
}

c_fn static void * ecx_load(const void * reference, size_t reference_sz) {
  ECX_KEY * key = ((void *)0);
  if (ossl_prov_is_running() && reference_sz == (sizeof((key)))) {
    key = *(ECX_KEY * *)reference;
    *(ECX_KEY * *)reference = ((void *)0);
    return key;
  }
  return ((void *)0);
}

c_fn static void * ecx_dup(const void * keydata_from, int selection) {
  if (ossl_prov_is_running())
    return ossl_ecx_key_dup(keydata_from, selection);
  return ((void *)0);
}

c_fn static int ecx_key_pairwise_check(const ECX_KEY * ecx, int type) {
  uint8_t pub[64];
  switch (type) {
  case ECX_KEY_TYPE_X25519:
    ossl_x25519_public_from_private(pub, ecx->privkey);
  break;
  case ECX_KEY_TYPE_X448:
    ossl_x448_public_from_private(pub, ecx->privkey);
  break;
  default:
    return 0;
  }
  return CRYPTO_memcmp(ecx->pubkey, pub, ecx->keylen) == 0;
}

c_fn static int ecd_key_pairwise_check(const ECX_KEY * ecx, int type) {
  uint8_t pub[64];
  switch (type) {
  case ECX_KEY_TYPE_ED25519:
    if (!ossl_ed25519_public_from_private(ecx->libctx, pub, ecx->privkey, ecx->propq))
      return 0;
  break;
  case ECX_KEY_TYPE_ED448:
    if (!ossl_ed448_public_from_private(ecx->libctx, pub, ecx->privkey, ecx->propq))
      return 0;
  break;
  default:
    return 0;
  }
  return CRYPTO_memcmp(ecx->pubkey, pub, ecx->keylen) == 0;
}

c_fn static int ecx_validate(const void * keydata, int selection, int type, size_t keylen) {
  const ECX_KEY * ecx = keydata;
  int ok = keylen == ecx->keylen;
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & ((1 | 2))) == 0)
    return 1;
  if (!ok) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/ecx_kmgmt.c", 966, __func__), ERR_set_error)((57), (173), ((void *)0));
    return 0;
  }
  if ((selection & 2) != 0) {
    ok = ok && ecx->haspubkey;
  }
  if ((selection & 1) != 0)
    ok = ok && ecx->privkey != ((void *)0);
  if ((selection & (1 | 2)) != (1 | 2))
    return ok;
  if (ecx_key_type_is_ed(type))
    ok = ok && ecd_key_pairwise_check(ecx, type);
  else
    ok = ok && ecx_key_pairwise_check(ecx, type);
  return ok;
}

c_fn static int x25519_validate(const void * keydata, int selection, int checktype) {
  return ecx_validate(keydata, selection, ECX_KEY_TYPE_X25519, 32);
}

c_fn static int x448_validate(const void * keydata, int selection, int checktype) {
  return ecx_validate(keydata, selection, ECX_KEY_TYPE_X448, 56);
}

c_fn static int ed25519_validate(const void * keydata, int selection, int checktype) {
  return ecx_validate(keydata, selection, ECX_KEY_TYPE_ED25519, 32);
}

c_fn static int ed448_validate(const void * keydata, int selection, int checktype) {
  return ecx_validate(keydata, selection, ECX_KEY_TYPE_ED448, 57);
}

c_fn static void ecx_free_key(void * keydata) {
  ossl_ecx_key_free((ECX_KEY *)keydata);
}

c_global const OSSL_DISPATCH ossl_x25519_keymgmt_functions[21] = {
  { 1, (void (*)(void))x25519_new_key }, { 10, (void (*)(void))ecx_free_key }, { 11, (void (*)(void))x25519_get_params }, { 12, (void (*)(void))x25519_gettable_params }, { 13, (void (*)(void))x25519_set_params }, { 14, (void (*)(void))x25519_settable_params }, { 21, (void (*)(void))ecx_has }, { 23, (void (*)(void))ecx_match },
  { 22, (void (*)(void))x25519_validate }, { 40, (void (*)(void))ecx_import }, { 41, (void (*)(void))ecx_imexport_types }, { 42, (void (*)(void))ecx_export }, { 43, (void (*)(void))ecx_imexport_types }, { 2, (void (*)(void))x25519_gen_init }, { 4, (void (*)(void))ecx_gen_set_params }, { 5, (void (*)(void))ecx_gen_settable_params },
  { 6, (void (*)(void))x25519_gen }, { 7, (void (*)(void))ecx_gen_cleanup }, { 8, (void (*)(void))ecx_load }, { 44, (void (*)(void))ecx_dup }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_x448_keymgmt_functions[21] = {
  { 1, (void (*)(void))x448_new_key }, { 10, (void (*)(void))ecx_free_key }, { 11, (void (*)(void))x448_get_params }, { 12, (void (*)(void))x448_gettable_params }, { 13, (void (*)(void))x448_set_params }, { 14, (void (*)(void))x448_settable_params }, { 21, (void (*)(void))ecx_has }, { 23, (void (*)(void))ecx_match },
  { 22, (void (*)(void))x448_validate }, { 40, (void (*)(void))ecx_import }, { 41, (void (*)(void))ecx_imexport_types }, { 42, (void (*)(void))ecx_export }, { 43, (void (*)(void))ecx_imexport_types }, { 2, (void (*)(void))x448_gen_init }, { 4, (void (*)(void))ecx_gen_set_params }, { 5, (void (*)(void))ecx_gen_settable_params },
  { 6, (void (*)(void))x448_gen }, { 7, (void (*)(void))ecx_gen_cleanup }, { 8, (void (*)(void))ecx_load }, { 44, (void (*)(void))ecx_dup }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_ed25519_keymgmt_functions[21] = {
  { 1, (void (*)(void))ed25519_new_key }, { 10, (void (*)(void))ecx_free_key }, { 11, (void (*)(void))ed25519_get_params }, { 12, (void (*)(void))ed25519_gettable_params }, { 13, (void (*)(void))ed25519_set_params }, { 14, (void (*)(void))ed25519_settable_params }, { 21, (void (*)(void))ecx_has }, { 23, (void (*)(void))ecx_match },
  { 22, (void (*)(void))ed25519_validate }, { 40, (void (*)(void))ecx_import }, { 41, (void (*)(void))ecx_imexport_types }, { 42, (void (*)(void))ecx_export }, { 43, (void (*)(void))ecx_imexport_types }, { 2, (void (*)(void))ed25519_gen_init }, { 4, (void (*)(void))ecx_gen_set_params }, { 5, (void (*)(void))ecx_gen_settable_params },
  { 6, (void (*)(void))ed25519_gen }, { 7, (void (*)(void))ecx_gen_cleanup }, { 8, (void (*)(void))ecx_load }, { 44, (void (*)(void))ecx_dup }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_ed448_keymgmt_functions[21] = {
  { 1, (void (*)(void))ed448_new_key }, { 10, (void (*)(void))ecx_free_key }, { 11, (void (*)(void))ed448_get_params }, { 12, (void (*)(void))ed448_gettable_params }, { 13, (void (*)(void))ed448_set_params }, { 14, (void (*)(void))ed448_settable_params }, { 21, (void (*)(void))ecx_has }, { 23, (void (*)(void))ecx_match },
  { 22, (void (*)(void))ed448_validate }, { 40, (void (*)(void))ecx_import }, { 41, (void (*)(void))ecx_imexport_types }, { 42, (void (*)(void))ecx_export }, { 43, (void (*)(void))ecx_imexport_types }, { 2, (void (*)(void))ed448_gen_init }, { 4, (void (*)(void))ecx_gen_set_params }, { 5, (void (*)(void))ecx_gen_settable_params },
  { 6, (void (*)(void))ed448_gen }, { 7, (void (*)(void))ecx_gen_cleanup }, { 8, (void (*)(void))ecx_load }, { 44, (void (*)(void))ecx_dup }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.EcxKmgmt
