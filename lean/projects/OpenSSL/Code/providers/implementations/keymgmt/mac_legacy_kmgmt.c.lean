import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.MacLegacyKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/mac_legacy_kmgmt.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_settable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_global extern const char *const OSSL_PKEY_PARAM_cipher;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_properties;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_is_a(const EVP_CIPHER * cipher, const char * name);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int ossl_param_build_set_utf8_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const char * buf);

c_proto int ossl_param_build_set_octet_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const unsigned char * data, size_t data_len);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_typedef struct {
  const EVP_CIPHER * cipher;
  EVP_CIPHER * alloc_cipher;
} PROV_CIPHER;

c_proto int ossl_prov_cipher_load(PROV_CIPHER * pc, const OSSL_PARAM * cipher, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_cipher_reset(PROV_CIPHER * pc);

c_proto int ossl_prov_cipher_copy(PROV_CIPHER * dst, const PROV_CIPHER * src);

c_struct mac_key_st {
  OSSL_LIB_CTX * libctx;
  CRYPTO_REF_COUNT refcnt;
  unsigned char * priv_key;
  size_t priv_key_len;
  PROV_CIPHER cipher;
  char * properties;
  int cmac;
};

c_typedef struct mac_key_st MAC_KEY;

c_proto MAC_KEY * ossl_mac_key_new(OSSL_LIB_CTX * libctx, int cmac);

c_proto void ossl_mac_key_free(MAC_KEY * mackey);

c_proto static void * mac_new(void * arg0);

c_proto static void mac_free(void * arg0);

c_proto static void * mac_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void * mac_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void mac_gen_cleanup(void * arg0);

c_proto static int mac_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mac_gen_settable_params(void * arg0, void * arg1);

c_proto static int mac_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mac_gettable_params(void * arg0);

c_proto static int mac_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mac_settable_params(void * arg0);

c_proto static int mac_has(const void * arg0, int arg1);

c_proto static int mac_match(const void * arg0, const void * arg1, int arg2);

c_proto static int mac_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static const OSSL_PARAM * mac_imexport_types(int arg0);

c_proto static int mac_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static void * mac_new_cmac(void * arg0);

c_proto static int cmac_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * cmac_gettable_params(void * arg0);

c_proto static int cmac_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static const OSSL_PARAM * cmac_imexport_types(int arg0);

c_proto static void * cmac_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int cmac_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * cmac_gen_settable_params(void * arg0, void * arg1);

c_struct mac_gen_ctx {
  OSSL_LIB_CTX * libctx;
  int selection;
  unsigned char * priv_key;
  size_t priv_key_len;
  PROV_CIPHER cipher;
};

c_fn MAC_KEY * ossl_mac_key_new(OSSL_LIB_CTX * libctx, int cmac) {
  MAC_KEY * mackey;
  if (!ossl_prov_is_running())
    return ((void *)0);
  mackey = CRYPTO_zalloc((sizeof((*mackey))), "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 68);
  if (mackey == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&mackey->refcnt, 1)) {
    CRYPTO_free(mackey, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 73);
    return ((void *)0);
  }
  mackey->libctx = libctx;
  mackey->cmac = cmac;
  return mackey;
}

c_fn void ossl_mac_key_free(MAC_KEY * mackey) {
  int ref = 0;
  if (mackey == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&mackey->refcnt, &ref);
  if (ref > 0)
    return;
  CRYPTO_secure_clear_free(mackey->priv_key, mackey->priv_key_len, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 93);
  CRYPTO_free(mackey->properties, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 94);
  ossl_prov_cipher_reset(&mackey->cipher);
  CRYPTO_FREE_REF(&mackey->refcnt);
  CRYPTO_free(mackey, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 97);
}

c_fn int ossl_mac_key_up_ref(MAC_KEY * mackey) {
  int ref = 0;
  if (!ossl_prov_is_running())
    return 0;
  return CRYPTO_UP_REF(&mackey->refcnt, &ref);
}

c_fn static void * mac_new(void * provctx) {
  return ossl_mac_key_new(ossl_prov_ctx_get0_libctx((provctx)), 0);
}

c_fn static void * mac_new_cmac(void * provctx) {
  return ossl_mac_key_new(ossl_prov_ctx_get0_libctx((provctx)), 1);
}

c_fn static void mac_free(void * mackey) {
  ossl_mac_key_free(mackey);
}

c_fn static int mac_has(const void * keydata, int selection) {
  const MAC_KEY * key = keydata;
  int ok = 0;
  if (ossl_prov_is_running() && key != ((void *)0)) {
    ok = 1;
    if ((selection & 1) != 0)
      ok = key->priv_key != ((void *)0);
  }
  return ok;
}

c_fn static int mac_match(const void * keydata1, const void * keydata2, int selection) {
  const MAC_KEY * key1 = keydata1;
  const MAC_KEY * key2 = keydata2;
  int ok = 1;
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & 1) != 0) {
    if ((key1->priv_key == ((void *)0) && key2->priv_key != ((void *)0)) || (key1->priv_key != ((void *)0) && key2->priv_key == ((void *)0)) || key1->priv_key_len != key2->priv_key_len || (key1->cipher.cipher == ((void *)0) && key2->cipher.cipher != ((void *)0)) || (key1->cipher.cipher != ((void *)0) && key2->cipher.cipher == ((void *)0)))
      ok = 0;
    else
      ok = ok && (key1->priv_key == ((void *)0) || CRYPTO_memcmp(key1->priv_key, key2->priv_key, key1->priv_key_len) == 0);
    if (key1->cipher.cipher != ((void *)0))
      ok = ok && EVP_CIPHER_is_a(key1->cipher.cipher, EVP_CIPHER_get0_name(key2->cipher.cipher));
  }
  return ok;
}

c_struct mac_common_params_st {
  OSSL_PARAM * key;
  OSSL_PARAM * cipher;
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM mac_import_list[3] = { { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int mac_import_decoder(const OSSL_PARAM * p, struct mac_common_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 1599:
          goto ossl_pkey_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'i':
            if (__builtin_expect(!!(strcmp("v", s + 3) == 0), 1)) {
              ossl_pkey_param_priv_key:
              if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 72, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->key = (OSSL_PARAM *)p;
            }
          break;
          case 'o':
            if (__builtin_expect(!!(strcmp("perties", s + 3) == 0), 1)) {
              ossl_pkey_param_properties:
              if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 84, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->propq = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cmac_import_list[4] = { { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int cmac_import_decoder(const OSSL_PARAM * p, struct mac_common_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_cipher ? 3802 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 3802:
          goto ossl_pkey_param_cipher;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 1599:
          goto ossl_pkey_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ipher", s + 1) == 0), 1)) {
          ossl_pkey_param_cipher:
          if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 148, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'i':
            if (__builtin_expect(!!(strcmp("v", s + 3) == 0), 1)) {
              ossl_pkey_param_priv_key:
              if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 168, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->key = (OSSL_PARAM *)p;
            }
          break;
          case 'o':
            if (__builtin_expect(!!(strcmp("perties", s + 3) == 0), 1)) {
              ossl_pkey_param_properties:
              if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 180, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->propq = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM mac_get_params_list[2] = { { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int mac_get_params_decoder(const OSSL_PARAM * p, struct mac_common_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_priv_key ? 4042 : -1) {
        default:
          break;
        case 4042:
          goto ossl_pkey_param_priv_key;
        }
      if (__builtin_expect(!!(strcmp("priv", s + 0) == 0), 1)) {
        ossl_pkey_param_priv_key:
        if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 230, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->key = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cmac_get_params_list[3] = { { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int cmac_get_params_decoder(const OSSL_PARAM * p, struct mac_common_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_cipher ? 3802 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : -1) {
        default:
          break;
        case 3802:
          goto ossl_pkey_param_cipher;
        case 4042:
          goto ossl_pkey_param_priv_key;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ipher", s + 1) == 0), 1)) {
          ossl_pkey_param_cipher:
          if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 286, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("riv", s + 1) == 0), 1)) {
          ossl_pkey_param_priv_key:
          if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 298, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->key = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM mac_set_params_list[2] = { { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int mac_set_params_decoder(const OSSL_PARAM * p, struct mac_common_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_priv_key ? 4042 : -1) {
        default:
          break;
        case 4042:
          goto ossl_pkey_param_priv_key;
        }
      if (__builtin_expect(!!(strcmp("priv", s + 0) == 0), 1)) {
        ossl_pkey_param_priv_key:
        if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 346, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->key = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM mac_gen_set_params_list[2] = { { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int mac_gen_set_params_decoder(const OSSL_PARAM * p, struct mac_common_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_priv_key ? 4042 : -1) {
        default:
          break;
        case 4042:
          goto ossl_pkey_param_priv_key;
        }
      if (__builtin_expect(!!(strcmp("priv", s + 0) == 0), 1)) {
        ossl_pkey_param_priv_key:
        if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 393, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->key = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cmac_gen_set_params_list[4] = { { (("priv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("cipher")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int cmac_gen_set_params_decoder(const OSSL_PARAM * p, struct mac_common_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_cipher ? 3802 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 3802:
          goto ossl_pkey_param_cipher;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 1599:
          goto ossl_pkey_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ipher", s + 1) == 0), 1)) {
          ossl_pkey_param_cipher:
          if (__builtin_expect(!!(r->cipher != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 454, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cipher = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'i':
            if (__builtin_expect(!!(strcmp("v", s + 3) == 0), 1)) {
              ossl_pkey_param_priv_key:
              if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 474, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->key = (OSSL_PARAM *)p;
            }
          break;
          case 'o':
            if (__builtin_expect(!!(strcmp("perties", s + 3) == 0), 1)) {
              ossl_pkey_param_properties:
              if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/keymgmt/mac_legacy_kmgmt.inc", 486, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->propq = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_fn static int mac_key_fromdata(MAC_KEY * key, const struct mac_common_params_st * p) {
  if (p->key != ((void *)0)) {
    if (p->key->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mac_legacy_kmgmt.c", 197, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    CRYPTO_secure_clear_free(key->priv_key, key->priv_key_len, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 200);
    key->priv_key = CRYPTO_secure_malloc(p->key->data_size > 0 ? p->key->data_size : 1, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 204);
    if (key->priv_key == ((void *)0))
      return 0;
    memcpy(key->priv_key, p->key->data, p->key->data_size);
    key->priv_key_len = p->key->data_size;
  }
  if (p->propq != ((void *)0)) {
    if (p->propq->data_type != 4) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mac_legacy_kmgmt.c", 213, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    CRYPTO_free(key->properties, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 216);
    key->properties = CRYPTO_strdup(p->propq->data, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 217);
    if (key->properties == ((void *)0))
      return 0;
  }
  if (key->cmac && !ossl_prov_cipher_load(&key->cipher, p->cipher, p->propq, key->libctx)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mac_legacy_kmgmt.c", 223, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (key->priv_key != ((void *)0))
    return 1;
  return 0;
}

c_fn static int mac_import(void * keydata, int selection, const OSSL_PARAM * params) {
  MAC_KEY * key = keydata;
  struct mac_common_params_st p;
  if (key == ((void *)0) || (selection & 1) == 0 || !ossl_prov_is_running() || !mac_import_decoder(params, &p))
    return 0;
  return mac_key_fromdata(key, &p);
}

c_fn static const OSSL_PARAM * mac_imexport_types(int selection) {
  if ((selection & 1) != 0)
    return mac_import_list;
  return ((void *)0);
}

c_fn static int cmac_import(void * keydata, int selection, const OSSL_PARAM * params) {
  MAC_KEY * key = keydata;
  struct mac_common_params_st p;
  if (key == ((void *)0) || (selection & 1) == 0 || !ossl_prov_is_running() || !cmac_import_decoder(params, &p))
    return 0;
  return mac_key_fromdata(key, &p);
}

c_fn static const OSSL_PARAM * cmac_imexport_types(int selection) {
  if ((selection & 1) != 0)
    return cmac_import_list;
  return ((void *)0);
}

c_fn static int key_to_params(MAC_KEY * key, OSSL_PARAM_BLD * tmpl, struct mac_common_params_st * p) {
  struct mac_common_params_st empty;
  if (p == ((void *)0))
    memset(p = &empty, 0, (sizeof((empty))));
  if (key->priv_key != ((void *)0) && !ossl_param_build_set_octet_string(tmpl, p->key, OSSL_PKEY_PARAM_priv_key, key->priv_key, key->priv_key_len))
    return 0;
  if (key->cipher.cipher != ((void *)0) && !ossl_param_build_set_utf8_string(tmpl, p->cipher, OSSL_PKEY_PARAM_cipher, EVP_CIPHER_get0_name(key->cipher.cipher)))
    return 0;
  return 1;
}

c_fn static int mac_export(void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  MAC_KEY * key = keydata;
  OSSL_PARAM_BLD * tmpl;
  OSSL_PARAM * params = ((void *)0);
  int ret = 0;
  if (!ossl_prov_is_running() || key == ((void *)0))
    return 0;
  if ((selection & 1) == 0)
    return 0;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    return 0;
  if (!key_to_params(key, tmpl, ((void *)0)))
    goto err;
  params = OSSL_PARAM_BLD_to_param(tmpl);
  if (params == ((void *)0))
    goto err;
  ret = param_cb(params, cbarg);
  OSSL_PARAM_clear_free(params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  return ret;
}

c_fn static int mac_get_params(void * keydata, OSSL_PARAM * params) {
  struct mac_common_params_st p;
  MAC_KEY * key = keydata;
  if (key == ((void *)0) || !mac_get_params_decoder(params, &p))
    return 0;
  return key_to_params(key, ((void *)0), &p);
}

c_fn static const OSSL_PARAM * mac_gettable_params(void * provctx) {
  return mac_get_params_list;
}

c_fn static int cmac_get_params(void * keydata, OSSL_PARAM * params) {
  struct mac_common_params_st p;
  MAC_KEY * key = keydata;
  if (key == ((void *)0) || !cmac_get_params_decoder(params, &p))
    return 0;
  return key_to_params(key, ((void *)0), &p);
}

c_fn static const OSSL_PARAM * cmac_gettable_params(void * provctx) {
  return cmac_get_params_list;
}

c_fn static int mac_set_params(void * keydata, const OSSL_PARAM * params) {
  MAC_KEY * key = keydata;
  struct mac_common_params_st p;
  if (key == ((void *)0) || !mac_set_params_decoder(params, &p))
    return 0;
  if (p.key != ((void *)0))
    return mac_key_fromdata(key, &p);
  return 1;
}

c_fn static const OSSL_PARAM * mac_settable_params(void * provctx) {
  return mac_set_params_list;
}

c_fn static void * mac_gen_init_common(void * provctx, int selection) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  struct mac_gen_ctx * gctx = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 389)) != ((void *)0)) {
    gctx->libctx = libctx;
    gctx->selection = selection;
  }
  return gctx;
}

c_fn static void * mac_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  struct mac_gen_ctx * gctx = mac_gen_init_common(provctx, selection);
  if (gctx != ((void *)0) && !mac_gen_set_params(gctx, params)) {
    mac_gen_cleanup(gctx);
    gctx = ((void *)0);
  }
  return gctx;
}

c_fn static void * cmac_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  struct mac_gen_ctx * gctx = mac_gen_init_common(provctx, selection);
  if (gctx != ((void *)0) && !cmac_gen_set_params(gctx, params)) {
    mac_gen_cleanup(gctx);
    gctx = ((void *)0);
  }
  return gctx;
}

c_fn static int mac_gen_set_params_common(struct mac_gen_ctx * gctx, const struct mac_common_params_st * p) {
  if (p->key != ((void *)0)) {
    if (p->key->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mac_legacy_kmgmt.c", 425, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    gctx->priv_key = CRYPTO_secure_malloc(p->key->data_size, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 428);
    if (gctx->priv_key == ((void *)0))
      return 0;
    memcpy(gctx->priv_key, p->key->data, p->key->data_size);
    gctx->priv_key_len = p->key->data_size;
  }
  return 1;
}

c_fn static int mac_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  struct mac_gen_ctx * gctx = genctx;
  struct mac_common_params_st p;
  if (gctx == ((void *)0) || !mac_gen_set_params_decoder(params, &p))
    return 0;
  return mac_gen_set_params_common(gctx, &p);
}

c_fn static int cmac_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  struct mac_gen_ctx * gctx = genctx;
  struct mac_common_params_st p;
  if (gctx == ((void *)0) || !cmac_gen_set_params_decoder(params, &p))
    return 0;
  if (!mac_gen_set_params_common(gctx, &p))
    return 0;
  if (!ossl_prov_cipher_load(&gctx->cipher, p.cipher, p.propq, gctx->libctx)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mac_legacy_kmgmt.c", 462, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * mac_gen_settable_params(void * genctx, void * provctx) {
  return mac_gen_set_params_list;
}

c_fn static const OSSL_PARAM * cmac_gen_settable_params(void * genctx, void * provctx) {
  return cmac_gen_set_params_list;
}

c_fn static void * mac_gen(void * genctx, OSSL_CALLBACK * cb, void * cbarg) {
  struct mac_gen_ctx * gctx = genctx;
  MAC_KEY * key;
  if (!ossl_prov_is_running() || gctx == ((void *)0))
    return ((void *)0);
  if ((key = ossl_mac_key_new(gctx->libctx, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mac_legacy_kmgmt.c", 490, __func__), ERR_set_error)((57), ((57 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if ((gctx->selection & (1 | 2)) == 0)
    return key;
  if (gctx->priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mac_legacy_kmgmt.c", 499, __func__), ERR_set_error)((57), (158), ((void *)0));
    ossl_mac_key_free(key);
    return ((void *)0);
  }
  if (!ossl_prov_cipher_copy(&key->cipher, &gctx->cipher)) {
    ossl_mac_key_free(key);
    (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/mac_legacy_kmgmt.c", 512, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  ossl_prov_cipher_reset(&gctx->cipher);
  key->priv_key = gctx->priv_key;
  key->priv_key_len = gctx->priv_key_len;
  gctx->priv_key_len = 0;
  gctx->priv_key = ((void *)0);
  return key;
}

c_fn static void mac_gen_cleanup(void * genctx) {
  struct mac_gen_ctx * gctx = genctx;
  if (gctx == ((void *)0))
    return;
  CRYPTO_secure_clear_free(gctx->priv_key, gctx->priv_key_len, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 531);
  ossl_prov_cipher_reset(&gctx->cipher);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/mac_legacy_kmgmt.c", 533);
}

c_global const OSSL_DISPATCH ossl_mac_legacy_keymgmt_functions[18] = {
  { 1, (void (*)(void))mac_new }, { 10, (void (*)(void))mac_free }, { 11, (void (*)(void))mac_get_params }, { 12, (void (*)(void))mac_gettable_params }, { 13, (void (*)(void))mac_set_params }, { 14, (void (*)(void))mac_settable_params }, { 21, (void (*)(void))mac_has }, { 23, (void (*)(void))mac_match },
  { 40, (void (*)(void))mac_import }, { 41, (void (*)(void))mac_imexport_types }, { 42, (void (*)(void))mac_export }, { 43, (void (*)(void))mac_imexport_types }, { 2, (void (*)(void))mac_gen_init }, { 4, (void (*)(void))mac_gen_set_params }, { 5, (void (*)(void))mac_gen_settable_params }, { 6, (void (*)(void))mac_gen },
  { 7, (void (*)(void))mac_gen_cleanup }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_cmac_legacy_keymgmt_functions[18] = {
  { 1, (void (*)(void))mac_new_cmac }, { 10, (void (*)(void))mac_free }, { 11, (void (*)(void))cmac_get_params }, { 12, (void (*)(void))cmac_gettable_params }, { 13, (void (*)(void))mac_set_params }, { 14, (void (*)(void))mac_settable_params }, { 21, (void (*)(void))mac_has }, { 23, (void (*)(void))mac_match },
  { 40, (void (*)(void))cmac_import }, { 41, (void (*)(void))cmac_imexport_types }, { 42, (void (*)(void))mac_export }, { 43, (void (*)(void))cmac_imexport_types }, { 2, (void (*)(void))cmac_gen_init }, { 4, (void (*)(void))cmac_gen_set_params }, { 5, (void (*)(void))cmac_gen_settable_params }, { 6, (void (*)(void))mac_gen },
  { 7, (void (*)(void))mac_gen_cleanup }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.MacLegacyKmgmt
