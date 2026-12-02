import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsSkeymgmt.Generic

open C99

c_tu_begin sourceTU "providers/implementations/skeymgmt/generic.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_skeymgmt_free_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_imp_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_skeymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const char * OSSL_FUNC_skeymgmt_get_key_id_fn(void *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_local_keyid_fn(void *, const unsigned char * *, size_t *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_algorithm_id_fn(void *, const unsigned char * *, size_t *, const unsigned char * *, size_t *);

c_global extern const char *const OSSL_SKEY_PARAM_algorithm_oid;

c_global extern const char *const OSSL_SKEY_PARAM_algorithm_params;

c_global extern const char *const OSSL_SKEY_PARAM_alias;

c_global extern const char *const OSSL_SKEY_PARAM_key_length;

c_global extern const char *const OSSL_SKEY_PARAM_local_keyid;

c_global extern const char *const OSSL_SKEY_PARAM_raw_bytes;

c_fwd struct prov_skey_st;

c_typedef struct prov_skey_st PROV_SKEY;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct prov_skey_st {
  OSSL_LIB_CTX * libctx;
  int type;
  unsigned char * data;
  size_t length;
  char * alias;
  unsigned char * local_keyid;
  size_t local_keyid_len;
  unsigned char * algorithm_oid;
  size_t algorithm_oid_len;
  unsigned char * algorithm_params;
  size_t algorithm_params_len;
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

c_proto void * generic_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto int generic_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto void generic_free(void * arg0);

c_proto const OSSL_PARAM * generic_imp_settable_params(void * arg0);

c_proto const char * generic_get_key_id(void * arg0);

c_proto int generic_get_local_keyid(void * arg0, const unsigned char * * arg1, size_t * arg2);

c_proto int generic_get_algorithm_id(void * arg0, const unsigned char * * arg1, size_t * arg2, const unsigned char * * arg3, size_t * arg4);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM generic_skey_import_list[6] = { { (("raw-bytes")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("skey-alias")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("skey-local-keyid")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("skey-algorithm-oid")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("skey-algorithm-params")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct generic_skey_import_st {
  OSSL_PARAM * algorithm_oid;
  OSSL_PARAM * algorithm_params;
  OSSL_PARAM * alias;
  OSSL_PARAM * local_keyid;
  OSSL_PARAM * raw_bytes;
};

c_pp "__attribute__((unused))"
c_fn static int generic_skey_import_decoder(const OSSL_PARAM * p, struct generic_skey_import_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_SKEY_PARAM_algorithm_oid ? 1091 : s == OSSL_SKEY_PARAM_algorithm_params ? 415 : s == OSSL_SKEY_PARAM_alias ? 3336 : s == OSSL_SKEY_PARAM_local_keyid ? 1577 : s == OSSL_SKEY_PARAM_raw_bytes ? 3518 : -1) {
        default:
          break;
        case 1091:
          goto ossl_skey_param_algorithm_oid;
        case 415:
          goto ossl_skey_param_algorithm_params;
        case 3336:
          goto ossl_skey_param_alias;
        case 1577:
          goto ossl_skey_param_local_keyid;
        case 3518:
          goto ossl_skey_param_raw_bytes;
        }
      switch (s[0]) {
      default:
        break;
      case 'r':
        if (__builtin_expect(!!(strcmp("aw-bytes", s + 1) == 0), 1)) {
          ossl_skey_param_raw_bytes:
          if (__builtin_expect(!!(r->raw_bytes != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/skeymgmt/generic.inc", 78, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->raw_bytes = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 'k':
          switch (s[2]) {
          default:
            break;
          case 'e':
            switch (s[3]) {
            default:
              break;
            case 'y':
              switch (s[4]) {
              default:
                break;
              case '-':
                switch (s[5]) {
                default:
                  break;
                case 'a':
                  switch (s[6]) {
                  default:
                    break;
                  case 'l':
                    switch (s[7]) {
                    default:
                      break;
                    case 'g':
                      switch (s[8]) {
                      default:
                        break;
                      case 'o':
                        switch (s[9]) {
                        default:
                          break;
                        case 'r':
                          switch (s[10]) {
                          default:
                            break;
                          case 'i':
                            switch (s[11]) {
                            default:
                              break;
                            case 't':
                              switch (s[12]) {
                              default:
                                break;
                              case 'h':
                                switch (s[13]) {
                                default:
                                  break;
                                case 'm':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case '-':
                                    switch (s[15]) {
                                    default:
                                      break;
                                    case 'o':
                                      if (__builtin_expect(!!(strcmp("id", s + 16) == 0), 1)) {
                                        ossl_skey_param_algorithm_oid:
                                        if (__builtin_expect(!!(r->algorithm_oid != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("./providers/implementations/skeymgmt/generic.inc", 150, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                        r->algorithm_oid = (OSSL_PARAM *)p;
                                      }
                                    break;
                                    case 'p':
                                      if (__builtin_expect(!!(strcmp("arams", s + 16) == 0), 1)) {
                                        ossl_skey_param_algorithm_params:
                                        if (__builtin_expect(!!(r->algorithm_params != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("./providers/implementations/skeymgmt/generic.inc", 162, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                        r->algorithm_params = (OSSL_PARAM *)p;
                                      }
                                    }
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    break;
                    case 'i':
                      if (__builtin_expect(!!(strcmp("as", s + 8) == 0), 1)) {
                        ossl_skey_param_alias:
                        if (__builtin_expect(!!(r->alias != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/skeymgmt/generic.inc", 182, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->alias = (OSSL_PARAM *)p;
                      }
                    }
                  }
                break;
                case 'l':
                  if (__builtin_expect(!!(strcmp("ocal-keyid", s + 6) == 0), 1)) {
                    ossl_skey_param_local_keyid:
                    if (__builtin_expect(!!(r->local_keyid != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/skeymgmt/generic.inc", 196, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->local_keyid = (OSSL_PARAM *)p;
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

c_fn void generic_free(void * keydata) {
  PROV_SKEY * generic = keydata;
  if (generic == ((void *)0))
    return;
  CRYPTO_clear_free(generic->data, generic->length, "providers/implementations/skeymgmt/generic.c", 31);
  CRYPTO_free(generic->alias, "providers/implementations/skeymgmt/generic.c", 32);
  CRYPTO_free(generic->local_keyid, "providers/implementations/skeymgmt/generic.c", 33);
  CRYPTO_free(generic->algorithm_oid, "providers/implementations/skeymgmt/generic.c", 34);
  CRYPTO_free(generic->algorithm_params, "providers/implementations/skeymgmt/generic.c", 35);
  CRYPTO_free(generic, "providers/implementations/skeymgmt/generic.c", 36);
}

c_fn static int generic_import_metadata(PROV_SKEY * skey, const struct generic_skey_import_st * p) {
  if (p->alias != ((void *)0) && p->alias->data_type == 4 && skey->alias == ((void *)0)) {
    skey->alias = CRYPTO_strndup(p->alias->data, p->alias->data_size, "providers/implementations/skeymgmt/generic.c", 45);
    if (skey->alias == ((void *)0))
      return 0;
    if (strlen(skey->alias) != p->alias->data_size) {
      (ERR_new(), ERR_set_debug("providers/implementations/skeymgmt/generic.c", 49, __func__), ERR_set_error)(((57 | (2 << 18L))), (115), ((void *)0));
      return 0;
    }
  }
  if (p->local_keyid != ((void *)0) && p->local_keyid->data_type == 5 && skey->local_keyid == ((void *)0)) {
    skey->local_keyid = CRYPTO_memdup((p->local_keyid->data), p->local_keyid->data_size, "providers/implementations/skeymgmt/generic.c", 58);
    if (skey->local_keyid == ((void *)0))
      return 0;
    skey->local_keyid_len = p->local_keyid->data_size;
  }
  if (p->algorithm_oid != ((void *)0) && p->algorithm_oid->data_type == 5 && skey->algorithm_oid == ((void *)0)) {
    skey->algorithm_oid = CRYPTO_memdup((p->algorithm_oid->data), p->algorithm_oid->data_size, "providers/implementations/skeymgmt/generic.c", 68);
    if (skey->algorithm_oid == ((void *)0))
      return 0;
    skey->algorithm_oid_len = p->algorithm_oid->data_size;
  }
  if (p->algorithm_params != ((void *)0) && p->algorithm_params->data_type == 5 && skey->algorithm_params == ((void *)0)) {
    skey->algorithm_params = CRYPTO_memdup((p->algorithm_params->data), p->algorithm_params->data_size, "providers/implementations/skeymgmt/generic.c", 78);
    if (skey->algorithm_params == ((void *)0))
      return 0;
    skey->algorithm_params_len = p->algorithm_params->data_size;
  }
  return 1;
}

c_fn void * generic_import(void * provctx, int selection, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  struct generic_skey_import_st p;
  PROV_SKEY * generic = ((void *)0);
  int ok = 0;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (!generic_skey_import_decoder(params, &p))
    return ((void *)0);
  if (p.raw_bytes == ((void *)0) || p.raw_bytes->data_type != 5)
    return ((void *)0);
  generic = CRYPTO_zalloc((sizeof(PROV_SKEY)), "providers/implementations/skeymgmt/generic.c", 104);
  if (generic == ((void *)0))
    return ((void *)0);
  generic->libctx = libctx;
  generic->type = 1;
  if ((generic->data = CRYPTO_memdup((p.raw_bytes->data), p.raw_bytes->data_size, "providers/implementations/skeymgmt/generic.c", 113)) == ((void *)0))
    goto end;
  generic->length = p.raw_bytes->data_size;
  if (!generic_import_metadata(generic, &p))
    goto end;
  ok = 1;
  end:
  if (ok == 0) {
    generic_free(generic);
    generic = ((void *)0);
  }
  return generic;
}

c_fn const OSSL_PARAM * generic_imp_settable_params(void * provctx) {
  return generic_skey_import_list;
}

c_fn int generic_export(void * keydata, int selection, OSSL_CALLBACK * param_callback, void * cbarg) {
  PROV_SKEY * gen = keydata;
  OSSL_PARAM params[7];
  int idx = 0;
  if (!ossl_prov_is_running() || gen == ((void *)0) || selection == 0)
    return 0;
  if ((selection & 2) != 0)
    params[idx++] = OSSL_PARAM_construct_octet_string(OSSL_SKEY_PARAM_raw_bytes, gen->data, gen->length);
  if ((selection & 1) != 0) {
    params[idx++] = OSSL_PARAM_construct_size_t(OSSL_SKEY_PARAM_key_length, &gen->length);
    if (gen->alias != ((void *)0))
      params[idx++] = OSSL_PARAM_construct_utf8_string(OSSL_SKEY_PARAM_alias, gen->alias, 0);
    if (gen->local_keyid != ((void *)0))
      params[idx++] = OSSL_PARAM_construct_octet_string(OSSL_SKEY_PARAM_local_keyid, gen->local_keyid, gen->local_keyid_len);
    if (gen->algorithm_oid != ((void *)0))
      params[idx++] = OSSL_PARAM_construct_octet_string(OSSL_SKEY_PARAM_algorithm_oid, gen->algorithm_oid, gen->algorithm_oid_len);
    if (gen->algorithm_params != ((void *)0))
      params[idx++] = OSSL_PARAM_construct_octet_string(OSSL_SKEY_PARAM_algorithm_params, gen->algorithm_params, gen->algorithm_params_len);
  }
  params[idx] = OSSL_PARAM_construct_end();
  return param_callback(params, cbarg);
}

c_fn const char * generic_get_key_id(void * keydata) {
  PROV_SKEY * gen = keydata;
  if (gen == ((void *)0))
    return ((void *)0);
  return gen->alias;
}

c_fn int generic_get_local_keyid(void * keydata, const unsigned char * * id, size_t * len) {
  PROV_SKEY * gen = keydata;
  if (gen == ((void *)0))
    return 0;
  if (id == ((void *)0) || len == ((void *)0))
    return 0;
  *id = gen->local_keyid;
  *len = gen->local_keyid_len;
  return 1;
}

c_fn int generic_get_algorithm_id(void * keydata, const unsigned char * * oid, size_t * oid_len, const unsigned char * * params, size_t * params_len) {
  PROV_SKEY * gen = keydata;
  int ret_oid = 0;
  int ret_params = 0;
  if (gen == ((void *)0))
    return 0;
  if (oid != ((void *)0) && oid_len != ((void *)0))
    ret_oid = 1;
  if (params != ((void *)0) && params_len != ((void *)0))
    ret_params = 1;
  if (ret_oid == 0 && ret_params == 0)
    return 0;
  if (ret_oid == 1) {
    *oid = gen->algorithm_oid;
    *oid_len = gen->algorithm_oid_len;
  }
  if (ret_params == 1) {
    *params = gen->algorithm_params;
    *params_len = gen->algorithm_params_len;
  }
  return 1;
}

c_global const OSSL_DISPATCH ossl_generic_skeymgmt_functions[8] = { { 1, (void (*)(void))generic_free }, { 2, (void (*)(void))generic_import }, { 3, (void (*)(void))generic_export }, { 6, (void (*)(void))generic_imp_settable_params }, { 5, (void (*)(void))generic_get_key_id }, { 8, (void (*)(void))generic_get_local_keyid }, { 9, (void (*)(void))generic_get_algorithm_id }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsSkeymgmt.Generic
