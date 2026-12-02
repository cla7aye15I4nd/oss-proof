import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsAsymciphers.RsaEnc

open C99

c_tu_begin sourceTU "providers/implementations/asymciphers/rsa_enc.c"


c_typedef unsigned long size_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_item_st;

c_typedef struct ossl_item_st OSSL_ITEM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_item_st {
  unsigned int id;
  void * ptr;
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_ptr(OSSL_PARAM * p, const void * val, size_t used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_asym_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_asym_cipher_decrypt_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_asym_cipher_decrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_asym_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_asym_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_settable_ctx_params_fn(void *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_implicit_rejection;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_mgf1_digest;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_mgf1_digest_props;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_oaep_digest;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_oaep_digest_props;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_oaep_label;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_pad_mode;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_tls_client_version;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_tls_negotiated_version;

c_proto extern int RSA_size(const RSA * rsa);

c_proto extern int RSA_test_flags(const RSA * r, int flags);

c_proto extern int RSA_public_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto extern int RSA_private_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto extern void RSA_free(RSA * r);

c_proto extern int RSA_up_ref(RSA * r);

c_proto extern int RSA_padding_check_PKCS1_OAEP_mgf1(unsigned char * to, int tlen, const unsigned char * from, int flen, int num, const unsigned char * param, int plen, const EVP_MD * md, const EVP_MD * mgf1md);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline int constant_time_select_int(unsigned int mask, int a, int b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline size_t constant_time_msb_s(size_t a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline size_t value_barrier_s(size_t a) {
  size_t r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_fn static inline size_t constant_time_select_s(size_t mask, size_t a, size_t b) {
  return (value_barrier_s(mask) & a) | (value_barrier_s(~mask) & b);
}

c_fn static inline int constant_time_select_int(unsigned int mask, int a, int b) {
  return (int)constant_time_select(mask, (unsigned int)(a), (unsigned int)(b));
}

c_proto int ossl_rsa_padding_check_PKCS1_type_2_TLS(OSSL_LIB_CTX * ctx, unsigned char * to, size_t tlen, const unsigned char * from, size_t flen, int client_version, int alt_version);

c_proto int ossl_rsa_padding_add_PKCS1_OAEP_mgf1_ex(OSSL_LIB_CTX * libctx, unsigned char * to, int tlen, const unsigned char * from, int flen, const unsigned char * param, int plen, const EVP_MD * md, const EVP_MD * mgf1md);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_proto int ossl_rsa_key_op_get_protect(const RSA * rsa, int operation, int * outprotect);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_get_ctx_params_list[9] = {
  { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pad-mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pad-mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("oaep-label")), (7), ((((void *)0))), (0), ((size_t)-1) }, { (("tls-client-version")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls-negotiated-version")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("implicit-rejection")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct rsa_get_ctx_params_st {
  OSSL_PARAM * imrej;
  OSSL_PARAM * label;
  OSSL_PARAM * mgf1;
  OSSL_PARAM * negver;
  OSSL_PARAM * oaep;
  OSSL_PARAM * pad;
  OSSL_PARAM * tlsver;
};

c_pp "__attribute__((unused))"
c_fn static int rsa_get_ctx_params_decoder(const OSSL_PARAM * p, struct rsa_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_ASYM_CIPHER_PARAM_implicit_rejection ? 806 : s == OSSL_ASYM_CIPHER_PARAM_mgf1_digest ? 2780 : s == OSSL_ASYM_CIPHER_PARAM_oaep_digest ? 1366 : s == OSSL_ASYM_CIPHER_PARAM_oaep_label ? 3116 : s == OSSL_ASYM_CIPHER_PARAM_pad_mode ? 3528 : s == OSSL_ASYM_CIPHER_PARAM_tls_client_version ? 825 : s == OSSL_ASYM_CIPHER_PARAM_tls_negotiated_version ? 124 : -1) {
        default:
          break;
        case 806:
          goto ossl_asym_cipher_param_implicit_rejection;
        case 2780:
          goto ossl_asym_cipher_param_mgf1_digest;
        case 1366:
          goto ossl_asym_cipher_param_oaep_digest;
        case 3116:
          goto ossl_asym_cipher_param_oaep_label;
        case 3528:
          goto ossl_asym_cipher_param_pad_mode;
        case 825:
          goto ossl_asym_cipher_param_tls_client_version;
        case 124:
          goto ossl_asym_cipher_param_tls_negotiated_version;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_oaep_digest:
          if (__builtin_expect(!!(r->oaep != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 103, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->oaep = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("mplicit-rejection", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_implicit_rejection:
          if (__builtin_expect(!!(r->imrej != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 129, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->imrej = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("gf1-digest", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_mgf1_digest:
          if (__builtin_expect(!!(r->mgf1 != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 141, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mgf1 = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("aep-label", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_oaep_label:
          if (__builtin_expect(!!(r->label != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 153, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->label = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("ad-mode", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_pad_mode:
          if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 165, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pad = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        switch (s[1]) {
        default:
          break;
        case 'l':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case '-':
              switch (s[4]) {
              default:
                break;
              case 'c':
                if (__builtin_expect(!!(strcmp("lient-version", s + 5) == 0), 1)) {
                  ossl_asym_cipher_param_tls_client_version:
                  if (__builtin_expect(!!(r->tlsver != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 193, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->tlsver = (OSSL_PARAM *)p;
                }
              break;
              case 'n':
                if (__builtin_expect(!!(strcmp("egotiated-version", s + 5) == 0), 1)) {
                  ossl_asym_cipher_param_tls_negotiated_version:
                  if (__builtin_expect(!!(r->negver != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 205, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->negver = (OSSL_PARAM *)p;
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
c_global static const OSSL_PARAM rsa_set_ctx_params_list[11] = {
  { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest-props")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pad-mode")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pad-mode")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf1-properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("oaep-label")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tls-client-version")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) },
  { (("tls-negotiated-version")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("implicit-rejection")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct rsa_set_ctx_params_st {
  OSSL_PARAM * imrej;
  OSSL_PARAM * label;
  OSSL_PARAM * mgf1;
  OSSL_PARAM * mgf1_pq;
  OSSL_PARAM * negver;
  OSSL_PARAM * oaep;
  OSSL_PARAM * oaep_pq;
  OSSL_PARAM * pad;
  OSSL_PARAM * tlsver;
};

c_pp "__attribute__((unused))"
c_fn static int rsa_set_ctx_params_decoder(const OSSL_PARAM * p, struct rsa_set_ctx_params_st * r, int * count) {
  const char * s;
  *count = 0;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_ASYM_CIPHER_PARAM_implicit_rejection ? 806 : s == OSSL_ASYM_CIPHER_PARAM_mgf1_digest ? 2780 : s == OSSL_ASYM_CIPHER_PARAM_mgf1_digest_props ? 1594 : s == OSSL_ASYM_CIPHER_PARAM_oaep_digest ? 1366 : s == OSSL_ASYM_CIPHER_PARAM_oaep_digest_props ? 1343 : s == OSSL_ASYM_CIPHER_PARAM_oaep_label ? 3116 : s == OSSL_ASYM_CIPHER_PARAM_pad_mode ? 3528 : s == OSSL_ASYM_CIPHER_PARAM_tls_client_version ? 825 : s == OSSL_ASYM_CIPHER_PARAM_tls_negotiated_version ? 124 : -1) {
        default:
          break;
        case 806:
          goto ossl_asym_cipher_param_implicit_rejection;
        case 2780:
          goto ossl_asym_cipher_param_mgf1_digest;
        case 1594:
          goto ossl_asym_cipher_param_mgf1_digest_props;
        case 1366:
          goto ossl_asym_cipher_param_oaep_digest;
        case 1343:
          goto ossl_asym_cipher_param_oaep_digest_props;
        case 3116:
          goto ossl_asym_cipher_param_oaep_label;
        case 3528:
          goto ossl_asym_cipher_param_pad_mode;
        case 825:
          goto ossl_asym_cipher_param_tls_client_version;
        case 124:
          goto ossl_asym_cipher_param_tls_negotiated_version;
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
                    if (__builtin_expect(!!(strcmp("props", s + 7) == 0), 1)) {
                      ossl_asym_cipher_param_oaep_digest_props:
                      if (__builtin_expect(!!(r->oaep_pq != ((void *)0)), 0)) {
                        (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 353, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                        return 0;
                      }
                      ++*count;
                      r->oaep_pq = (OSSL_PARAM *)p;
                    }
                  break;
                  case '\x00':
                    ossl_asym_cipher_param_oaep_digest:
                    if (__builtin_expect(!!(r->oaep != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 365, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                  ++*count;
                  r->oaep = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("mplicit-rejection", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_implicit_rejection:
          if (__builtin_expect(!!(r->imrej != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 383, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          ++*count;
          r->imrej = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'g':
          switch (s[2]) {
          default:
            break;
          case 'f':
            switch (s[3]) {
            default:
              break;
            case '1':
              switch (s[4]) {
              default:
                break;
              case '-':
                switch (s[5]) {
                default:
                  break;
                case 'd':
                  if (__builtin_expect(!!(strcmp("igest", s + 6) == 0), 1)) {
                    ossl_asym_cipher_param_mgf1_digest:
                    if (__builtin_expect(!!(r->mgf1 != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 431, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    ++*count;
                    r->mgf1 = (OSSL_PARAM *)p;
                  }
                break;
                case 'p':
                  if (__builtin_expect(!!(strcmp("roperties", s + 6) == 0), 1)) {
                    ossl_asym_cipher_param_mgf1_digest_props:
                    if (__builtin_expect(!!(r->mgf1_pq != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 444, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    ++*count;
                    r->mgf1_pq = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("aep-label", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_oaep_label:
          if (__builtin_expect(!!(r->label != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 462, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          ++*count;
          r->label = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("ad-mode", s + 1) == 0), 1)) {
          ossl_asym_cipher_param_pad_mode:
          if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 475, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          ++*count;
          r->pad = (OSSL_PARAM *)p;
        }
      break;
      case 'r':
        break;
      case 't':
        switch (s[1]) {
        default:
          break;
        case 'l':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case '-':
              switch (s[4]) {
              default:
                break;
              case 'c':
                if (__builtin_expect(!!(strcmp("lient-version", s + 5) == 0), 1)) {
                  ossl_asym_cipher_param_tls_client_version:
                  if (__builtin_expect(!!(r->tlsver != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 519, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  ++*count;
                  r->tlsver = (OSSL_PARAM *)p;
                }
              break;
              case 'n':
                if (__builtin_expect(!!(strcmp("egotiated-version", s + 5) == 0), 1)) {
                  ossl_asym_cipher_param_tls_negotiated_version:
                  if (__builtin_expect(!!(r->negver != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/asymciphers/rsa_enc.inc", 532, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  ++*count;
                  r->negver = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_proto static void * rsa_newctx(void * arg0);

c_proto static int rsa_encrypt_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_encrypt(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int rsa_decrypt_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_decrypt(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static void rsa_freectx(void * arg0);

c_proto static void * rsa_dupctx(void * arg0);

c_proto static int rsa_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsa_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int rsa_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsa_settable_ctx_params(void * arg0, void * arg1);

c_global static OSSL_ITEM padding_item[5] = { { 1, "pkcs1" }, { 3, "none" }, { 4, "oaep" }, { 4, "oeap" }, { 0, ((void *)0) } };

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  RSA * rsa;
  int pad_mode;
  int operation;
  EVP_MD * oaep_md;
  EVP_MD * mgf1_md;
  unsigned char * oaep_label;
  size_t oaep_labellen;
  unsigned int client_version;
  unsigned int alt_version;
  unsigned int implicit_rejection;
} PROV_RSA_CTX;

c_fn static void * rsa_newctx(void * provctx) {
  PROV_RSA_CTX * prsactx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  prsactx = CRYPTO_zalloc((sizeof(PROV_RSA_CTX)), "providers/implementations/asymciphers/rsa_enc.c", 97);
  if (prsactx == ((void *)0))
    return ((void *)0);
  prsactx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  return prsactx;
}

c_fn static int rsa_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params, int operation, const char * desc) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  int protect = 0;
  if (!ossl_prov_is_running() || prsactx == ((void *)0) || vrsa == ((void *)0))
    return 0;
  if (!ossl_rsa_key_op_get_protect(vrsa, operation, &protect))
    return 0;
  if (!RSA_up_ref(vrsa))
    return 0;
  RSA_free(prsactx->rsa);
  prsactx->rsa = vrsa;
  prsactx->operation = operation;
  prsactx->implicit_rejection = 1;
  switch (RSA_test_flags(prsactx->rsa, 61440)) {
  case 0:
    prsactx->pad_mode = 1;
  break;
  default:
    (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 130, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return 0;
  }
  if (!rsa_set_ctx_params(prsactx, params))
    return 0;
  return 1;
}

c_fn static int rsa_encrypt_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  return rsa_init(vprsactx, vrsa, params, (1 << 9), "RSA Encrypt Init");
}

c_fn static int rsa_decrypt_init(void * vprsactx, void * vrsa, const OSSL_PARAM * params) {
  return rsa_init(vprsactx, vrsa, params, (1 << 10), "RSA Decrypt Init");
}

c_fn static int rsa_encrypt(void * vprsactx, unsigned char * out, size_t * outlen, size_t outsize, const unsigned char * in, size_t inlen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  size_t len = RSA_size(prsactx->rsa);
  int ret;
  if (!ossl_prov_is_running())
    return 0;
  if (len == 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 183, __func__), ERR_set_error)((57), (158), ((void *)0));
    return 0;
  }
  if (out == ((void *)0)) {
    *outlen = len;
    return 1;
  }
  if (outsize < len) {
    (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 193, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (prsactx->pad_mode == 4) {
    int rsasize = RSA_size(prsactx->rsa);
    unsigned char * tbuf;
    if ((tbuf = CRYPTO_malloc(rsasize, "providers/implementations/asymciphers/rsa_enc.c", 201)) == ((void *)0))
      return 0;
    if (prsactx->oaep_md == ((void *)0)) {
      prsactx->oaep_md = EVP_MD_fetch(prsactx->libctx, "SHA-1", ((void *)0));
      if (prsactx->oaep_md == ((void *)0)) {
        CRYPTO_free(tbuf, "providers/implementations/asymciphers/rsa_enc.c", 206);
        (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 207, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
    ret = ossl_rsa_padding_add_PKCS1_OAEP_mgf1_ex(prsactx->libctx, tbuf, rsasize, in, (int)inlen, prsactx->oaep_label, (int)prsactx->oaep_labellen, prsactx->oaep_md, prsactx->mgf1_md);
    if (!ret) {
      CRYPTO_free(tbuf, "providers/implementations/asymciphers/rsa_enc.c", 219);
      return 0;
    }
    ret = RSA_public_encrypt(rsasize, tbuf, out, prsactx->rsa, 3);
    CRYPTO_free(tbuf, "providers/implementations/asymciphers/rsa_enc.c", 224);
  } else {
    ret = RSA_public_encrypt((int)inlen, in, out, prsactx->rsa, prsactx->pad_mode);
  }
  if (ret < 0)
    return ret;
  *outlen = ret;
  return 1;
}

c_fn static int rsa_decrypt(void * vprsactx, unsigned char * out, size_t * outlen, size_t outsize, const unsigned char * in, size_t inlen) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  int ret;
  int pad_mode;
  size_t len = RSA_size(prsactx->rsa);
  if (!ossl_prov_is_running())
    return 0;
  if (prsactx->pad_mode == 7) {
    if (out == ((void *)0)) {
      *outlen = 48;
      return 1;
    }
    if (outsize < 48) {
      (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 253, __func__), ERR_set_error)((57), (142), ((void *)0));
      return 0;
    }
  } else {
    if (out == ((void *)0)) {
      if (len == 0) {
        (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 259, __func__), ERR_set_error)((57), (158), ((void *)0));
        return 0;
      }
      *outlen = len;
      return 1;
    }
    if (outsize < len) {
      (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 267, __func__), ERR_set_error)((57), (142), ((void *)0));
      return 0;
    }
  }
  if (prsactx->pad_mode == 4 || prsactx->pad_mode == 7) {
    unsigned char * tbuf;
    if ((tbuf = CRYPTO_malloc(len, "providers/implementations/asymciphers/rsa_enc.c", 276)) == ((void *)0))
      return 0;
    ret = RSA_private_decrypt((int)inlen, in, tbuf, prsactx->rsa, 3);
    if (ret != (int)len) {
      CRYPTO_free(tbuf, "providers/implementations/asymciphers/rsa_enc.c", 285);
      (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 286, __func__), ERR_set_error)((57), (162), ((void *)0));
      return 0;
    }
    if (prsactx->pad_mode == 4) {
      if (prsactx->oaep_md == ((void *)0)) {
        prsactx->oaep_md = EVP_MD_fetch(prsactx->libctx, "SHA-1", ((void *)0));
        if (prsactx->oaep_md == ((void *)0)) {
          CRYPTO_free(tbuf, "providers/implementations/asymciphers/rsa_enc.c", 293);
          (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 294, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          return 0;
        }
      }
      ret = RSA_padding_check_PKCS1_OAEP_mgf1(out, (int)outsize, tbuf, (int)len, (int)len, prsactx->oaep_label, (int)prsactx->oaep_labellen, prsactx->oaep_md, prsactx->mgf1_md);
    } else {
      if (prsactx->client_version <= 0) {
        (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 307, __func__), ERR_set_error)((57), (161), ((void *)0));
        CRYPTO_free(tbuf, "providers/implementations/asymciphers/rsa_enc.c", 308);
        return 0;
      }
      ret = ossl_rsa_padding_check_PKCS1_type_2_TLS(prsactx->libctx, out, outsize, tbuf, len, prsactx->client_version, prsactx->alt_version);
    }
    CRYPTO_free(tbuf, "providers/implementations/asymciphers/rsa_enc.c", 315);
  } else {
    if ((prsactx->implicit_rejection == 0) && (prsactx->pad_mode == 1))
      pad_mode = 8;
    else
      pad_mode = prsactx->pad_mode;
    ret = RSA_private_decrypt((int)inlen, in, out, prsactx->rsa, pad_mode);
  }
  *outlen = constant_time_select_s(constant_time_msb_s(ret), *outlen, ret);
  ret = constant_time_select_int(constant_time_msb(ret), 0, 1);
  return ret;
}

c_fn static void rsa_freectx(void * vprsactx) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  RSA_free(prsactx->rsa);
  EVP_MD_free(prsactx->oaep_md);
  EVP_MD_free(prsactx->mgf1_md);
  CRYPTO_free(prsactx->oaep_label, "providers/implementations/asymciphers/rsa_enc.c", 336);
  CRYPTO_free(prsactx, "providers/implementations/asymciphers/rsa_enc.c", 338);
}

c_fn static void * rsa_dupctx(void * vprsactx) {
  PROV_RSA_CTX * srcctx = (PROV_RSA_CTX *)vprsactx;
  PROV_RSA_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/asymciphers/rsa_enc.c", 349);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  if (dstctx->rsa != ((void *)0) && !RSA_up_ref(dstctx->rsa)) {
    CRYPTO_free(dstctx, "providers/implementations/asymciphers/rsa_enc.c", 355);
    return ((void *)0);
  }
  if (dstctx->oaep_md != ((void *)0) && !EVP_MD_up_ref(dstctx->oaep_md)) {
    RSA_free(dstctx->rsa);
    CRYPTO_free(dstctx, "providers/implementations/asymciphers/rsa_enc.c", 361);
    return ((void *)0);
  }
  if (dstctx->mgf1_md != ((void *)0) && !EVP_MD_up_ref(dstctx->mgf1_md)) {
    RSA_free(dstctx->rsa);
    EVP_MD_free(dstctx->oaep_md);
    CRYPTO_free(dstctx, "providers/implementations/asymciphers/rsa_enc.c", 368);
    return ((void *)0);
  }
  if (dstctx->oaep_label != ((void *)0) && (dstctx->oaep_label = CRYPTO_memdup((dstctx->oaep_label), dstctx->oaep_labellen, "providers/implementations/asymciphers/rsa_enc.c", 373)) == ((void *)0)) {
    rsa_freectx(dstctx);
    return ((void *)0);
  }
  return dstctx;
}

c_fn static int rsa_get_ctx_params(void * vprsactx, OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  struct rsa_get_ctx_params_st p;
  if (prsactx == ((void *)0) || !rsa_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.pad != ((void *)0)) {
    if (p.pad->data_type != 4) {
      if (!OSSL_PARAM_set_int(p.pad, prsactx->pad_mode))
        return 0;
    } else {
      int i;
      const char * word = ((void *)0);
      for (i = 0; padding_item[i].id != 0; i++) {
        if (prsactx->pad_mode == (int)padding_item[i].id) {
          word = padding_item[i].ptr;
          break;
        }
      }
      if (word != ((void *)0)) {
        if (!OSSL_PARAM_set_utf8_string(p.pad, word))
          return 0;
      } else {
        (ERR_new(), ERR_set_debug("providers/implementations/asymciphers/rsa_enc.c", 409, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      }
    }
  }
  if (p.oaep != ((void *)0) && !OSSL_PARAM_set_utf8_string(p.oaep, prsactx->oaep_md == ((void *)0) ? "" : EVP_MD_get0_name(prsactx->oaep_md)))
    return 0;
  if (p.mgf1 != ((void *)0)) {
    EVP_MD * mgf1_md = prsactx->mgf1_md == ((void *)0) ? prsactx->oaep_md : prsactx->mgf1_md;
    if (!OSSL_PARAM_set_utf8_string(p.mgf1, mgf1_md == ((void *)0) ? "" : EVP_MD_get0_name(mgf1_md)))
      return 0;
  }
  if (p.label != ((void *)0) && !OSSL_PARAM_set_octet_ptr(p.label, prsactx->oaep_label, prsactx->oaep_labellen))
    return 0;
  if (p.tlsver != ((void *)0) && !OSSL_PARAM_set_uint(p.tlsver, prsactx->client_version))
    return 0;
  if (p.negver != ((void *)0) && !OSSL_PARAM_set_uint(p.negver, prsactx->alt_version))
    return 0;
  if (p.imrej != ((void *)0) && !OSSL_PARAM_set_uint(p.imrej, prsactx->implicit_rejection))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * rsa_gettable_ctx_params(void * vprsactx, void * provctx) {
  return rsa_get_ctx_params_list;
}

c_fn static int rsa_set_ctx_params(void * vprsactx, const OSSL_PARAM * params) {
  PROV_RSA_CTX * prsactx = (PROV_RSA_CTX *)vprsactx;
  struct rsa_set_ctx_params_st p;
  char mdname[50];
  char mdprops[256] = { '\x00' };
  char * str = ((void *)0);
  int count = 0;
  if (prsactx == ((void *)0) || !rsa_set_ctx_params_decoder(params, &p, &count))
    return 0;
  if (count == 0)
    return 1;
  if (!1)
    return 0;
  if (!1)
    return 0;
  if (p.oaep != ((void *)0)) {
    str = mdname;
    if (!OSSL_PARAM_get_utf8_string(p.oaep, &str, (sizeof((mdname)))))
      return 0;
    if (p.oaep_pq != ((void *)0)) {
      str = mdprops;
      if (!OSSL_PARAM_get_utf8_string(p.oaep_pq, &str, (sizeof((mdprops)))))
        return 0;
    }
    EVP_MD_free(prsactx->oaep_md);
    prsactx->oaep_md = EVP_MD_fetch(prsactx->libctx, mdname, mdprops);
    if (prsactx->oaep_md == ((void *)0))
      return 0;
  }
  if (p.pad != ((void *)0)) {
    int pad_mode = 0;
    if (p.pad->data_type != 4) {
      if (!OSSL_PARAM_get_int(p.pad, &pad_mode))
        return 0;
    } else {
      int i;
      if (p.pad->data == ((void *)0))
        return 0;
      for (i = 0; padding_item[i].id != 0; i++) {
        if (strcmp(p.pad->data, padding_item[i].ptr) == 0) {
          pad_mode = padding_item[i].id;
          break;
        }
      }
    }
    if (pad_mode == 6)
      return 0;
    if (pad_mode == 4 && prsactx->oaep_md == ((void *)0)) {
      prsactx->oaep_md = EVP_MD_fetch(prsactx->libctx, "SHA1", mdprops);
      if (prsactx->oaep_md == ((void *)0))
        return 0;
    }
    prsactx->pad_mode = pad_mode;
  }
  if (p.mgf1 != ((void *)0)) {
    str = mdname;
    if (!OSSL_PARAM_get_utf8_string(p.mgf1, &str, (sizeof((mdname)))))
      return 0;
    if (p.mgf1_pq != ((void *)0)) {
      str = mdprops;
      if (!OSSL_PARAM_get_utf8_string(p.mgf1_pq, &str, (sizeof((mdprops)))))
        return 0;
    } else {
      str = ((void *)0);
    }
    EVP_MD_free(prsactx->mgf1_md);
    prsactx->mgf1_md = EVP_MD_fetch(prsactx->libctx, mdname, str);
    if (prsactx->mgf1_md == ((void *)0))
      return 0;
  }
  if (p.label != ((void *)0)) {
    void * tmp_label = ((void *)0);
    size_t tmp_labellen;
    if (!OSSL_PARAM_get_octet_string(p.label, &tmp_label, 0, &tmp_labellen))
      return 0;
    CRYPTO_free(prsactx->oaep_label, "providers/implementations/asymciphers/rsa_enc.c", 552);
    prsactx->oaep_label = (unsigned char *)tmp_label;
    prsactx->oaep_labellen = tmp_labellen;
  }
  if (p.tlsver != ((void *)0)) {
    unsigned int client_version;
    if (!OSSL_PARAM_get_uint(p.tlsver, &client_version))
      return 0;
    prsactx->client_version = client_version;
  }
  if (p.negver != ((void *)0)) {
    unsigned int alt_version;
    if (!OSSL_PARAM_get_uint(p.negver, &alt_version))
      return 0;
    prsactx->alt_version = alt_version;
  }
  if (p.imrej != ((void *)0)) {
    unsigned int implicit_rejection;
    if (!OSSL_PARAM_get_uint(p.imrej, &implicit_rejection))
      return 0;
    prsactx->implicit_rejection = implicit_rejection;
  }
  return 1;
}

c_fn static const OSSL_PARAM * rsa_settable_ctx_params(void * vprsactx, void * provctx) {
  return rsa_set_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_rsa_asym_cipher_functions[12] = {
  { 1, (void (*)(void))rsa_newctx }, { 2, (void (*)(void))rsa_encrypt_init }, { 3, (void (*)(void))rsa_encrypt }, { 4, (void (*)(void))rsa_decrypt_init }, { 5, (void (*)(void))rsa_decrypt }, { 6, (void (*)(void))rsa_freectx }, { 7, (void (*)(void))rsa_dupctx }, { 8, (void (*)(void))rsa_get_ctx_params },
  { 9, (void (*)(void))rsa_gettable_ctx_params }, { 10, (void (*)(void))rsa_set_ctx_params }, { 11, (void (*)(void))rsa_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsAsymciphers.RsaEnc
