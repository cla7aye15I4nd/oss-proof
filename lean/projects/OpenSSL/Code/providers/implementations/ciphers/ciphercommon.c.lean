import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.Ciphercommon

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/ciphercommon.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_octet_ptr(OSSL_PARAM * p, const void * val, size_t used_len);

c_proto int OSSL_PARAM_set_octet_string_or_ptr(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_global extern const char *const OSSL_CIPHER_PARAM_aead;

c_global extern const char *const OSSL_CIPHER_PARAM_block_size;

c_global extern const char *const OSSL_CIPHER_PARAM_cts;

c_global extern const char *const OSSL_CIPHER_PARAM_custom_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_encrypt_then_mac;

c_global extern const char *const OSSL_CIPHER_PARAM_has_rand_key;

c_global extern const char *const OSSL_CIPHER_PARAM_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_mode;

c_global extern const char *const OSSL_CIPHER_PARAM_num;

c_global extern const char *const OSSL_CIPHER_PARAM_padding;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_mac;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_mac_size;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_version;

c_global extern const char *const OSSL_CIPHER_PARAM_updated_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_use_bits;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct prov_cipher_hw_st;

c_typedef struct prov_cipher_hw_st PROV_CIPHER_HW;

c_fwd struct prov_cipher_ctx_st;

c_typedef struct prov_cipher_ctx_st PROV_CIPHER_CTX;

c_typedef_fn int PROV_CIPHER_HW_FN(PROV_CIPHER_CTX *, unsigned char *, const unsigned char *, size_t);

c_struct prov_cipher_ctx_st {
  unsigned char oiv[16];
  unsigned char buf[16];
  unsigned char iv[16];
  block128_f block;
  union {
    cbc128_f cbc;
    ctr128_f ctr;
    ecb128_f ecb;
  } stream;
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t blocksize;
  size_t bufsz;
  unsigned int cts_mode;
  unsigned int pad : 1;
  unsigned int enc : 1;
  unsigned int iv_set : 1;
  unsigned int key_set : 1;
  unsigned int updated : 1;
  unsigned int variable_keylength : 1;
  unsigned int inverse_cipher : 1;
  unsigned int use_bits : 1;
  unsigned int tlsversion;
  unsigned char * tlsmac;
  int alloced;
  size_t tlsmacsize;
  int removetlspad;
  size_t removetlsfixed;
  unsigned int num;
  const PROV_CIPHER_HW * hw;
  const void * ks;
  OSSL_LIB_CTX * libctx;
};

c_struct prov_cipher_hw_st {
  int (*init)(PROV_CIPHER_CTX *, const uint8_t *, size_t);
  PROV_CIPHER_HW_FN * cipher;
  void (*copyctx)(PROV_CIPHER_CTX *, const PROV_CIPHER_CTX *);
};

c_proto int ossl_cipher_generic_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_struct ossl_cipher_get_param_list_st {
  OSSL_PARAM * mode;
  OSSL_PARAM * keylen;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * bsize;
  OSSL_PARAM * aead;
  OSSL_PARAM * custiv;
  OSSL_PARAM * cts;
  OSSL_PARAM * mb;
  OSSL_PARAM * rand;
  OSSL_PARAM * etm;
};

c_struct ossl_cipher_get_ctx_param_list_st {
  OSSL_PARAM * keylen;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * pad;
  OSSL_PARAM * num;
  OSSL_PARAM * iv;
  OSSL_PARAM * updiv;
  OSSL_PARAM * tlsmac;
};

c_struct ossl_cipher_set_ctx_param_list_st {
  OSSL_PARAM * pad;
  OSSL_PARAM * num;
  OSSL_PARAM * bits;
  OSSL_PARAM * tlsvers;
  OSSL_PARAM * tlsmacsize;
  OSSL_PARAM * keylen;
};

c_proto int ossl_cipher_common_get_params(const struct ossl_cipher_get_param_list_st * p, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto int ossl_cipher_common_get_ctx_params(PROV_CIPHER_CTX * ctx, const struct ossl_cipher_get_ctx_param_list_st * p);

c_proto int ossl_cipher_common_set_ctx_params(PROV_CIPHER_CTX * ctx, const struct ossl_cipher_set_ctx_param_list_st * p);

c_proto int ossl_cipher_generic_initiv(PROV_CIPHER_CTX * ctx, const unsigned char * iv, size_t ivlen);

c_proto size_t ossl_cipher_fillblock(unsigned char * buf, size_t * buflen, size_t blocksize, const unsigned char * * in, size_t * inlen);

c_proto int ossl_cipher_trailingdata(unsigned char * buf, size_t * buflen, size_t blocksize, const unsigned char * * in, size_t * inlen);

c_proto void ossl_cipher_padblock(unsigned char * buf, size_t * buflen, size_t blocksize);

c_proto int ossl_cipher_unpadblock(unsigned char * buf, size_t * buflen, size_t blocksize);

c_proto int ossl_cipher_tlsunpadblock(OSSL_LIB_CTX * libctx, unsigned int tlsversion, unsigned char * buf, size_t * buflen, size_t blocksize, unsigned char * * mac, int * alloced, size_t macsize, int aead);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_fn static inline int ossl_param_is_empty(const OSSL_PARAM * params) {
  return params == ((void *)0) || params->key == ((void *)0);
}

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

c_typedef struct prov_skey_st PROV_SKEY;

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ossl_cipher_generic_get_params_list[11] = {
  { (("mode")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("blocksize")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("aead")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("custom-iv")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("cts")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("tls-multi")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) },
  { (("has-randkey")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("encrypt-then-mac")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int ossl_cipher_generic_get_params_decoder(const OSSL_PARAM * p, struct ossl_cipher_get_param_list_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead ? 4007 : s == OSSL_CIPHER_PARAM_block_size ? 3368 : s == OSSL_CIPHER_PARAM_cts ? 4047 : s == OSSL_CIPHER_PARAM_custom_iv ? 3378 : s == OSSL_CIPHER_PARAM_encrypt_then_mac ? 1271 : s == OSSL_CIPHER_PARAM_has_rand_key ? 2816 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_mode ? 934 : s == OSSL_CIPHER_PARAM_tls1_multiblock ? 3388 : -1) {
        default:
          break;
        case 4007:
          goto ossl_cipher_param_aead;
        case 3368:
          goto ossl_cipher_param_block_size;
        case 4047:
          goto ossl_cipher_param_cts;
        case 3378:
          goto ossl_cipher_param_custom_iv;
        case 1271:
          goto ossl_cipher_param_encrypt_then_mac;
        case 2816:
          goto ossl_cipher_param_has_rand_key;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 934:
          goto ossl_cipher_param_mode;
        case 3388:
          goto ossl_cipher_param_tls1_multiblock;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        if (__builtin_expect(!!(strcmp("ead", s + 1) == 0), 1)) {
          ossl_cipher_param_aead:
          if (__builtin_expect(!!(r->aead != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 104, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->aead = (OSSL_PARAM *)p;
        }
      break;
      case 'b':
        if (__builtin_expect(!!(strcmp("locksize", s + 1) == 0), 1)) {
          ossl_cipher_param_block_size:
          if (__builtin_expect(!!(r->bsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 116, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bsize = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        switch (s[1]) {
        default:
          break;
        case 't':
          if (__builtin_expect(!!(strcmp("s", s + 2) == 0), 1)) {
            ossl_cipher_param_cts:
            if (__builtin_expect(!!(r->cts != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 132, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->cts = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("stom-iv", s + 2) == 0), 1)) {
            ossl_cipher_param_custom_iv:
            if (__builtin_expect(!!(r->custiv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 144, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->custiv = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncrypt-then-mac", s + 1) == 0), 1)) {
          ossl_cipher_param_encrypt_then_mac:
          if (__builtin_expect(!!(r->etm != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 157, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->etm = (OSSL_PARAM *)p;
        }
      break;
      case 'h':
        if (__builtin_expect(!!(strcmp("as-randkey", s + 1) == 0), 1)) {
          ossl_cipher_param_has_rand_key:
          if (__builtin_expect(!!(r->rand != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 169, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->rand = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 181, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 193, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ode", s + 1) == 0), 1)) {
          ossl_cipher_param_mode:
          if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 205, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mode = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ls-multi", s + 1) == 0), 1)) {
          ossl_cipher_param_tls1_multiblock:
          if (__builtin_expect(!!(r->mb != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 217, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mb = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cipher_generic_get_ctx_params_list[8] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("padding")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("num")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("updated-iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tls-mac")), (7), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int cipher_generic_get_ctx_params_decoder(const OSSL_PARAM * p, struct ossl_cipher_get_ctx_param_list_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_iv ? 3146 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_num ? 4051 : s == OSSL_CIPHER_PARAM_padding ? 2263 : s == OSSL_CIPHER_PARAM_tls_mac ? 3690 : s == OSSL_CIPHER_PARAM_updated_iv ? 3138 : -1) {
        default:
          break;
        case 3146:
          goto ossl_cipher_param_iv;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 4051:
          goto ossl_cipher_param_num;
        case 2263:
          goto ossl_cipher_param_padding;
        case 3690:
          goto ossl_cipher_param_tls_mac;
        case 3138:
          goto ossl_cipher_param_updated_iv;
        }
      switch (s[0]) {
      default:
        break;
      case 'f':
        break;
      case 'i':
        switch (s[1]) {
        default:
          break;
        case 'v':
          switch (s[2]) {
          default:
            break;
          case 'l':
            if (__builtin_expect(!!(strcmp("en", s + 3) == 0), 1)) {
              ossl_cipher_param_ivlen:
              if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 327, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->ivlen = (OSSL_PARAM *)p;
            }
          break;
          case '\x00':
            ossl_cipher_param_iv:
            if (__builtin_expect(!!(r->iv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 338, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->iv = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 351, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 'n':
        if (__builtin_expect(!!(strcmp("um", s + 1) == 0), 1)) {
          ossl_cipher_param_num:
          if (__builtin_expect(!!(r->num != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 363, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->num = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("adding", s + 1) == 0), 1)) {
          ossl_cipher_param_padding:
          if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 375, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pad = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ls-mac", s + 1) == 0), 1)) {
          ossl_cipher_param_tls_mac:
          if (__builtin_expect(!!(r->tlsmac != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 387, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->tlsmac = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("pdated-iv", s + 1) == 0), 1)) {
          ossl_cipher_param_updated_iv:
          if (__builtin_expect(!!(r->updiv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 399, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->updiv = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cipher_generic_set_ctx_params_list[6] = { { (("padding")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("num")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("use-bits")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls-version")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls-mac-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int cipher_generic_set_ctx_params_decoder(const OSSL_PARAM * p, struct ossl_cipher_set_ctx_param_list_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_num ? 4051 : s == OSSL_CIPHER_PARAM_padding ? 2263 : s == OSSL_CIPHER_PARAM_tls_mac_size ? 2585 : s == OSSL_CIPHER_PARAM_tls_version ? 2828 : s == OSSL_CIPHER_PARAM_use_bits ? 3564 : -1) {
        default:
          break;
        case 4051:
          goto ossl_cipher_param_num;
        case 2263:
          goto ossl_cipher_param_padding;
        case 2585:
          goto ossl_cipher_param_tls_mac_size;
        case 2828:
          goto ossl_cipher_param_tls_version;
        case 3564:
          goto ossl_cipher_param_use_bits;
        }
      switch (s[0]) {
      default:
        break;
      case 'n':
        if (__builtin_expect(!!(strcmp("um", s + 1) == 0), 1)) {
          ossl_cipher_param_num:
          if (__builtin_expect(!!(r->num != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 471, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->num = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("adding", s + 1) == 0), 1)) {
          ossl_cipher_param_padding:
          if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 483, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              case 'm':
                if (__builtin_expect(!!(strcmp("ac-size", s + 5) == 0), 1)) {
                  ossl_cipher_param_tls_mac_size:
                  if (__builtin_expect(!!(r->tlsmacsize != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 511, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->tlsmacsize = (OSSL_PARAM *)p;
                }
              break;
              case 'v':
                if (__builtin_expect(!!(strcmp("ersion", s + 5) == 0), 1)) {
                  ossl_cipher_param_tls_version:
                  if (__builtin_expect(!!(r->tlsvers != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 523, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->tlsvers = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-bits", s + 1) == 0), 1)) {
          ossl_cipher_param_use_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 539, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cipher_var_keylen_set_ctx_params_list[7] = { { (("padding")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("num")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("use-bits")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls-version")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls-mac-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int cipher_var_keylen_set_ctx_params_decoder(const OSSL_PARAM * p, struct ossl_cipher_set_ctx_param_list_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_num ? 4051 : s == OSSL_CIPHER_PARAM_padding ? 2263 : s == OSSL_CIPHER_PARAM_tls_mac_size ? 2585 : s == OSSL_CIPHER_PARAM_tls_version ? 2828 : s == OSSL_CIPHER_PARAM_use_bits ? 3564 : -1) {
        default:
          break;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 4051:
          goto ossl_cipher_param_num;
        case 2263:
          goto ossl_cipher_param_padding;
        case 2585:
          goto ossl_cipher_param_tls_mac_size;
        case 2828:
          goto ossl_cipher_param_tls_version;
        case 3564:
          goto ossl_cipher_param_use_bits;
        }
      switch (s[0]) {
      default:
        break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 616, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 'n':
        if (__builtin_expect(!!(strcmp("um", s + 1) == 0), 1)) {
          ossl_cipher_param_num:
          if (__builtin_expect(!!(r->num != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 628, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->num = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("adding", s + 1) == 0), 1)) {
          ossl_cipher_param_padding:
          if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 640, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
              case 'm':
                if (__builtin_expect(!!(strcmp("ac-size", s + 5) == 0), 1)) {
                  ossl_cipher_param_tls_mac_size:
                  if (__builtin_expect(!!(r->tlsmacsize != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 668, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->tlsmacsize = (OSSL_PARAM *)p;
                }
              break;
              case 'v':
                if (__builtin_expect(!!(strcmp("ersion", s + 5) == 0), 1)) {
                  ossl_cipher_param_tls_version:
                  if (__builtin_expect(!!(r->tlsvers != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 680, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->tlsvers = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-bits", s + 1) == 0), 1)) {
          ossl_cipher_param_use_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/ciphercommon.inc", 696, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_fn const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * provctx) {
  return ossl_cipher_generic_get_params_list;
}

c_fn int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits) {
  struct ossl_cipher_get_param_list_st p;
  if (!ossl_cipher_generic_get_params_decoder(params, &p))
    return 0;
  return ossl_cipher_common_get_params(&p, md, flags, kbits, blkbits, ivbits);
}

c_fn int ossl_cipher_common_get_params(const struct ossl_cipher_get_param_list_st * p, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits) {
  if (p->mode != ((void *)0) && !OSSL_PARAM_set_uint(p->mode, md)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 59, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->aead != ((void *)0) && !OSSL_PARAM_set_int(p->aead, (flags & 1) != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 64, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->custiv != ((void *)0) && !OSSL_PARAM_set_int(p->custiv, (flags & 2) != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 70, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->cts != ((void *)0) && !OSSL_PARAM_set_int(p->cts, (flags & 4) != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 75, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->mb != ((void *)0) && !OSSL_PARAM_set_int(p->mb, (flags & 8) != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 81, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->rand != ((void *)0) && !OSSL_PARAM_set_int(p->rand, (flags & 16) != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 87, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->etm != ((void *)0) && !OSSL_PARAM_set_int(p->etm, (flags & 268435456) != 0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 93, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p->keylen, kbits / 8)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 98, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->bsize != ((void *)0) && !OSSL_PARAM_set_size_t(p->bsize, blkbits / 8)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 103, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p->ivlen, ivbits / 8)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 108, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn const OSSL_PARAM * ossl_cipher_generic_gettable_ctx_params(void * cctx, void * provctx) {
  return cipher_generic_get_ctx_params_list;
}

c_fn const OSSL_PARAM * ossl_cipher_generic_settable_ctx_params(void * cctx, void * provctx) {
  return cipher_generic_set_ctx_params_list;
}

c_fn const OSSL_PARAM * ossl_cipher_var_keylen_settable_ctx_params(void * cctx, void * provctx) {
  return cipher_var_keylen_set_ctx_params_list;
}

c_fn int ossl_cipher_var_keylen_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  struct ossl_cipher_set_ctx_param_list_st p;
  if (ctx == ((void *)0) || !cipher_var_keylen_set_ctx_params_decoder(params, &p))
    return 0;
  return ossl_cipher_common_set_ctx_params(ctx, &p);
}

c_fn void ossl_cipher_generic_reset_ctx(PROV_CIPHER_CTX * ctx) {
  if (ctx != ((void *)0) && ctx->alloced) {
    CRYPTO_free(ctx->tlsmac, "providers/implementations/ciphers/ciphercommon.c", 146);
    ctx->alloced = 0;
    ctx->tlsmac = ((void *)0);
  }
}

c_fn int ossl_cipher_generic_dupctx_tlsmac(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src) {
  if (src->tlsmac != ((void *)0) && src->alloced) {
    dst->tlsmac = CRYPTO_memdup((src->tlsmac), src->tlsmacsize, "providers/implementations/ciphers/ciphercommon.c", 162);
    if (dst->tlsmac == ((void *)0)) {
      dst->alloced = 0;
      return 0;
    }
  }
  return 1;
}

c_fn static int cipher_generic_init_internal(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params, int enc) {
  ctx->num = 0;
  ctx->bufsz = 0;
  ctx->updated = 0;
  ctx->enc = enc ? 1 : 0;
  if (!ossl_prov_is_running())
    return 0;
  if (iv != ((void *)0) && ctx->mode != 1) {
    if (!ossl_cipher_generic_initiv(ctx, iv, ivlen))
      return 0;
  }
  if (iv == ((void *)0) && ctx->iv_set && (ctx->mode == 2 || ctx->mode == 3 || ctx->mode == 4))
    memcpy(ctx->iv, ctx->oiv, ctx->ivlen);
  if (key != ((void *)0)) {
    if (ctx->variable_keylength == 0) {
      if (keylen != ctx->keylen) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 198, __func__), ERR_set_error)((57), (105), ((void *)0));
        return 0;
      }
    } else {
      ctx->keylen = keylen;
    }
    if (!ctx->hw->init(ctx, key, ctx->keylen))
      return 0;
    ctx->key_set = 1;
  }
  return ossl_cipher_generic_set_ctx_params(ctx, params);
}

c_fn int ossl_cipher_generic_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return cipher_generic_init_internal((PROV_CIPHER_CTX *)vctx, key, keylen, iv, ivlen, params, 1);
}

c_fn int ossl_cipher_generic_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return cipher_generic_init_internal((PROV_CIPHER_CTX *)vctx, key, keylen, iv, ivlen, params, 0);
}

c_fn int ossl_cipher_generic_skey_einit(void * vctx, void * skeydata, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  PROV_SKEY * key = skeydata;
  return cipher_generic_init_internal((PROV_CIPHER_CTX *)vctx, key->data, key->length, iv, ivlen, params, 1);
}

c_fn int ossl_cipher_generic_skey_dinit(void * vctx, void * skeydata, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  PROV_SKEY * key = skeydata;
  return cipher_generic_init_internal((PROV_CIPHER_CTX *)vctx, key->data, key->length, iv, ivlen, params, 0);
}

c_fn int ossl_cipher_generic_block_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  size_t outlint = 0;
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  size_t blksz = ctx->blocksize;
  size_t nextblocks;
  if (!ctx->key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 262, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (ctx->tlsversion > 0) {
    if (in == ((void *)0) || in != out || outsize < inl || !ctx->pad) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 277, __func__), ERR_set_error)((57), (102), ((void *)0));
      return 0;
    }
    if (ctx->enc) {
      unsigned char padval;
      size_t padnum;
      size_t loop;
      padnum = blksz - (inl % blksz);
      if (outsize < inl + padnum) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 290, __func__), ERR_set_error)((57), (102), ((void *)0));
        return 0;
      }
      if (padnum > 256) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 295, __func__), ERR_set_error)((57), (102), ((void *)0));
        return 0;
      }
      padval = (unsigned char)(padnum - 1);
      for (loop = inl; loop < inl + padnum; loop++)
        out[loop] = padval;
      inl += padnum;
    }
    if ((inl % blksz) != 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 306, __func__), ERR_set_error)((57), (102), ((void *)0));
      return 0;
    }
    if (!ctx->hw->cipher(ctx, out, in, inl)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 312, __func__), ERR_set_error)((57), (102), ((void *)0));
      return 0;
    }
    if (ctx->alloced) {
      CRYPTO_free(ctx->tlsmac, "providers/implementations/ciphers/ciphercommon.c", 317);
      ctx->alloced = 0;
      ctx->tlsmac = ((void *)0);
    }
    *outl = inl;
    if (!ctx->enc && !ossl_cipher_tlsunpadblock(ctx->libctx, ctx->tlsversion, out, outl, blksz, &ctx->tlsmac, &ctx->alloced, ctx->tlsmacsize, 0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 329, __func__), ERR_set_error)((57), (102), ((void *)0));
      return 0;
    }
    return 1;
  }
  if (ctx->bufsz != 0)
    nextblocks = ossl_cipher_fillblock(ctx->buf, &ctx->bufsz, blksz, &in, &inl);
  else
    nextblocks = inl & ~(blksz - 1);
  if (ctx->bufsz == blksz && (ctx->enc || inl > 0 || !ctx->pad)) {
    if (outsize < blksz) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 348, __func__), ERR_set_error)((57), (106), ((void *)0));
      return 0;
    }
    if (!ctx->hw->cipher(ctx, out, ctx->buf, blksz)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 352, __func__), ERR_set_error)((57), (102), ((void *)0));
      return 0;
    }
    ctx->bufsz = 0;
    outlint = blksz;
    out += blksz;
  }
  if (nextblocks > 0) {
    if (!ctx->enc && ctx->pad && nextblocks == inl) {
      if (!__builtin_expect(!!((inl >= blksz) != 0), 1)) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 362, __func__), ERR_set_error)((57), (106), ((void *)0));
        return 0;
      }
      nextblocks -= blksz;
    }
    outlint += nextblocks;
    if (outsize < outlint) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 369, __func__), ERR_set_error)((57), (106), ((void *)0));
      return 0;
    }
  }
  if (nextblocks > 0) {
    if (!ctx->hw->cipher(ctx, out, in, nextblocks)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 375, __func__), ERR_set_error)((57), (102), ((void *)0));
      return 0;
    }
    in += nextblocks;
    inl -= nextblocks;
  }
  if (inl != 0 && !ossl_cipher_trailingdata(ctx->buf, &ctx->bufsz, blksz, &in, &inl)) {
    return 0;
  }
  *outl = outlint;
  return inl == 0;
}

c_fn int ossl_cipher_generic_block_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  size_t blksz = ctx->blocksize;
  if (!ossl_prov_is_running())
    return 0;
  if (!ctx->key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 401, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (ctx->tlsversion > 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 407, __func__), ERR_set_error)((57), (102), ((void *)0));
    return 0;
  }
  if (ctx->enc) {
    if (ctx->pad) {
      ossl_cipher_padblock(ctx->buf, &ctx->bufsz, blksz);
    } else
      if (ctx->bufsz == 0) {
        *outl = 0;
        return 1;
      } else
        if (ctx->bufsz != blksz) {
          (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 418, __func__), ERR_set_error)((57), (107), ((void *)0));
          return 0;
        }
    if (outsize < blksz) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 423, __func__), ERR_set_error)((57), (106), ((void *)0));
      return 0;
    }
    if (!ctx->hw->cipher(ctx, out, ctx->buf, blksz)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 427, __func__), ERR_set_error)((57), (102), ((void *)0));
      return 0;
    }
    ctx->bufsz = 0;
    *outl = blksz;
    return 1;
  }
  if (ctx->bufsz != blksz) {
    if (ctx->bufsz == 0 && !ctx->pad) {
      *outl = 0;
      return 1;
    }
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 441, __func__), ERR_set_error)((57), (107), ((void *)0));
    return 0;
  }
  if (!ctx->hw->cipher(ctx, ctx->buf, ctx->buf, blksz)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 446, __func__), ERR_set_error)((57), (102), ((void *)0));
    return 0;
  }
  if (ctx->pad && !ossl_cipher_unpadblock(ctx->buf, &ctx->bufsz, blksz)) {
    return 0;
  }
  if (outsize < ctx->bufsz) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 456, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  memcpy(out, ctx->buf, ctx->bufsz);
  *outl = ctx->bufsz;
  ctx->bufsz = 0;
  return 1;
}

c_fn int ossl_cipher_generic_stream_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  if (!ctx->key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 472, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (inl == 0) {
    *outl = 0;
    return 1;
  }
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 482, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!ctx->hw->cipher(ctx, out, in, inl)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 487, __func__), ERR_set_error)((57), (102), ((void *)0));
    return 0;
  }
  *outl = inl;
  if (!ctx->enc && ctx->tlsversion > 0) {
    if (ctx->removetlspad) {
      if (!__builtin_expect(!!((*outl >= (size_t)(out[inl - 1] + 1)) != 0), 1))
        return 0;
      *outl -= out[inl - 1] + 1;
    }
    if (!__builtin_expect(!!((*outl >= ctx->removetlsfixed) != 0), 1))
      return 0;
    *outl -= ctx->removetlsfixed;
    if (ctx->tlsmacsize > 0) {
      if (*outl < ctx->tlsmacsize)
        return 0;
      ctx->tlsmac = out + *outl - ctx->tlsmacsize;
      *outl -= ctx->tlsmacsize;
    }
  }
  return 1;
}

c_fn int ossl_cipher_generic_stream_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (!ctx->key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 536, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  *outl = 0;
  return 1;
}

c_fn int ossl_cipher_generic_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  if (!ctx->key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 554, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 559, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!ctx->hw->cipher(ctx, out, in, inl)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 564, __func__), ERR_set_error)((57), (102), ((void *)0));
    return 0;
  }
  *outl = inl;
  return 1;
}

c_fn int ossl_cipher_common_get_ctx_params(PROV_CIPHER_CTX * ctx, const struct ossl_cipher_get_ctx_param_list_st * p) {
  if (p->ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p->ivlen, ctx->ivlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 575, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->pad != ((void *)0) && !OSSL_PARAM_set_uint(p->pad, ctx->pad)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 580, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->iv != ((void *)0) && !OSSL_PARAM_set_octet_string_or_ptr(p->iv, ctx->oiv, ctx->ivlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 586, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->updiv != ((void *)0) && !OSSL_PARAM_set_octet_string_or_ptr(p->updiv, ctx->iv, ctx->ivlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 592, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->num != ((void *)0) && !OSSL_PARAM_set_uint(p->num, ctx->num)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 597, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p->keylen, ctx->keylen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 602, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p->tlsmac != ((void *)0) && !OSSL_PARAM_set_octet_ptr(p->tlsmac, ctx->tlsmac, ctx->tlsmacsize)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 608, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ossl_cipher_generic_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  struct ossl_cipher_get_ctx_param_list_st p;
  if (ctx == ((void *)0) || !cipher_generic_get_ctx_params_decoder(params, &p))
    return 0;
  return ossl_cipher_common_get_ctx_params(ctx, &p);
}

c_fn int ossl_cipher_common_set_ctx_params(PROV_CIPHER_CTX * ctx, const struct ossl_cipher_set_ctx_param_list_st * p) {
  if (p->pad != ((void *)0)) {
    unsigned int pad;
    if (!OSSL_PARAM_get_uint(p->pad, &pad)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 630, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    ctx->pad = pad ? 1 : 0;
  }
  if (p->bits != ((void *)0)) {
    unsigned int bits;
    if (!OSSL_PARAM_get_uint(p->bits, &bits)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 640, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    ctx->use_bits = bits ? 1 : 0;
  }
  if (p->tlsvers != ((void *)0)) {
    if (!OSSL_PARAM_get_uint(p->tlsvers, &ctx->tlsversion)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 648, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
  }
  if (p->tlsmacsize != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p->tlsmacsize, &ctx->tlsmacsize)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 655, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
  }
  if (p->num != ((void *)0)) {
    unsigned int num;
    if (!OSSL_PARAM_get_uint(p->num, &num)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 664, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (ctx->blocksize > 0 && num >= (unsigned int)ctx->blocksize) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 668, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    ctx->num = num;
  }
  if (p->keylen != ((void *)0)) {
    size_t keylen;
    if (!OSSL_PARAM_get_size_t(p->keylen, &keylen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 678, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (ctx->keylen != keylen) {
      ctx->keylen = keylen;
      ctx->key_set = 0;
    }
  }
  return 1;
}

c_fn int ossl_cipher_generic_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  struct ossl_cipher_set_ctx_param_list_st p;
  if (ossl_param_is_empty(params))
    return 1;
  if (ctx == ((void *)0) || !cipher_generic_set_ctx_params_decoder(params, &p))
    return 0;
  return ossl_cipher_common_set_ctx_params(ctx, &p);
}

c_fn int ossl_cipher_generic_initiv(PROV_CIPHER_CTX * ctx, const unsigned char * iv, size_t ivlen) {
  if (ivlen != ctx->ivlen || ivlen > (sizeof((ctx->iv)))) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon.c", 707, __func__), ERR_set_error)((57), (109), ((void *)0));
    return 0;
  }
  ctx->iv_set = 1;
  memcpy(ctx->iv, iv, ivlen);
  memcpy(ctx->oiv, iv, ivlen);
  return 1;
}

c_fn void ossl_cipher_generic_initkey(void * vctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags, const PROV_CIPHER_HW * hw, void * provctx) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  if ((flags & 512) != 0)
    ctx->inverse_cipher = 1;
  if ((flags & 256) != 0)
    ctx->variable_keylength = 1;
  ctx->pad = 1;
  ctx->keylen = ((kbits) / 8);
  ctx->ivlen = ((ivbits) / 8);
  ctx->hw = hw;
  ctx->mode = mode;
  ctx->blocksize = blkbits / 8;
  if (provctx != ((void *)0))
    ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.Ciphercommon
