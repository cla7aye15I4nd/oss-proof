import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherTdesCommon

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_tdes_common.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_global extern const char *const OSSL_CIPHER_PARAM_aead;

c_global extern const char *const OSSL_CIPHER_PARAM_block_size;

c_global extern const char *const OSSL_CIPHER_PARAM_cts;

c_global extern const char *const OSSL_CIPHER_PARAM_custom_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_decrypt_only;

c_global extern const char *const OSSL_CIPHER_PARAM_encrypt_then_mac;

c_global extern const char *const OSSL_CIPHER_PARAM_has_rand_key;

c_global extern const char *const OSSL_CIPHER_PARAM_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_mode;

c_global extern const char *const OSSL_CIPHER_PARAM_num;

c_global extern const char *const OSSL_CIPHER_PARAM_padding;

c_global extern const char *const OSSL_CIPHER_PARAM_random_key;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_mac;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_mac_size;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_version;

c_global extern const char *const OSSL_CIPHER_PARAM_updated_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_use_bits;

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

c_proto void ossl_cipher_generic_reset_ctx(PROV_CIPHER_CTX * ctx);

c_proto void ossl_cipher_generic_initkey(void * vctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags, const PROV_CIPHER_HW * hw, void * provctx);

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

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_proto extern void DES_set_odd_parity(DES_cblock * key);

c_struct prov_tdes_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    DES_key_schedule ks[3];
  } tks;
  union {
    void (*cbc)(const void *, void *, size_t, const DES_key_schedule *, unsigned char *);
  } tstream;
};

c_typedef struct prov_tdes_ctx_st PROV_TDES_CTX;

c_proto int ossl_tdes_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto int ossl_prov_is_running(void);

c_struct tdes_get_param_list_st {
  struct ossl_cipher_get_param_list_st common;
  OSSL_PARAM * decrypt;
};

c_struct tdes_get_ctx_param_list_st {
  struct ossl_cipher_get_ctx_param_list_st common;
  OSSL_PARAM * rand;
};

c_struct tdes_set_ctx_param_list_st {
  struct ossl_cipher_set_ctx_param_list_st common;
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM tdes_get_params_list[12] = {
  { (("mode")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("blocksize")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("aead")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("custom-iv")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("cts")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("tls-multi")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) },
  { (("has-randkey")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("encrypt-then-mac")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("decrypt-only")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int tdes_get_params_decoder(const OSSL_PARAM * p, struct tdes_get_param_list_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead ? 4007 : s == OSSL_CIPHER_PARAM_block_size ? 3368 : s == OSSL_CIPHER_PARAM_cts ? 4047 : s == OSSL_CIPHER_PARAM_custom_iv ? 3378 : s == OSSL_CIPHER_PARAM_decrypt_only ? 2559 : s == OSSL_CIPHER_PARAM_encrypt_then_mac ? 1271 : s == OSSL_CIPHER_PARAM_has_rand_key ? 2816 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_mode ? 934 : s == OSSL_CIPHER_PARAM_tls1_multiblock ? 3388 : -1) {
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
        case 2559:
          goto ossl_cipher_param_decrypt_only;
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
          if (__builtin_expect(!!(r->common.aead != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 109, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.aead = (OSSL_PARAM *)p;
        }
      break;
      case 'b':
        if (__builtin_expect(!!(strcmp("locksize", s + 1) == 0), 1)) {
          ossl_cipher_param_block_size:
          if (__builtin_expect(!!(r->common.bsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 121, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.bsize = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        switch (s[1]) {
        default:
          break;
        case 't':
          if (__builtin_expect(!!(strcmp("s", s + 2) == 0), 1)) {
            ossl_cipher_param_cts:
            if (__builtin_expect(!!(r->common.cts != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 137, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->common.cts = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("stom-iv", s + 2) == 0), 1)) {
            ossl_cipher_param_custom_iv:
            if (__builtin_expect(!!(r->common.custiv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 149, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->common.custiv = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecrypt-only", s + 1) == 0), 1)) {
          ossl_cipher_param_decrypt_only:
          if (__builtin_expect(!!(r->decrypt != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 162, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decrypt = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncrypt-then-mac", s + 1) == 0), 1)) {
          ossl_cipher_param_encrypt_then_mac:
          if (__builtin_expect(!!(r->common.etm != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 174, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.etm = (OSSL_PARAM *)p;
        }
      break;
      case 'h':
        if (__builtin_expect(!!(strcmp("as-randkey", s + 1) == 0), 1)) {
          ossl_cipher_param_has_rand_key:
          if (__builtin_expect(!!(r->common.rand != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 186, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.rand = (OSSL_PARAM *)p;
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_ivlen:
          if (__builtin_expect(!!(r->common.ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 198, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->common.keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 210, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.keylen = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ode", s + 1) == 0), 1)) {
          ossl_cipher_param_mode:
          if (__builtin_expect(!!(r->common.mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 222, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.mode = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ls-multi", s + 1) == 0), 1)) {
          ossl_cipher_param_tls1_multiblock:
          if (__builtin_expect(!!(r->common.mb != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 234, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.mb = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM tdes_get_ctx_params_list[9] = {
  { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("padding")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("num")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("updated-iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tls-mac")), (7), ((((void *)0))), (0), ((size_t)-1) }, { (("randkey")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int tdes_get_ctx_params_decoder(const OSSL_PARAM * p, struct tdes_get_ctx_param_list_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_iv ? 3146 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_num ? 4051 : s == OSSL_CIPHER_PARAM_padding ? 2263 : s == OSSL_CIPHER_PARAM_random_key ? 2820 : s == OSSL_CIPHER_PARAM_tls_mac ? 3690 : s == OSSL_CIPHER_PARAM_updated_iv ? 3138 : -1) {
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
        case 2820:
          goto ossl_cipher_param_random_key;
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
              if (__builtin_expect(!!(r->common.ivlen != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 356, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->common.ivlen = (OSSL_PARAM *)p;
            }
          break;
          case '\x00':
            ossl_cipher_param_iv:
            if (__builtin_expect(!!(r->common.iv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 367, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
          r->common.iv = (OSSL_PARAM *)p;
          }
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->common.keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 380, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.keylen = (OSSL_PARAM *)p;
        }
      break;
      case 'n':
        if (__builtin_expect(!!(strcmp("um", s + 1) == 0), 1)) {
          ossl_cipher_param_num:
          if (__builtin_expect(!!(r->common.num != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 392, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.num = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("adding", s + 1) == 0), 1)) {
          ossl_cipher_param_padding:
          if (__builtin_expect(!!(r->common.pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 404, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.pad = (OSSL_PARAM *)p;
        }
      break;
      case 'r':
        if (__builtin_expect(!!(strcmp("andkey", s + 1) == 0), 1)) {
          ossl_cipher_param_random_key:
          if (__builtin_expect(!!(r->rand != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 416, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->rand = (OSSL_PARAM *)p;
        }
      break;
      case 't':
        if (__builtin_expect(!!(strcmp("ls-mac", s + 1) == 0), 1)) {
          ossl_cipher_param_tls_mac:
          if (__builtin_expect(!!(r->common.tlsmac != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 428, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.tlsmac = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("pdated-iv", s + 1) == 0), 1)) {
          ossl_cipher_param_updated_iv:
          if (__builtin_expect(!!(r->common.updiv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 440, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.updiv = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM tdes_set_ctx_params_list[6] = { { (("padding")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("num")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("use-bits")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls-version")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls-mac-size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int tdes_set_ctx_params_decoder(const OSSL_PARAM * p, struct tdes_set_ctx_param_list_st * r) {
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
      case 'e':
        break;
      case 'n':
        if (__builtin_expect(!!(strcmp("um", s + 1) == 0), 1)) {
          ossl_cipher_param_num:
          if (__builtin_expect(!!(r->common.num != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 539, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.num = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("adding", s + 1) == 0), 1)) {
          ossl_cipher_param_padding:
          if (__builtin_expect(!!(r->common.pad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 551, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.pad = (OSSL_PARAM *)p;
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
                  if (__builtin_expect(!!(r->common.tlsmacsize != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 579, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->common.tlsmacsize = (OSSL_PARAM *)p;
                }
              break;
              case 'v':
                if (__builtin_expect(!!(strcmp("ersion", s + 5) == 0), 1)) {
                  ossl_cipher_param_tls_version:
                  if (__builtin_expect(!!(r->common.tlsvers != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 591, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->common.tlsvers = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-bits", s + 1) == 0), 1)) {
          ossl_cipher_param_use_bits:
          if (__builtin_expect(!!(r->common.bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_tdes.inc", 607, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->common.bits = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_fn void * ossl_tdes_newctx(void * provctx, int mode, size_t kbits, size_t blkbits, size_t ivbits, uint64_t flags, const PROV_CIPHER_HW * hw) {
  PROV_TDES_CTX * tctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  tctx = CRYPTO_zalloc((sizeof((*tctx))), "providers/implementations/ciphers/cipher_tdes_common.c", 56);
  if (tctx != ((void *)0)) {
    ossl_cipher_generic_initkey(tctx, kbits, blkbits, ivbits, mode, flags, hw, provctx);
  }
  return tctx;
}

c_fn void * ossl_tdes_dupctx(void * ctx) {
  PROV_TDES_CTX * in = (PROV_TDES_CTX *)ctx;
  PROV_TDES_CTX * ret;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ret = CRYPTO_malloc((sizeof((*ret))), "providers/implementations/ciphers/cipher_tdes_common.c", 73);
  if (ret == ((void *)0))
    return ((void *)0);
  in->base.hw->copyctx(&ret->base, &in->base);
  return ret;
}

c_fn void ossl_tdes_freectx(void * vctx) {
  PROV_TDES_CTX * ctx = (PROV_TDES_CTX *)vctx;
  ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_tdes_common.c", 87);
}

c_fn static int tdes_init(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params, int enc) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  if (!ossl_prov_is_running())
    return 0;
  ctx->num = 0;
  ctx->bufsz = 0;
  ctx->enc = enc;
  if (iv != ((void *)0)) {
    if (!ossl_cipher_generic_initiv(ctx, iv, ivlen))
      return 0;
  } else
    if (ctx->iv_set && (ctx->mode == 2 || ctx->mode == 3 || ctx->mode == 4)) {
      memcpy(ctx->iv, ctx->oiv, ctx->ivlen);
    }
  if (key != ((void *)0)) {
    if (keylen != ctx->keylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_tdes_common.c", 129, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    if (!ctx->hw->init(ctx, key, ctx->keylen))
      return 0;
    ctx->key_set = 1;
  }
  if (!ossl_tdes_set_ctx_params(ctx, params))
    return 0;
  return 1;
}

c_fn int ossl_tdes_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return tdes_init(vctx, key, keylen, iv, ivlen, params, 1);
}

c_fn int ossl_tdes_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return tdes_init(vctx, key, keylen, iv, ivlen, params, 0);
}

c_fn static int tdes_generatekey(PROV_CIPHER_CTX * ctx, void * ptr) {
  DES_cblock * deskey = ptr;
  size_t kl = ctx->keylen;
  if (kl == 0 || RAND_priv_bytes_ex(ctx->libctx, ptr, kl, 0) <= 0)
    return 0;
  DES_set_odd_parity(deskey);
  if (kl >= 16) {
    DES_set_odd_parity(deskey + 1);
    if (kl >= 24)
      DES_set_odd_parity(deskey + 2);
  }
  return 1;
}

c_fn const OSSL_PARAM * ossl_tdes_gettable_ctx_params(void * cctx, void * provctx) {
  return tdes_get_ctx_params_list;
}

c_fn int ossl_tdes_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
  struct tdes_get_ctx_param_list_st p;
  if (ctx == ((void *)0) || !tdes_get_ctx_params_decoder(params, &p))
    return 0;
  if (!ossl_cipher_common_get_ctx_params(ctx, &p.common))
    return 0;
  if (p.rand != ((void *)0) && !tdes_generatekey(ctx, p.rand->data)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_tdes_common.c", 193, __func__), ERR_set_error)((57), (121), ((void *)0));
    return 0;
  }
  if (!1)
    return 0;
  return 1;
}

c_fn const OSSL_PARAM * ossl_tdes_settable_ctx_params(void * cctx, void * provctx) {
  return tdes_set_ctx_params_list;
}

c_fn int ossl_tdes_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_TDES_CTX * ctx = (PROV_TDES_CTX *)vctx;
  struct tdes_set_ctx_param_list_st p;
  if (ctx == ((void *)0) || !tdes_set_ctx_params_decoder(params, &p))
    return 0;
  if (!1)
    return 0;
  return ossl_cipher_common_set_ctx_params(&ctx->base, &p.common);
}

c_fn const OSSL_PARAM * ossl_tdes_gettable_params(void * provctx) {
  return tdes_get_params_list;
}

c_fn int ossl_tdes_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits) {
  const int decrypt_only = 0;
  struct tdes_get_param_list_st p;
  if (!tdes_get_params_decoder(params, &p))
    return 0;
  if (p.decrypt != ((void *)0) && !OSSL_PARAM_set_int(p.decrypt, decrypt_only)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_tdes_common.c", 239, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return ossl_cipher_common_get_params(&p.common, md, flags, kbits, blkbits, ivbits);
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherTdesCommon
