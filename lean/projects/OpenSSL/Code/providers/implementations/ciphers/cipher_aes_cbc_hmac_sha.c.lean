import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesCbcHmacSha

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_octet_string_or_ptr(OSSL_PARAM * p, const void * val, size_t len);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_global extern const char *const OSSL_CIPHER_PARAM_aead_mac_key;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_tls1_aad_pad;

c_global extern const char *const OSSL_CIPHER_PARAM_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_aad;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_aad_packlen;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_enc;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_enc_in;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_enc_len;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_interleave;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_max_bufsize;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock_max_send_fragment;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_version;

c_global extern const char *const OSSL_CIPHER_PARAM_updated_iv;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef struct {
  unsigned char * out;
  const unsigned char * inp;
  size_t len;
  unsigned int interleave;
} EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM;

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

c_proto int ossl_cipher_generic_dupctx_tlsmac(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src);

c_proto int ossl_cipher_generic_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_cipher_generic_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_cipher_generic_stream_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_cipher_generic_stream_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_cipher_generic_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto void ossl_cipher_generic_initkey(void * vctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags, const PROV_CIPHER_HW * hw, void * provctx);

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_struct prov_cipher_hw_aes_hmac_sha_ctx_st {
  PROV_CIPHER_HW base;
  void (*init_mac_key)(void *, const unsigned char *, size_t);
  int (*set_tls1_aad)(void *, unsigned char *, int);
  int (*tls1_multiblock_max_bufsize)(void *);
  int (*tls1_multiblock_aad)(void *, EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM *);
  int (*tls1_multiblock_encrypt)(void *, EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM *);
};

c_typedef struct prov_cipher_hw_aes_hmac_sha_ctx_st PROV_CIPHER_HW_AES_HMAC_SHA;

c_proto const PROV_CIPHER_HW_AES_HMAC_SHA * ossl_prov_cipher_hw_aes_cbc_hmac_sha1(void);

c_proto const PROV_CIPHER_HW_AES_HMAC_SHA * ossl_prov_cipher_hw_aes_cbc_hmac_sha256(void);

c_typedef unsigned int SHA_LONG;

c_struct SHAstate_st {
  SHA_LONG h0;
  SHA_LONG h1;
  SHA_LONG h2;
  SHA_LONG h3;
  SHA_LONG h4;
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
};

c_typedef struct SHAstate_st SHA_CTX;

c_struct SHA256state_st {
  SHA_LONG h[8];
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA256state_st SHA256_CTX;

c_struct prov_aes_hmac_sha_ctx_st {
  PROV_CIPHER_CTX base;
  AES_KEY ks;
  size_t payload_length;
  union {
    unsigned int tls_ver;
    unsigned char tls_aad[16];
  } aux;
  const PROV_CIPHER_HW_AES_HMAC_SHA * hw;
  unsigned int multiblock_interleave;
  unsigned int multiblock_aad_packlen;
  size_t multiblock_max_send_fragment;
  size_t multiblock_encrypt_len;
  size_t tls_aad_pad;
};

c_typedef struct prov_aes_hmac_sha_ctx_st PROV_AES_HMAC_SHA_CTX;

c_struct prov_aes_hmac_sha1_ctx_st {
  PROV_AES_HMAC_SHA_CTX base_ctx;
  SHA_CTX head;
  SHA_CTX tail;
  SHA_CTX md;
};

c_typedef struct prov_aes_hmac_sha1_ctx_st PROV_AES_HMAC_SHA1_CTX;

c_struct prov_aes_hmac_sha256_ctx_st {
  PROV_AES_HMAC_SHA_CTX base_ctx;
  SHA256_CTX head;
  SHA256_CTX tail;
  SHA256_CTX md;
};

c_typedef struct prov_aes_hmac_sha256_ctx_st PROV_AES_HMAC_SHA256_CTX;

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM aes_cbc_hmac_sha_set_ctx_params_list[10] = {
  { (("tls1multi_maxsndfrag")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tls1multi_aad")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tls1multi_interleave")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls1multi_enc")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tls1multi_encin")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("mackey")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("tlsaad")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) },
  { (("tls-version")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct aes_cbc_hmac_sha_set_ctx_params_st {
  OSSL_PARAM * enc;
  OSSL_PARAM * enc_in;
  OSSL_PARAM * ileave;
  OSSL_PARAM * key;
  OSSL_PARAM * keylen;
  OSSL_PARAM * maxfrag;
  OSSL_PARAM * mb_aad;
  OSSL_PARAM * tlsaad;
  OSSL_PARAM * tlsver;
};

c_pp "__attribute__((unused))"
c_fn static int aes_cbc_hmac_sha_set_ctx_params_decoder(const OSSL_PARAM * p, struct aes_cbc_hmac_sha_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_mac_key ? 3809 : s == OSSL_CIPHER_PARAM_aead_tls1_aad ? 3823 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_tls1_multiblock_aad ? 2131 : s == OSSL_CIPHER_PARAM_tls1_multiblock_enc ? 2145 : s == OSSL_CIPHER_PARAM_tls1_multiblock_enc_in ? 1626 : s == OSSL_CIPHER_PARAM_tls1_multiblock_interleave ? 500 : s == OSSL_CIPHER_PARAM_tls1_multiblock_max_send_fragment ? 521 : s == OSSL_CIPHER_PARAM_tls_version ? 2828 : -1) {
        default:
          break;
        case 3809:
          goto ossl_cipher_param_aead_mac_key;
        case 3823:
          goto ossl_cipher_param_aead_tls1_aad;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 2131:
          goto ossl_cipher_param_tls1_multiblock_aad;
        case 2145:
          goto ossl_cipher_param_tls1_multiblock_enc;
        case 1626:
          goto ossl_cipher_param_tls1_multiblock_enc_in;
        case 500:
          goto ossl_cipher_param_tls1_multiblock_interleave;
        case 521:
          goto ossl_cipher_param_tls1_multiblock_max_send_fragment;
        case 2828:
          goto ossl_cipher_param_tls_version;
        }
      switch (s[0]) {
      default:
        break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 139, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ackey", s + 1) == 0), 1)) {
          ossl_cipher_param_aead_mac_key:
          if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 151, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->key = (OSSL_PARAM *)p;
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
              if (__builtin_expect(!!(strcmp("version", s + 4) == 0), 1)) {
                ossl_cipher_param_tls_version:
                if (__builtin_expect(!!(r->tlsver != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 175, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->tlsver = (OSSL_PARAM *)p;
              }
            break;
            case '1':
              switch (s[4]) {
              default:
                break;
              case 'm':
                switch (s[5]) {
                default:
                  break;
                case 'u':
                  switch (s[6]) {
                  default:
                    break;
                  case 'l':
                    switch (s[7]) {
                    default:
                      break;
                    case 't':
                      switch (s[8]) {
                      default:
                        break;
                      case 'i':
                        switch (s[9]) {
                        default:
                          break;
                        case '_':
                          switch (s[10]) {
                          default:
                            break;
                          case 'a':
                            if (__builtin_expect(!!(strcmp("ad", s + 11) == 0), 1)) {
                              ossl_cipher_param_tls1_multiblock_aad:
                              if (__builtin_expect(!!(r->mb_aad != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 216, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                              r->mb_aad = (OSSL_PARAM *)p;
                            }
                          break;
                          case 'e':
                            switch (s[11]) {
                            default:
                              break;
                            case 'n':
                              switch (s[12]) {
                              default:
                                break;
                              case 'c':
                                switch (s[13]) {
                                default:
                                  break;
                                case 'i':
                                  if (__builtin_expect(!!(strcmp("n", s + 14) == 0), 1)) {
                                    ossl_cipher_param_tls1_multiblock_enc_in:
                                    if (__builtin_expect(!!(r->enc_in != ((void *)0)), 0)) {
                                      (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 242, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                    r->enc_in = (OSSL_PARAM *)p;
                                  }
                                break;
                                case '\x00':
                                  ossl_cipher_param_tls1_multiblock_enc:
                                  if (__builtin_expect(!!(r->enc != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 255, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->enc = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              }
                            break;
                            }
                          break;
                          case 'i':
                            if (__builtin_expect(!!(strcmp("nterleave", s + 11) == 0), 1)) {
                              ossl_cipher_param_tls1_multiblock_interleave:
                              if (__builtin_expect(!!(r->ileave != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 274, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                              r->ileave = (OSSL_PARAM *)p;
                            }
                          break;
                          case 'm':
                            if (__builtin_expect(!!(strcmp("axsndfrag", s + 11) == 0), 1)) {
                              ossl_cipher_param_tls1_multiblock_max_send_fragment:
                              if (__builtin_expect(!!(r->maxfrag != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 288, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                              r->maxfrag = (OSSL_PARAM *)p;
                            }
                          break;
                          }
                        break;
                        }
                      break;
                      }
                    break;
                    }
                  break;
                  }
                break;
                }
              break;
              }
            break;
            case 'a':
              if (__builtin_expect(!!(strcmp("ad", s + 4) == 0), 1)) {
                ossl_cipher_param_aead_tls1_aad:
                if (__builtin_expect(!!(r->tlsaad != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 315, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->tlsaad = (OSSL_PARAM *)p;
              }
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM aes_cbc_hmac_sha_get_ctx_params_list[10] = {
  { (("tls1multi_maxbufsz")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tls1multi_interleave")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls1multi_aadpacklen")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("tls1multi_enclen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("tlsaadpad")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("iv")), (5), ((((void *)0))), (0), ((size_t)-1) },
  { (("updated-iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_struct aes_cbc_hmac_sha_get_ctx_params_st {
  OSSL_PARAM * enclen;
  OSSL_PARAM * inter;
  OSSL_PARAM * iv;
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * max;
  OSSL_PARAM * packlen;
  OSSL_PARAM * pad;
  OSSL_PARAM * upd_iv;
};

c_pp "__attribute__((unused))"
c_fn static int aes_cbc_hmac_sha_get_ctx_params_decoder(const OSSL_PARAM * p, struct aes_cbc_hmac_sha_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_aead_tls1_aad_pad ? 3358 : s == OSSL_CIPHER_PARAM_iv ? 3146 : s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_tls1_multiblock_aad_packlen ? 479 : s == OSSL_CIPHER_PARAM_tls1_multiblock_enc_len ? 1288 : s == OSSL_CIPHER_PARAM_tls1_multiblock_interleave ? 500 : s == OSSL_CIPHER_PARAM_tls1_multiblock_max_bufsize ? 901 : s == OSSL_CIPHER_PARAM_updated_iv ? 3138 : -1) {
        default:
          break;
        case 3358:
          goto ossl_cipher_param_aead_tls1_aad_pad;
        case 3146:
          goto ossl_cipher_param_iv;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 479:
          goto ossl_cipher_param_tls1_multiblock_aad_packlen;
        case 1288:
          goto ossl_cipher_param_tls1_multiblock_enc_len;
        case 500:
          goto ossl_cipher_param_tls1_multiblock_interleave;
        case 901:
          goto ossl_cipher_param_tls1_multiblock_max_bufsize;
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
                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 470, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->ivlen = (OSSL_PARAM *)p;
            }
          break;
          case '\x00':
            ossl_cipher_param_iv:
            if (__builtin_expect(!!(r->iv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 481, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 494, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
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
            case '1':
              switch (s[4]) {
              default:
                break;
              case 'm':
                switch (s[5]) {
                default:
                  break;
                case 'u':
                  switch (s[6]) {
                  default:
                    break;
                  case 'l':
                    switch (s[7]) {
                    default:
                      break;
                    case 't':
                      switch (s[8]) {
                      default:
                        break;
                      case 'i':
                        switch (s[9]) {
                        default:
                          break;
                        case '_':
                          switch (s[10]) {
                          default:
                            break;
                          case 'a':
                            if (__builtin_expect(!!(strcmp("adpacklen", s + 11) == 0), 1)) {
                              ossl_cipher_param_tls1_multiblock_aad_packlen:
                              if (__builtin_expect(!!(r->packlen != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 547, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                              r->packlen = (OSSL_PARAM *)p;
                            }
                          break;
                          case 'e':
                            if (__builtin_expect(!!(strcmp("nclen", s + 11) == 0), 1)) {
                              ossl_cipher_param_tls1_multiblock_enc_len:
                              if (__builtin_expect(!!(r->enclen != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 561, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                              r->enclen = (OSSL_PARAM *)p;
                            }
                          break;
                          case 'i':
                            if (__builtin_expect(!!(strcmp("nterleave", s + 11) == 0), 1)) {
                              ossl_cipher_param_tls1_multiblock_interleave:
                              if (__builtin_expect(!!(r->inter != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 575, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                              r->inter = (OSSL_PARAM *)p;
                            }
                          break;
                          case 'm':
                            if (__builtin_expect(!!(strcmp("axbufsz", s + 11) == 0), 1)) {
                              ossl_cipher_param_tls1_multiblock_max_bufsize:
                              if (__builtin_expect(!!(r->max != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 589, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                              r->max = (OSSL_PARAM *)p;
                            }
                          break;
                          }
                        break;
                        }
                      break;
                      }
                    break;
                    }
                  break;
                  }
                break;
                }
              break;
              }
            break;
            case 'a':
              if (__builtin_expect(!!(strcmp("adpad", s + 4) == 0), 1)) {
                ossl_cipher_param_aead_tls1_aad_pad:
                if (__builtin_expect(!!(r->pad != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 616, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->pad = (OSSL_PARAM *)p;
              }
            }
          }
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("pdated-iv", s + 1) == 0), 1)) {
          ossl_cipher_param_updated_iv:
          if (__builtin_expect(!!(r->upd_iv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.inc", 631, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->upd_iv = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_fn static int aes_get_multiblock_interleave(const OSSL_PARAM * p, unsigned int * interleave) {
  return p != ((void *)0) && OSSL_PARAM_get_uint(p, interleave) && (*interleave == 4 || *interleave == 8);
}

c_fn static unsigned int tls1_aad_plaintext_len(const unsigned char * aad) {
  return ((unsigned int)aad[11] << 8) | aad[12];
}

c_proto static int aes_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int aes_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static void aes_cbc_hmac_sha1_freectx(void * arg0);

c_proto static void aes_cbc_hmac_sha256_freectx(void * arg0);

c_proto static int aes_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * aes_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int aes_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * aes_settable_ctx_params(void * arg0, void * arg1);

c_fn static int aes_einit(void * ctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  if (!ossl_cipher_generic_einit(ctx, key, keylen, iv, ivlen, ((void *)0)))
    return 0;
  return aes_set_ctx_params(ctx, params);
}

c_fn static int aes_dinit(void * ctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  if (!ossl_cipher_generic_dinit(ctx, key, keylen, iv, ivlen, ((void *)0)))
    return 0;
  return aes_set_ctx_params(ctx, params);
}

c_fn static const OSSL_PARAM * aes_settable_ctx_params(void * cctx, void * provctx) {
  return aes_cbc_hmac_sha_set_ctx_params_list;
}

c_fn static int aes_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_AES_HMAC_SHA_CTX * ctx = (PROV_AES_HMAC_SHA_CTX *)vctx;
  PROV_CIPHER_HW_AES_HMAC_SHA * hw;
  struct aes_cbc_hmac_sha_set_ctx_params_st p;
  int ret = 1;
  EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM mb_param;
  if (ctx == ((void *)0) || !aes_cbc_hmac_sha_set_ctx_params_decoder(params, &p))
    return 0;
  hw = (PROV_CIPHER_HW_AES_HMAC_SHA *)ctx->hw;
  if (p.key != ((void *)0)) {
    if (p.key->data_type != 5) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 107, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    hw->init_mac_key(ctx, p.key->data, p.key->data_size);
  }
  if (p.maxfrag != ((void *)0) && !OSSL_PARAM_get_size_t(p.maxfrag, &ctx->multiblock_max_send_fragment)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 116, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  if (p.mb_aad != ((void *)0)) {
    if (p.mb_aad->data_type != 5 || p.mb_aad->data == ((void *)0) || p.mb_aad->data_size < 13 || !aes_get_multiblock_interleave(p.ileave, &mb_param.interleave) || tls1_aad_plaintext_len(p.mb_aad->data) > 16384 || p.mb_aad->data_size > (size_t)16384 * mb_param.interleave) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 136, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    mb_param.inp = p.mb_aad->data;
    mb_param.len = p.mb_aad->data_size;
    if (hw->tls1_multiblock_aad(vctx, &mb_param) <= 0)
      return 0;
  }
  if (p.enc != ((void *)0)) {
    if (p.enc->data_type != 5 || p.enc->data == ((void *)0) || p.enc_in == ((void *)0) || p.enc_in->data_type != 5 || p.enc_in->data == ((void *)0) || p.enc_in->data_size == 0 || p.enc->data_size != p.enc_in->data_size || !aes_get_multiblock_interleave(p.ileave, &mb_param.interleave) || p.enc_in->data_size > (size_t)16384 * mb_param.interleave) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 165, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    mb_param.out = p.enc->data;
    mb_param.inp = p.enc_in->data;
    mb_param.len = p.enc_in->data_size;
    if (hw->tls1_multiblock_encrypt(vctx, &mb_param) <= 0)
      return 0;
  }
  if (p.tlsaad != ((void *)0)) {
    if (p.tlsaad->data_type != 5 || p.tlsaad->data_size > 2147483647) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 178, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (hw->set_tls1_aad(ctx, p.tlsaad->data, (int)p.tlsaad->data_size) <= 0)
      return 0;
  }
  if (p.keylen != ((void *)0)) {
    size_t keylen;
    if (!OSSL_PARAM_get_size_t(p.keylen, &keylen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 189, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (ctx->base.keylen != keylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 193, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
  }
  if (p.tlsver != ((void *)0)) {
    if (!OSSL_PARAM_get_uint(p.tlsver, &ctx->base.tlsversion)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 200, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (ctx->base.tlsversion == 769) {
      if (!__builtin_expect(!!((ctx->base.removetlsfixed >= 16) != 0), 1)) {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 205, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      ctx->base.removetlsfixed -= 16;
    }
  }
  return ret;
}

c_fn static int aes_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_AES_HMAC_SHA_CTX * ctx = (PROV_AES_HMAC_SHA_CTX *)vctx;
  struct aes_cbc_hmac_sha_get_ctx_params_st p;
  if (ctx == ((void *)0) || !aes_cbc_hmac_sha_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.max != ((void *)0)) {
    PROV_CIPHER_HW_AES_HMAC_SHA * hw = (PROV_CIPHER_HW_AES_HMAC_SHA *)ctx->hw;
    size_t len = hw->tls1_multiblock_max_bufsize(ctx);
    if (!OSSL_PARAM_set_size_t(p.max, len)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 232, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  if (p.inter != ((void *)0) && !OSSL_PARAM_set_uint(p.inter, ctx->multiblock_interleave)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 239, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.packlen != ((void *)0) && !OSSL_PARAM_set_uint(p.packlen, ctx->multiblock_aad_packlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 245, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.enclen != ((void *)0) && !OSSL_PARAM_set_size_t(p.enclen, ctx->multiblock_encrypt_len)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 251, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.pad != ((void *)0) && !OSSL_PARAM_set_size_t(p.pad, ctx->tls_aad_pad)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 257, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, ctx->base.keylen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 262, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p.ivlen, ctx->base.ivlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 267, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.iv != ((void *)0) && !OSSL_PARAM_set_octet_string_or_ptr(p.iv, ctx->base.oiv, ctx->base.ivlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 274, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.upd_iv != ((void *)0) && !OSSL_PARAM_set_octet_string_or_ptr(p.upd_iv, ctx->base.iv, ctx->base.ivlen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 281, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * aes_gettable_ctx_params(void * cctx, void * provctx) {
  return aes_cbc_hmac_sha_get_ctx_params_list;
}

c_fn static void base_init(void * provctx, PROV_AES_HMAC_SHA_CTX * ctx, const PROV_CIPHER_HW_AES_HMAC_SHA * meths, size_t kbits, size_t blkbits, size_t ivbits, uint64_t flags) {
  ossl_cipher_generic_initkey(&ctx->base, kbits, blkbits, ivbits, 2, flags, &meths->base, provctx);
  ctx->hw = (PROV_CIPHER_HW_AES_HMAC_SHA *)ctx->base.hw;
}

c_fn static void * aes_cbc_hmac_sha1_newctx(void * provctx, size_t kbits, size_t blkbits, size_t ivbits, uint64_t flags) {
  PROV_AES_HMAC_SHA1_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 322);
  if (ctx != ((void *)0))
    base_init(provctx, &ctx->base_ctx, ossl_prov_cipher_hw_aes_cbc_hmac_sha1(), kbits, blkbits, ivbits, flags);
  return ctx;
}

c_fn static void * aes_cbc_hmac_sha1_dupctx(void * provctx) {
  PROV_AES_HMAC_SHA1_CTX * ctx = provctx;
  PROV_AES_HMAC_SHA1_CTX * dctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (ctx == ((void *)0))
    return ((void *)0);
  dctx = CRYPTO_memdup((ctx), (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 341);
  if (dctx != ((void *)0) && !ossl_cipher_generic_dupctx_tlsmac(&dctx->base_ctx.base, &ctx->base_ctx.base)) {
    CRYPTO_clear_free(dctx, (sizeof((*dctx))), "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 345);
    return ((void *)0);
  }
  return dctx;
}

c_fn static void aes_cbc_hmac_sha1_freectx(void * vctx) {
  PROV_AES_HMAC_SHA1_CTX * ctx = (PROV_AES_HMAC_SHA1_CTX *)vctx;
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
    CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 357);
  }
}

c_fn static void * aes_cbc_hmac_sha256_newctx(void * provctx, size_t kbits, size_t blkbits, size_t ivbits, uint64_t flags) {
  PROV_AES_HMAC_SHA256_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 379);
  if (ctx != ((void *)0))
    base_init(provctx, &ctx->base_ctx, ossl_prov_cipher_hw_aes_cbc_hmac_sha256(), kbits, blkbits, ivbits, flags);
  return ctx;
}

c_fn static void * aes_cbc_hmac_sha256_dupctx(void * provctx) {
  PROV_AES_HMAC_SHA256_CTX * ctx = provctx;
  PROV_AES_HMAC_SHA256_CTX * dctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (ctx == ((void *)0))
    return ((void *)0);
  dctx = CRYPTO_memdup((ctx), (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 398);
  if (dctx != ((void *)0) && !ossl_cipher_generic_dupctx_tlsmac(&dctx->base_ctx.base, &ctx->base_ctx.base)) {
    CRYPTO_clear_free(dctx, (sizeof((*dctx))), "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 402);
    return ((void *)0);
  }
  return dctx;
}

c_fn static void aes_cbc_hmac_sha256_freectx(void * vctx) {
  PROV_AES_HMAC_SHA256_CTX * ctx = (PROV_AES_HMAC_SHA256_CTX *)vctx;
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
    CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha.c", 414);
  }
}

c_proto static void * aes_128_cbc_hmac_sha1_newctx(void * arg0);

c_fn static void * aes_128_cbc_hmac_sha1_newctx(void * provctx) {
  return aes_cbc_hmac_sha1_newctx(provctx, 128, 128, 128, (1 | 8));
}

c_proto static int aes_128_cbc_hmac_sha1_get_params(OSSL_PARAM * arg0);

c_fn static int aes_128_cbc_hmac_sha1_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, (1 | 8), 128, 128, 128);
}

c_global const OSSL_DISPATCH ossl_aes128cbc_hmac_sha1_functions[15] = {
  { 1, (void (*)(void))aes_128_cbc_hmac_sha1_newctx }, { 7, (void (*)(void))aes_cbc_hmac_sha1_freectx }, { 8, (void (*)(void))aes_cbc_hmac_sha1_dupctx }, { 2, (void (*)(void))aes_einit }, { 3, (void (*)(void))aes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aes_128_cbc_hmac_sha1_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))aes_get_ctx_params }, { 13, (void (*)(void))aes_gettable_ctx_params }, { 11, (void (*)(void))aes_set_ctx_params }, { 14, (void (*)(void))aes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * aes_256_cbc_hmac_sha1_newctx(void * arg0);

c_fn static void * aes_256_cbc_hmac_sha1_newctx(void * provctx) {
  return aes_cbc_hmac_sha1_newctx(provctx, 256, 128, 128, (1 | 8));
}

c_proto static int aes_256_cbc_hmac_sha1_get_params(OSSL_PARAM * arg0);

c_fn static int aes_256_cbc_hmac_sha1_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, (1 | 8), 256, 128, 128);
}

c_global const OSSL_DISPATCH ossl_aes256cbc_hmac_sha1_functions[15] = {
  { 1, (void (*)(void))aes_256_cbc_hmac_sha1_newctx }, { 7, (void (*)(void))aes_cbc_hmac_sha1_freectx }, { 8, (void (*)(void))aes_cbc_hmac_sha1_dupctx }, { 2, (void (*)(void))aes_einit }, { 3, (void (*)(void))aes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aes_256_cbc_hmac_sha1_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))aes_get_ctx_params }, { 13, (void (*)(void))aes_gettable_ctx_params }, { 11, (void (*)(void))aes_set_ctx_params }, { 14, (void (*)(void))aes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * aes_128_cbc_hmac_sha256_newctx(void * arg0);

c_fn static void * aes_128_cbc_hmac_sha256_newctx(void * provctx) {
  return aes_cbc_hmac_sha256_newctx(provctx, 128, 128, 128, (1 | 8));
}

c_proto static int aes_128_cbc_hmac_sha256_get_params(OSSL_PARAM * arg0);

c_fn static int aes_128_cbc_hmac_sha256_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, (1 | 8), 128, 128, 128);
}

c_global const OSSL_DISPATCH ossl_aes128cbc_hmac_sha256_functions[15] = {
  { 1, (void (*)(void))aes_128_cbc_hmac_sha256_newctx }, { 7, (void (*)(void))aes_cbc_hmac_sha256_freectx }, { 8, (void (*)(void))aes_cbc_hmac_sha256_dupctx }, { 2, (void (*)(void))aes_einit }, { 3, (void (*)(void))aes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aes_128_cbc_hmac_sha256_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))aes_get_ctx_params }, { 13, (void (*)(void))aes_gettable_ctx_params }, { 11, (void (*)(void))aes_set_ctx_params }, { 14, (void (*)(void))aes_settable_ctx_params }, { 0, ((void *)0) }
};

c_proto static void * aes_256_cbc_hmac_sha256_newctx(void * arg0);

c_fn static void * aes_256_cbc_hmac_sha256_newctx(void * provctx) {
  return aes_cbc_hmac_sha256_newctx(provctx, 256, 128, 128, (1 | 8));
}

c_proto static int aes_256_cbc_hmac_sha256_get_params(OSSL_PARAM * arg0);

c_fn static int aes_256_cbc_hmac_sha256_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 2, (1 | 8), 256, 128, 128);
}

c_global const OSSL_DISPATCH ossl_aes256cbc_hmac_sha256_functions[15] = {
  { 1, (void (*)(void))aes_256_cbc_hmac_sha256_newctx }, { 7, (void (*)(void))aes_cbc_hmac_sha256_freectx }, { 8, (void (*)(void))aes_cbc_hmac_sha256_dupctx }, { 2, (void (*)(void))aes_einit }, { 3, (void (*)(void))aes_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))aes_256_cbc_hmac_sha256_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))aes_get_ctx_params }, { 13, (void (*)(void))aes_gettable_ctx_params }, { 11, (void (*)(void))aes_set_ctx_params }, { 14, (void (*)(void))aes_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesCbcHmacSha
