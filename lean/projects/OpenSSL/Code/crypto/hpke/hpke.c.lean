import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoHpke.Hpke

open C99

c_tu_begin sourceTU "crypto/hpke/hpke.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint64_t uint64_t;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto int EVP_DecryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto EVP_PKEY * EVP_PKEY_dup(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_set1_encoded_public_key(EVP_PKEY * pkey, const unsigned char * pub, size_t publen);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_set_params(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto EVP_PKEY * EVP_PKEY_new_raw_public_key_ex(OSSL_LIB_CTX * libctx, const char * keytype, const char * propq, const unsigned char * pub, size_t len);

c_proto int EVP_PKEY_encapsulate_init(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_PKEY_auth_encapsulate_init(EVP_PKEY_CTX * ctx, EVP_PKEY * authpriv, const OSSL_PARAM * params);

c_proto int EVP_PKEY_encapsulate(EVP_PKEY_CTX * ctx, unsigned char * wrappedkey, size_t * wrappedkeylen, unsigned char * genkey, size_t * genkeylen);

c_proto int EVP_PKEY_decapsulate_init(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_PKEY_auth_decapsulate_init(EVP_PKEY_CTX * ctx, EVP_PKEY * authpub, const OSSL_PARAM * params);

c_proto int EVP_PKEY_decapsulate(EVP_PKEY_CTX * ctx, unsigned char * unwrapped, size_t * unwrappedlen, const unsigned char * wrapped, size_t wrappedlen);

c_proto int EVP_PKEY_get_octet_string_param(const EVP_PKEY * pkey, const char * key_name, unsigned char * buf, size_t max_buf_sz, size_t * out_sz);

c_proto int EVP_PKEY_paramgen_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_paramgen(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey);

c_proto int EVP_PKEY_keygen_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_generate(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_global extern const char *const OSSL_KEM_PARAM_ikme;

c_global extern const char *const OSSL_KEM_PARAM_operation;

c_global extern const char *const OSSL_PKEY_PARAM_dhkem_ikm;

c_global extern const char *const OSSL_PKEY_PARAM_encoded_public_key;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_typedef struct {
  uint16_t kem_id;
  uint16_t kdf_id;
  uint16_t aead_id;
} OSSL_HPKE_SUITE;

c_fwd struct ossl_hpke_ctx_st;

c_typedef struct ossl_hpke_ctx_st OSSL_HPKE_CTX;

c_proto int OSSL_HPKE_keygen(OSSL_HPKE_SUITE suite, unsigned char * pub, size_t * publen, EVP_PKEY * * priv, const unsigned char * ikm, size_t ikmlen, OSSL_LIB_CTX * libctx, const char * propq);

c_proto size_t OSSL_HPKE_get_public_encap_size(OSSL_HPKE_SUITE suite);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  uint16_t kem_id;
  const char * keytype;
  const char * groupname;
  const char * mdname;
  size_t Nsecret;
  size_t Nenc;
  size_t Npk;
  size_t Nsk;
  uint8_t bitmask;
} OSSL_HPKE_KEM_INFO;

c_typedef struct {
  uint16_t kdf_id;
  const char * mdname;
  size_t Nh;
} OSSL_HPKE_KDF_INFO;

c_typedef struct {
  uint16_t aead_id;
  const char * name;
  size_t taglen;
  size_t Nk;
  size_t Nn;
} OSSL_HPKE_AEAD_INFO;

c_proto const OSSL_HPKE_KEM_INFO * ossl_HPKE_KEM_INFO_find_id(uint16_t kemid);

c_proto const OSSL_HPKE_KEM_INFO * ossl_HPKE_KEM_INFO_find_random(OSSL_LIB_CTX * ctx);

c_proto const OSSL_HPKE_KDF_INFO * ossl_HPKE_KDF_INFO_find_id(uint16_t kdfid);

c_proto const OSSL_HPKE_KDF_INFO * ossl_HPKE_KDF_INFO_find_random(OSSL_LIB_CTX * ctx);

c_proto const OSSL_HPKE_AEAD_INFO * ossl_HPKE_AEAD_INFO_find_id(uint16_t aeadid);

c_proto const OSSL_HPKE_AEAD_INFO * ossl_HPKE_AEAD_INFO_find_random(OSSL_LIB_CTX * ctx);

c_proto int ossl_hpke_labeled_extract(EVP_KDF_CTX * kctx, unsigned char * prk, size_t prklen, const unsigned char * salt, size_t saltlen, const char * protocol_label, const unsigned char * suiteid, size_t suiteidlen, const char * label, const unsigned char * ikm, size_t ikmlen);

c_proto int ossl_hpke_labeled_expand(EVP_KDF_CTX * kctx, unsigned char * okm, size_t okmlen, const unsigned char * prk, size_t prklen, const char * protocol_label, const unsigned char * suiteid, size_t suiteidlen, const char * label, const unsigned char * info, size_t infolen);

c_proto EVP_KDF_CTX * ossl_kdf_ctx_create(const char * kdfname, const char * mdname, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_hpke_str2suite(const char * suitestr, OSSL_HPKE_SUITE * suite);

c_global static const char OSSL_HPKE_SEC51LABEL[5] = "HPKE";

c_global static const char OSSL_HPKE_PSKIDHASH_LABEL[12] = "psk_id_hash";

c_global static const char OSSL_HPKE_INFOHASH_LABEL[10] = "info_hash";

c_global static const char OSSL_HPKE_NONCE_LABEL[11] = "base_nonce";

c_global static const char OSSL_HPKE_EXP_LABEL[4] = "exp";

c_global static const char OSSL_HPKE_EXP_SEC_LABEL[4] = "sec";

c_global static const char OSSL_HPKE_KEY_LABEL[4] = "key";

c_global static const char OSSL_HPKE_SECRET_LABEL[7] = "secret";

c_struct ossl_hpke_ctx_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  int mode;
  OSSL_HPKE_SUITE suite;
  const OSSL_HPKE_KEM_INFO * kem_info;
  const OSSL_HPKE_KDF_INFO * kdf_info;
  const OSSL_HPKE_AEAD_INFO * aead_info;
  EVP_CIPHER * aead_ciph;
  int role;
  uint64_t seq;
  unsigned char * shared_secret;
  size_t shared_secretlen;
  unsigned char * key;
  size_t keylen;
  unsigned char * nonce;
  size_t noncelen;
  unsigned char * exportersec;
  size_t exporterseclen;
  char * pskid;
  unsigned char * psk;
  size_t psklen;
  EVP_PKEY * authpriv;
  unsigned char * authpub;
  size_t authpublen;
  unsigned char * ikme;
  size_t ikmelen;
};

c_fn static int hpke_kem_id_nist_curve(uint16_t kem_id) {
  const OSSL_HPKE_KEM_INFO * kem_info;
  kem_info = ossl_HPKE_KEM_INFO_find_id(kem_id);
  return kem_info != ((void *)0) && kem_info->groupname != ((void *)0);
}

c_fn static EVP_PKEY * evp_pkey_new_raw_nist_public_key(OSSL_LIB_CTX * libctx, const char * propq, const char * gname, const unsigned char * buf, size_t buflen) {
  OSSL_PARAM params[2];
  EVP_PKEY * ret = ((void *)0);
  EVP_PKEY_CTX * cctx = EVP_PKEY_CTX_new_from_name(libctx, "EC", propq);
  params[0] = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_group_name, (char *)gname, 0);
  params[1] = OSSL_PARAM_construct_end();
  if (cctx == ((void *)0) || EVP_PKEY_paramgen_init(cctx) <= 0 || EVP_PKEY_CTX_set_params(cctx, params) <= 0 || EVP_PKEY_paramgen(cctx, &ret) <= 0 || EVP_PKEY_set1_encoded_public_key(ret, buf, buflen) != 1) {
    EVP_PKEY_CTX_free(cctx);
    EVP_PKEY_free(ret);
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 122, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  EVP_PKEY_CTX_free(cctx);
  return ret;
}

c_fn static int hpke_aead_dec(OSSL_HPKE_CTX * hctx, const unsigned char * iv, const unsigned char * aad, size_t aadlen, const unsigned char * ct, size_t ctlen, unsigned char * pt, size_t * ptlen) {
  int erv = 0;
  EVP_CIPHER_CTX * ctx = ((void *)0);
  int len = 0;
  size_t taglen;
  taglen = hctx->aead_info->taglen;
  if (ctlen < taglen || *ptlen < ctlen - taglen || aadlen > 2147483647 || ctlen > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 154, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((ctx = EVP_CIPHER_CTX_new()) == ((void *)0))
    return 0;
  if (EVP_DecryptInit_ex(ctx, hctx->aead_ciph, ((void *)0), ((void *)0), ((void *)0)) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 162, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (EVP_CIPHER_CTX_ctrl(ctx, 9, (int)hctx->noncelen, ((void *)0)) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 168, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (EVP_DecryptInit_ex(ctx, ((void *)0), ((void *)0), hctx->key, iv) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 173, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (aadlen != 0 && aad != ((void *)0)) {
    if (EVP_DecryptUpdate(ctx, ((void *)0), &len, aad, (int)aadlen) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 179, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  if (ctlen > taglen) {
    if (EVP_DecryptUpdate(ctx, pt, &len, ct, (int)(ctlen - taglen)) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 185, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  } else {
    len = 0;
  }
  *ptlen = len;
  if (!EVP_CIPHER_CTX_ctrl(ctx, 17, (int)taglen, (void *)(ct + ctlen - taglen))) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 194, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (EVP_DecryptFinal_ex(ctx, len ? pt + len : pt, &len) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 206, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  *ptlen += len;
  erv = 1;
  err:
  if (erv != 1)
    OPENSSL_cleanse(pt, *ptlen);
  EVP_CIPHER_CTX_free(ctx);
  return erv;
}

c_fn static int hpke_aead_enc(OSSL_HPKE_CTX * hctx, const unsigned char * iv, const unsigned char * aad, size_t aadlen, const unsigned char * pt, size_t ptlen, unsigned char * ct, size_t * ctlen) {
  int erv = 0;
  EVP_CIPHER_CTX * ctx = ((void *)0);
  int len;
  size_t taglen = 0;
  unsigned char tag[16];
  taglen = hctx->aead_info->taglen;
  if (*ctlen < taglen || ptlen > *ctlen - taglen || aadlen > 2147483647 || ptlen > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 245, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!__builtin_expect(!!((taglen <= (sizeof((tag)))) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 249, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((ctx = EVP_CIPHER_CTX_new()) == ((void *)0))
    return 0;
  if (EVP_EncryptInit_ex(ctx, hctx->aead_ciph, ((void *)0), ((void *)0), ((void *)0)) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 257, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (EVP_CIPHER_CTX_ctrl(ctx, 9, (int)hctx->noncelen, ((void *)0)) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 263, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (EVP_EncryptInit_ex(ctx, ((void *)0), ((void *)0), hctx->key, iv) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 268, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (aadlen != 0 && aad != ((void *)0)) {
    if (EVP_EncryptUpdate(ctx, ((void *)0), &len, aad, (int)aadlen) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 274, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  if (ptlen != 0) {
    if (EVP_EncryptUpdate(ctx, ct, &len, pt, (int)ptlen) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 280, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  } else {
    len = 0;
  }
  *ctlen = len;
  if (EVP_EncryptFinal_ex(ctx, ct + len, &len) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 289, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  *ctlen += len;
  if (EVP_CIPHER_CTX_ctrl(ctx, 16, (int)taglen, tag) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 295, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  memcpy(ct + *ctlen, tag, taglen);
  *ctlen += taglen;
  erv = 1;
  err:
  if (erv != 1)
    OPENSSL_cleanse(ct, *ctlen);
  EVP_CIPHER_CTX_free(ctx);
  return erv;
}

c_fn static int hpke_mode_check(unsigned int mode) {
  switch (mode) {
  case 0:
  case 1:
  case 2:
  case 3:
    break;
  default:
    return 0;
  }
  return 1;
}

c_fn static int hpke_suite_check(OSSL_HPKE_SUITE suite, const OSSL_HPKE_KEM_INFO * * kem_info, const OSSL_HPKE_KDF_INFO * * kdf_info, const OSSL_HPKE_AEAD_INFO * * aead_info) {
  const OSSL_HPKE_KEM_INFO * kem_info_;
  const OSSL_HPKE_KDF_INFO * kdf_info_;
  const OSSL_HPKE_AEAD_INFO * aead_info_;
  if ((kem_info_ = ossl_HPKE_KEM_INFO_find_id(suite.kem_id)) == ((void *)0))
    return 0;
  if ((kdf_info_ = ossl_HPKE_KDF_INFO_find_id(suite.kdf_id)) == ((void *)0))
    return 0;
  if ((aead_info_ = ossl_HPKE_AEAD_INFO_find_id(suite.aead_id)) == ((void *)0))
    return 0;
  if (kem_info != ((void *)0))
    *kem_info = kem_info_;
  if (kdf_info != ((void *)0))
    *kdf_info = kdf_info_;
  if (aead_info != ((void *)0))
    *aead_info = aead_info_;
  return 1;
}

c_fn static int hpke_random_suite(OSSL_LIB_CTX * libctx, const char * propq, OSSL_HPKE_SUITE * suite) {
  const OSSL_HPKE_KEM_INFO * kem_info = ((void *)0);
  const OSSL_HPKE_KDF_INFO * kdf_info = ((void *)0);
  const OSSL_HPKE_AEAD_INFO * aead_info = ((void *)0);
  kem_info = ossl_HPKE_KEM_INFO_find_random(libctx);
  if (kem_info == ((void *)0))
    return 0;
  suite->kem_id = kem_info->kem_id;
  kdf_info = ossl_HPKE_KDF_INFO_find_random(libctx);
  if (kdf_info == ((void *)0))
    return 0;
  suite->kdf_id = kdf_info->kdf_id;
  aead_info = ossl_HPKE_AEAD_INFO_find_random(libctx);
  if (aead_info == ((void *)0))
    return 0;
  suite->aead_id = aead_info->aead_id;
  return 1;
}

c_fn static int hpke_expansion(OSSL_HPKE_SUITE suite, size_t * enclen, size_t clearlen, size_t * cipherlen) {
  const OSSL_HPKE_AEAD_INFO * aead_info = ((void *)0);
  const OSSL_HPKE_KEM_INFO * kem_info = ((void *)0);
  if (cipherlen == ((void *)0) || enclen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 419, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (hpke_suite_check(suite, &kem_info, ((void *)0), &aead_info) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 423, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *cipherlen = clearlen + aead_info->taglen;
  *enclen = kem_info->Nenc;
  return 1;
}

c_fn static size_t hpke_seqnonce2buf(OSSL_HPKE_CTX * ctx, unsigned char * buf, size_t blen) {
  size_t i;
  uint64_t seq_copy;
  if (ctx == ((void *)0) || blen < (sizeof((seq_copy))) || blen != ctx->noncelen)
    return 0;
  seq_copy = ctx->seq;
  memset(buf, 0, blen);
  for (i = 0; i < (sizeof((seq_copy))); i++) {
    buf[blen - i - 1] = seq_copy & 255;
    seq_copy >>= 8;
  }
  for (i = 0; i < blen; i++)
    buf[i] ^= ctx->nonce[i];
  return blen;
}

c_fn static int hpke_encap(OSSL_HPKE_CTX * ctx, unsigned char * enc, size_t * enclen, const unsigned char * pub, size_t publen) {
  int erv = 0;
  OSSL_PARAM params[3];
  OSSL_PARAM * p = params;
  size_t lsslen = 0;
  size_t lenclen = 0;
  EVP_PKEY_CTX * pctx = ((void *)0);
  EVP_PKEY * pkR = ((void *)0);
  const OSSL_HPKE_KEM_INFO * kem_info = ((void *)0);
  if (ctx == ((void *)0) || enc == ((void *)0) || enclen == ((void *)0) || *enclen == 0 || pub == ((void *)0) || publen == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 478, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->shared_secret != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 483, __func__), ERR_set_error)((15), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  kem_info = ossl_HPKE_KEM_INFO_find_id(ctx->suite.kem_id);
  if (kem_info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 488, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (hpke_kem_id_nist_curve(ctx->suite.kem_id) == 1) {
    pkR = evp_pkey_new_raw_nist_public_key(ctx->libctx, ctx->propq, kem_info->groupname, pub, publen);
  } else {
    pkR = EVP_PKEY_new_raw_public_key_ex(ctx->libctx, kem_info->keytype, ctx->propq, pub, publen);
  }
  if (pkR == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 501, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  pctx = EVP_PKEY_CTX_new_from_pkey(ctx->libctx, pkR, ctx->propq);
  if (pctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 506, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KEM_PARAM_operation, "DHKEM", 0);
  if (ctx->ikme != ((void *)0)) {
    *p++ = OSSL_PARAM_construct_octet_string(OSSL_KEM_PARAM_ikme, ctx->ikme, ctx->ikmelen);
  }
  *p = OSSL_PARAM_construct_end();
  if (ctx->mode == 2 || ctx->mode == 3) {
    if (EVP_PKEY_auth_encapsulate_init(pctx, ctx->authpriv, params) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 522, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  } else {
    if (EVP_PKEY_encapsulate_init(pctx, params) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 527, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  lenclen = *enclen;
  if (EVP_PKEY_encapsulate(pctx, ((void *)0), &lenclen, ((void *)0), &lsslen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 533, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (lenclen > *enclen) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 537, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ctx->shared_secret = CRYPTO_malloc(lsslen, "crypto/hpke/hpke.c", 540);
  if (ctx->shared_secret == ((void *)0))
    goto err;
  ctx->shared_secretlen = lsslen;
  if (EVP_PKEY_encapsulate(pctx, enc, enclen, ctx->shared_secret, &ctx->shared_secretlen) != 1) {
    ctx->shared_secretlen = 0;
    CRYPTO_free(ctx->shared_secret, "crypto/hpke/hpke.c", 548);
    ctx->shared_secret = ((void *)0);
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 550, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  erv = 1;
  err:
  EVP_PKEY_CTX_free(pctx);
  EVP_PKEY_free(pkR);
  return erv;
}

c_fn static int hpke_decap(OSSL_HPKE_CTX * ctx, const unsigned char * enc, size_t enclen, EVP_PKEY * priv) {
  int erv = 0;
  EVP_PKEY_CTX * pctx = ((void *)0);
  EVP_PKEY * spub = ((void *)0);
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  size_t lsslen = 0;
  if (ctx == ((void *)0) || enc == ((void *)0) || enclen == 0 || priv == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 580, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->shared_secret != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 585, __func__), ERR_set_error)((15), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pctx = EVP_PKEY_CTX_new_from_pkey(ctx->libctx, priv, ctx->propq);
  if (pctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 590, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KEM_PARAM_operation, "DHKEM", 0);
  *p = OSSL_PARAM_construct_end();
  if (ctx->mode == 2 || ctx->mode == 3) {
    const OSSL_HPKE_KEM_INFO * kem_info = ((void *)0);
    kem_info = ossl_HPKE_KEM_INFO_find_id(ctx->suite.kem_id);
    if (kem_info == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 603, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (hpke_kem_id_nist_curve(ctx->suite.kem_id) == 1) {
      spub = evp_pkey_new_raw_nist_public_key(ctx->libctx, ctx->propq, kem_info->groupname, ctx->authpub, ctx->authpublen);
    } else {
      spub = EVP_PKEY_new_raw_public_key_ex(ctx->libctx, kem_info->keytype, ctx->propq, ctx->authpub, ctx->authpublen);
    }
    if (spub == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 619, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (EVP_PKEY_auth_decapsulate_init(pctx, spub, params) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 623, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  } else {
    if (EVP_PKEY_decapsulate_init(pctx, params) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 628, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  if (EVP_PKEY_decapsulate(pctx, ((void *)0), &lsslen, enc, enclen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 633, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ctx->shared_secret = CRYPTO_malloc(lsslen, "crypto/hpke/hpke.c", 636);
  if (ctx->shared_secret == ((void *)0))
    goto err;
  if (EVP_PKEY_decapsulate(pctx, ctx->shared_secret, &lsslen, enc, enclen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 642, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ctx->shared_secretlen = lsslen;
  erv = 1;
  err:
  EVP_PKEY_CTX_free(pctx);
  EVP_PKEY_free(spub);
  if (erv == 0) {
    CRYPTO_free(ctx->shared_secret, "crypto/hpke/hpke.c", 652);
    ctx->shared_secret = ((void *)0);
    ctx->shared_secretlen = 0;
  }
  return erv;
}

c_fn static int hpke_do_middle(OSSL_HPKE_CTX * ctx, const unsigned char * info, size_t infolen) {
  int erv = 0;
  size_t ks_contextlen = 512;
  unsigned char ks_context[512];
  size_t halflen = 0;
  size_t pskidlen = 0;
  const OSSL_HPKE_AEAD_INFO * aead_info = ((void *)0);
  const OSSL_HPKE_KDF_INFO * kdf_info = ((void *)0);
  size_t secretlen = 512;
  unsigned char secret[512];
  EVP_KDF_CTX * kctx = ((void *)0);
  unsigned char suitebuf[6];
  const char * mdname = ((void *)0);
  if (ctx->exportersec != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 688, __func__), ERR_set_error)((15), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ossl_HPKE_KEM_INFO_find_id(ctx->suite.kem_id) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 692, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  aead_info = ossl_HPKE_AEAD_INFO_find_id(ctx->suite.aead_id);
  if (aead_info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 697, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  kdf_info = ossl_HPKE_KDF_INFO_find_id(ctx->suite.kdf_id);
  if (kdf_info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 702, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  mdname = kdf_info->mdname;
  memset(ks_context, 0, (sizeof((ks_context))));
  ks_context[0] = (unsigned char)(ctx->mode % 256);
  ks_contextlen.-;
  halflen = kdf_info->Nh;
  if ((2 * halflen) > ks_contextlen) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 712, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->mode == 1 || ctx->mode == 3) {
    if (ctx->psk == ((void *)0) || ctx->psklen == 0 || ctx->pskid == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 719, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  kctx = ossl_kdf_ctx_create("HKDF", mdname, ctx->libctx, ctx->propq);
  if (kctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 725, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pskidlen = (ctx->psk == ((void *)0) ? 0 : strlen(ctx->pskid));
  suitebuf[0] = ctx->suite.kem_id / 256;
  suitebuf[1] = ctx->suite.kem_id % 256;
  suitebuf[2] = ctx->suite.kdf_id / 256;
  suitebuf[3] = ctx->suite.kdf_id % 256;
  suitebuf[4] = ctx->suite.aead_id / 256;
  suitebuf[5] = ctx->suite.aead_id % 256;
  if (ossl_hpke_labeled_extract(kctx, ks_context + 1, halflen, ((void *)0), 0, OSSL_HPKE_SEC51LABEL, suitebuf, (sizeof((suitebuf))), OSSL_HPKE_PSKIDHASH_LABEL, (unsigned char *)ctx->pskid, pskidlen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 743, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ossl_hpke_labeled_extract(kctx, ks_context + 1 + halflen, halflen, ((void *)0), 0, OSSL_HPKE_SEC51LABEL, suitebuf, (sizeof((suitebuf))), OSSL_HPKE_INFOHASH_LABEL, (unsigned char *)info, infolen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 752, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ks_contextlen = 1 + 2 * halflen;
  secretlen = kdf_info->Nh;
  if (secretlen > 512) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 758, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ossl_hpke_labeled_extract(kctx, secret, secretlen, ctx->shared_secret, ctx->shared_secretlen, OSSL_HPKE_SEC51LABEL, suitebuf, (sizeof((suitebuf))), OSSL_HPKE_SECRET_LABEL, ctx->psk, ctx->psklen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 768, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ctx->suite.aead_id != 65535) {
    ctx->noncelen = aead_info->Nn;
    ctx->nonce = CRYPTO_malloc(ctx->noncelen, "crypto/hpke/hpke.c", 774);
    if (ctx->nonce == ((void *)0))
      goto err;
    if (ossl_hpke_labeled_expand(kctx, ctx->nonce, ctx->noncelen, secret, secretlen, OSSL_HPKE_SEC51LABEL, suitebuf, (sizeof((suitebuf))), OSSL_HPKE_NONCE_LABEL, ks_context, ks_contextlen) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 783, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    ctx->keylen = aead_info->Nk;
    ctx->key = CRYPTO_malloc(ctx->keylen, "crypto/hpke/hpke.c", 787);
    if (ctx->key == ((void *)0))
      goto err;
    if (ossl_hpke_labeled_expand(kctx, ctx->key, ctx->keylen, secret, secretlen, OSSL_HPKE_SEC51LABEL, suitebuf, (sizeof((suitebuf))), OSSL_HPKE_KEY_LABEL, ks_context, ks_contextlen) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 796, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  ctx->exporterseclen = kdf_info->Nh;
  ctx->exportersec = CRYPTO_malloc(ctx->exporterseclen, "crypto/hpke/hpke.c", 801);
  if (ctx->exportersec == ((void *)0))
    goto err;
  if (ossl_hpke_labeled_expand(kctx, ctx->exportersec, ctx->exporterseclen, secret, secretlen, OSSL_HPKE_SEC51LABEL, suitebuf, (sizeof((suitebuf))), OSSL_HPKE_EXP_LABEL, ks_context, ks_contextlen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 810, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  erv = 1;
  err:
  OPENSSL_cleanse(ks_context, 512);
  OPENSSL_cleanse(secret, 512);
  EVP_KDF_CTX_free(kctx);
  return erv;
}

c_fn OSSL_HPKE_CTX * OSSL_HPKE_CTX_new(int mode, OSSL_HPKE_SUITE suite, int role, OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_HPKE_CTX * ctx = ((void *)0);
  const OSSL_HPKE_KEM_INFO * kem_info;
  const OSSL_HPKE_KDF_INFO * kdf_info;
  const OSSL_HPKE_AEAD_INFO * aead_info;
  if (hpke_mode_check(mode) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 836, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (hpke_suite_check(suite, &kem_info, &kdf_info, &aead_info) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 840, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (role != 0 && role != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 844, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/hpke/hpke.c", 847);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->libctx = libctx;
  if (propq != ((void *)0)) {
    ctx->propq = CRYPTO_strdup(propq, "crypto/hpke/hpke.c", 852);
    if (ctx->propq == ((void *)0))
      goto err;
  }
  if (suite.aead_id != 65535) {
    ctx->aead_ciph = EVP_CIPHER_fetch(libctx, aead_info->name, propq);
    if (ctx->aead_ciph == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 859, __func__), ERR_set_error)((15), ((269 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  ctx->role = role;
  ctx->mode = mode;
  ctx->suite = suite;
  ctx->kem_info = kem_info;
  ctx->kdf_info = kdf_info;
  ctx->aead_info = aead_info;
  return ctx;
  err:
  EVP_CIPHER_free(ctx->aead_ciph);
  CRYPTO_free(ctx->propq, "crypto/hpke/hpke.c", 873);
  CRYPTO_free(ctx, "crypto/hpke/hpke.c", 874);
  return ((void *)0);
}

c_fn void OSSL_HPKE_CTX_free(OSSL_HPKE_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  EVP_CIPHER_free(ctx->aead_ciph);
  CRYPTO_free(ctx->propq, "crypto/hpke/hpke.c", 883);
  CRYPTO_clear_free(ctx->exportersec, ctx->exporterseclen, "crypto/hpke/hpke.c", 884);
  CRYPTO_free(ctx->pskid, "crypto/hpke/hpke.c", 885);
  CRYPTO_clear_free(ctx->psk, ctx->psklen, "crypto/hpke/hpke.c", 886);
  CRYPTO_clear_free(ctx->key, ctx->keylen, "crypto/hpke/hpke.c", 887);
  CRYPTO_clear_free(ctx->nonce, ctx->noncelen, "crypto/hpke/hpke.c", 888);
  CRYPTO_clear_free(ctx->shared_secret, ctx->shared_secretlen, "crypto/hpke/hpke.c", 889);
  CRYPTO_clear_free(ctx->ikme, ctx->ikmelen, "crypto/hpke/hpke.c", 890);
  EVP_PKEY_free(ctx->authpriv);
  CRYPTO_free(ctx->authpub, "crypto/hpke/hpke.c", 892);
  CRYPTO_free(ctx, "crypto/hpke/hpke.c", 894);
  return;
}

c_fn int OSSL_HPKE_CTX_set1_psk(OSSL_HPKE_CTX * ctx, const char * pskid, const unsigned char * psk, size_t psklen) {
  if (ctx == ((void *)0) || pskid == ((void *)0) || psk == ((void *)0) || psklen == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 903, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (psklen > 66) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 907, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (psklen < 32) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 911, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (strlen(pskid) > 66) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 915, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (strlen(pskid) == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 919, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->mode != 1 && ctx->mode != 3) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 924, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  CRYPTO_clear_free(ctx->psk, ctx->psklen, "crypto/hpke/hpke.c", 928);
  ctx->psk = CRYPTO_memdup((psk), psklen, "crypto/hpke/hpke.c", 929);
  if (ctx->psk == ((void *)0))
    return 0;
  ctx->psklen = psklen;
  CRYPTO_free(ctx->pskid, "crypto/hpke/hpke.c", 933);
  ctx->pskid = CRYPTO_strdup(pskid, "crypto/hpke/hpke.c", 934);
  if (ctx->pskid == ((void *)0)) {
    CRYPTO_clear_free(ctx->psk, ctx->psklen, "crypto/hpke/hpke.c", 936);
    ctx->psk = ((void *)0);
    ctx->psklen = 0;
    return 0;
  }
  return 1;
}

c_fn int OSSL_HPKE_CTX_set1_ikme(OSSL_HPKE_CTX * ctx, const unsigned char * ikme, size_t ikmelen) {
  if (ctx == ((void *)0) || ikme == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 948, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ikmelen == 0 || ikmelen > 66) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 952, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->role != 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 956, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  CRYPTO_clear_free(ctx->ikme, ctx->ikmelen, "crypto/hpke/hpke.c", 959);
  ctx->ikme = CRYPTO_memdup((ikme), ikmelen, "crypto/hpke/hpke.c", 960);
  if (ctx->ikme == ((void *)0))
    return 0;
  ctx->ikmelen = ikmelen;
  return 1;
}

c_fn int OSSL_HPKE_CTX_set1_authpriv(OSSL_HPKE_CTX * ctx, EVP_PKEY * priv) {
  if (ctx == ((void *)0) || priv == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 970, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->mode != 2 && ctx->mode != 3) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 975, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->role != 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 979, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  EVP_PKEY_free(ctx->authpriv);
  ctx->authpriv = EVP_PKEY_dup(priv);
  if (ctx->authpriv == ((void *)0))
    return 0;
  return 1;
}

c_fn int OSSL_HPKE_CTX_set1_authpub(OSSL_HPKE_CTX * ctx, const unsigned char * pub, size_t publen) {
  int erv = 0;
  EVP_PKEY * pubp = ((void *)0);
  unsigned char * lpub = ((void *)0);
  size_t lpublen = 0;
  const OSSL_HPKE_KEM_INFO * kem_info = ((void *)0);
  if (ctx == ((void *)0) || pub == ((void *)0) || publen == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 999, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->mode != 2 && ctx->mode != 3) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1004, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->role != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1008, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  kem_info = ossl_HPKE_KEM_INFO_find_id(ctx->suite.kem_id);
  if (kem_info == ((void *)0))
    return 0;
  if (hpke_kem_id_nist_curve(ctx->suite.kem_id) == 1) {
    pubp = evp_pkey_new_raw_nist_public_key(ctx->libctx, ctx->propq, kem_info->groupname, pub, publen);
  } else {
    pubp = EVP_PKEY_new_raw_public_key_ex(ctx->libctx, kem_info->keytype, ctx->propq, pub, publen);
  }
  if (pubp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1027, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  lpub = CRYPTO_malloc(512, "crypto/hpke/hpke.c", 1034);
  if (lpub == ((void *)0))
    goto err;
  if (EVP_PKEY_get_octet_string_param(pubp, OSSL_PKEY_PARAM_encoded_public_key, lpub, 512, &lpublen) != 1) {
    CRYPTO_free(lpub, "crypto/hpke/hpke.c", 1041);
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1042, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  CRYPTO_free(ctx->authpub, "crypto/hpke/hpke.c", 1046);
  ctx->authpub = lpub;
  ctx->authpublen = lpublen;
  erv = 1;
  err:
  EVP_PKEY_free(pubp);
  return erv;
}

c_fn int OSSL_HPKE_CTX_get_seq(OSSL_HPKE_CTX * ctx, uint64_t * seq) {
  if (ctx == ((void *)0) || seq == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1059, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  *seq = ctx->seq;
  return 1;
}

c_fn int OSSL_HPKE_CTX_set_seq(OSSL_HPKE_CTX * ctx, uint64_t seq) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1069, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->role == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1078, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ctx->seq = seq;
  return 1;
}

c_fn int OSSL_HPKE_encap(OSSL_HPKE_CTX * ctx, unsigned char * enc, size_t * enclen, const unsigned char * pub, size_t publen, const unsigned char * info, size_t infolen) {
  int erv = 1;
  size_t minenc = 0;
  if (ctx == ((void *)0) || enc == ((void *)0) || enclen == ((void *)0) || *enclen == 0 || pub == ((void *)0) || publen == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1095, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->role != 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1099, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (infolen > 1024) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1103, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (infolen > 0 && info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1107, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  minenc = OSSL_HPKE_get_public_encap_size(ctx->suite);
  if (minenc == 0 || minenc > *enclen) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1112, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->shared_secret != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1117, __func__), ERR_set_error)((15), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (hpke_encap(ctx, enc, enclen, pub, publen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1121, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  erv = hpke_do_middle(ctx, info, infolen);
  return erv;
}

c_fn int OSSL_HPKE_decap(OSSL_HPKE_CTX * ctx, const unsigned char * enc, size_t enclen, EVP_PKEY * recippriv, const unsigned char * info, size_t infolen) {
  int erv = 1;
  size_t minenc = 0;
  if (ctx == ((void *)0) || enc == ((void *)0) || enclen == 0 || recippriv == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1142, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->role != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1146, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (infolen > 1024) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1150, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (infolen > 0 && info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1154, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  minenc = OSSL_HPKE_get_public_encap_size(ctx->suite);
  if (minenc == 0 || minenc > enclen) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1159, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->shared_secret != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1164, __func__), ERR_set_error)((15), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  erv = hpke_decap(ctx, enc, enclen, recippriv);
  if (erv != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1169, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  erv = hpke_do_middle(ctx, info, infolen);
  return erv;
}

c_fn int OSSL_HPKE_seal(OSSL_HPKE_CTX * ctx, unsigned char * ct, size_t * ctlen, const unsigned char * aad, size_t aadlen, const unsigned char * pt, size_t ptlen) {
  unsigned char seqbuf[12];
  size_t seqlen = 0;
  if (ctx == ((void *)0) || ct == ((void *)0) || ctlen == ((void *)0) || *ctlen == 0 || (pt == ((void *)0) && ptlen != 0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1191, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->role != 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1195, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((ctx->seq + 1) == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1199, __func__), ERR_set_error)((15), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->key == ((void *)0) || ctx->nonce == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1204, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  seqlen = hpke_seqnonce2buf(ctx, seqbuf, (sizeof((seqbuf))));
  if (seqlen == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1209, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (hpke_aead_enc(ctx, seqbuf, aad, aadlen, pt, ptlen, ct, ctlen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1213, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    OPENSSL_cleanse(seqbuf, (sizeof((seqbuf))));
    return 0;
  } else {
    ctx->seq++;
  }
  OPENSSL_cleanse(seqbuf, (sizeof((seqbuf))));
  return 1;
}

c_fn int OSSL_HPKE_open(OSSL_HPKE_CTX * ctx, unsigned char * pt, size_t * ptlen, const unsigned char * aad, size_t aadlen, const unsigned char * ct, size_t ctlen) {
  unsigned char seqbuf[12];
  size_t seqlen = 0;
  if (ctx == ((void *)0) || ptlen == ((void *)0) || (pt == ((void *)0) && *ptlen != 0) || ct == ((void *)0) || ctlen == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1233, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->role != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1237, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((ctx->seq + 1) == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1241, __func__), ERR_set_error)((15), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->key == ((void *)0) || ctx->nonce == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1246, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  seqlen = hpke_seqnonce2buf(ctx, seqbuf, (sizeof((seqbuf))));
  if (seqlen == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1251, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (hpke_aead_dec(ctx, seqbuf, aad, aadlen, ct, ctlen, pt, ptlen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1255, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    OPENSSL_cleanse(seqbuf, (sizeof((seqbuf))));
    return 0;
  }
  ctx->seq++;
  OPENSSL_cleanse(seqbuf, (sizeof((seqbuf))));
  return 1;
}

c_fn int OSSL_HPKE_export(OSSL_HPKE_CTX * ctx, unsigned char * secret, size_t secretlen, const unsigned char * label, size_t labellen) {
  int erv = 0;
  EVP_KDF_CTX * kctx = ((void *)0);
  unsigned char suitebuf[6];
  const char * mdname = ((void *)0);
  const OSSL_HPKE_KDF_INFO * kdf_info = ((void *)0);
  if (ctx == ((void *)0) || secret == ((void *)0) || secretlen == 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1275, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (labellen > 66) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1279, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (labellen > 0 && label == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1283, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->exportersec == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1287, __func__), ERR_set_error)((15), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  kdf_info = ossl_HPKE_KDF_INFO_find_id(ctx->suite.kdf_id);
  if (kdf_info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1292, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  mdname = kdf_info->mdname;
  kctx = ossl_kdf_ctx_create("HKDF", mdname, ctx->libctx, ctx->propq);
  if (kctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1298, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  suitebuf[0] = ctx->suite.kem_id / 256;
  suitebuf[1] = ctx->suite.kem_id % 256;
  suitebuf[2] = ctx->suite.kdf_id / 256;
  suitebuf[3] = ctx->suite.kdf_id % 256;
  suitebuf[4] = ctx->suite.aead_id / 256;
  suitebuf[5] = ctx->suite.aead_id % 256;
  erv = ossl_hpke_labeled_expand(kctx, secret, secretlen, ctx->exportersec, ctx->exporterseclen, OSSL_HPKE_SEC51LABEL, suitebuf, (sizeof((suitebuf))), OSSL_HPKE_EXP_SEC_LABEL, label, labellen);
  EVP_KDF_CTX_free(kctx);
  if (erv != 1)
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1316, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return erv;
}

c_fn int OSSL_HPKE_keygen(OSSL_HPKE_SUITE suite, unsigned char * pub, size_t * publen, EVP_PKEY * * priv, const unsigned char * ikm, size_t ikmlen, OSSL_LIB_CTX * libctx, const char * propq) {
  int erv = 0;
  EVP_PKEY_CTX * pctx = ((void *)0);
  EVP_PKEY * skR = ((void *)0);
  const OSSL_HPKE_KEM_INFO * kem_info = ((void *)0);
  OSSL_PARAM params[3];
  OSSL_PARAM * p = params;
  if (pub == ((void *)0) || publen == ((void *)0) || *publen == 0 || priv == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1332, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (hpke_suite_check(suite, &kem_info, ((void *)0), ((void *)0)) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1336, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((ikmlen > 0 && ikm == ((void *)0)) || (ikmlen == 0 && ikm != ((void *)0)) || ikmlen > 66) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1342, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (hpke_kem_id_nist_curve(suite.kem_id) == 1) {
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_group_name, (char *)kem_info->groupname, 0);
    pctx = EVP_PKEY_CTX_new_from_name(libctx, "EC", propq);
  } else {
    pctx = EVP_PKEY_CTX_new_from_name(libctx, kem_info->keytype, propq);
  }
  if (pctx == ((void *)0) || EVP_PKEY_keygen_init(pctx) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1355, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ikm != ((void *)0))
    *p++ = OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_dhkem_ikm, (char *)ikm, ikmlen);
  *p = OSSL_PARAM_construct_end();
  if (EVP_PKEY_CTX_set_params(pctx, params) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1363, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_generate(pctx, &skR) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1367, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  EVP_PKEY_CTX_free(pctx);
  pctx = ((void *)0);
  if (EVP_PKEY_get_octet_string_param(skR, OSSL_PKEY_PARAM_encoded_public_key, pub, *publen, publen) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1375, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  *priv = skR;
  erv = 1;
  err:
  if (erv != 1)
    EVP_PKEY_free(skR);
  EVP_PKEY_CTX_free(pctx);
  return erv;
}

c_fn int OSSL_HPKE_suite_check(OSSL_HPKE_SUITE suite) {
  return hpke_suite_check(suite, ((void *)0), ((void *)0), ((void *)0));
}

c_fn int OSSL_HPKE_get_grease_value(const OSSL_HPKE_SUITE * suite_in, OSSL_HPKE_SUITE * suite, unsigned char * enc, size_t * enclen, unsigned char * ct, size_t ctlen, OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_HPKE_SUITE chosen;
  size_t plen = 0;
  const OSSL_HPKE_KEM_INFO * kem_info = ((void *)0);
  const OSSL_HPKE_AEAD_INFO * aead_info = ((void *)0);
  EVP_PKEY * fakepriv = ((void *)0);
  if (enc == ((void *)0) || enclen == 0 || ct == ((void *)0) || ctlen == 0 || suite == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1407, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (suite_in == ((void *)0)) {
    if (hpke_random_suite(libctx, propq, &chosen) != 1) {
      (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1413, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  } else {
    chosen = *suite_in;
  }
  if (hpke_suite_check(chosen, &kem_info, ((void *)0), &aead_info) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1420, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  *suite = chosen;
  if (aead_info->taglen >= ctlen) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1426, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  plen = kem_info->Npk;
  if (plen > *enclen) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1432, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (OSSL_HPKE_keygen(chosen, enc, enclen, &fakepriv, ((void *)0), 0, libctx, propq) != 1) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1445, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  EVP_PKEY_free(fakepriv);
  if (RAND_bytes_ex(libctx, ct, ctlen, 0) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/hpke/hpke.c", 1450, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  return 1;
  err:
  return 0;
}

c_fn int OSSL_HPKE_str2suite(const char * str, OSSL_HPKE_SUITE * suite) {
  return ossl_hpke_str2suite(str, suite);
}

c_fn size_t OSSL_HPKE_get_ciphertext_size(OSSL_HPKE_SUITE suite, size_t clearlen) {
  size_t enclen = 0;
  size_t cipherlen = 0;
  if (hpke_expansion(suite, &enclen, clearlen, &cipherlen) != 1)
    return 0;
  return cipherlen;
}

c_fn size_t OSSL_HPKE_get_public_encap_size(OSSL_HPKE_SUITE suite) {
  size_t enclen = 0;
  size_t cipherlen = 0;
  size_t clearlen = 16;
  if (hpke_expansion(suite, &enclen, clearlen, &cipherlen) != 1)
    return 0;
  return enclen;
}

c_fn size_t OSSL_HPKE_get_recommended_ikmelen(OSSL_HPKE_SUITE suite) {
  const OSSL_HPKE_KEM_INFO * kem_info = ((void *)0);
  if (hpke_suite_check(suite, &kem_info, ((void *)0), ((void *)0)) != 1)
    return 0;
  if (kem_info == ((void *)0))
    return 0;
  return kem_info->Nsk;
}

c_tu_end sourceTU

end OpenSSL.CryptoHpke.Hpke
