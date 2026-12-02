import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.P5Scrypt

open C99

c_tu_begin sourceTU "crypto/asn1/p5_scrypt.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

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

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn const ASN1_ITEM * ASN1_ITEM_EXP(void);

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto ASN1_TYPE * ASN1_TYPE_pack_sequence(const ASN1_ITEM * it, void * s, ASN1_TYPE * * t);

c_proto void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto int ASN1_INTEGER_set_int64(ASN1_INTEGER * a, int64_t r);

c_proto int ASN1_INTEGER_get_uint64(uint64_t * pr, const ASN1_INTEGER * a);

c_proto int ASN1_INTEGER_set_uint64(ASN1_INTEGER * a, uint64_t r);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_struct ASN1_ITEM_st {
  char itype;
  long utype;
  const ASN1_TEMPLATE * templates;
  long tcount;
  const void * funcs;
  long size;
  const char * sname;
};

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

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_type(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_param_to_asn1(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto int EVP_PBE_scrypt(const char * pass, size_t passlen, const unsigned char * salt, size_t saltlen, uint64_t N, uint64_t r, uint64_t p, uint64_t maxmem, unsigned char * key, size_t keylen);

c_proto int EVP_PBE_scrypt_ex(const char * pass, size_t passlen, const unsigned char * salt, size_t saltlen, uint64_t N, uint64_t r, uint64_t p, uint64_t maxmem, unsigned char * key, size_t keylen, OSSL_LIB_CTX * ctx, const char * propq);

c_proto int PKCS5_v2_scrypt_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct PBE2PARAM_st {
  X509_ALGOR * keyfunc;
  X509_ALGOR * encryption;
};

c_typedef struct PBE2PARAM_st PBE2PARAM;

c_struct SCRYPT_PARAMS_st {
  ASN1_OCTET_STRING * salt;
  ASN1_INTEGER * costParameter;
  ASN1_INTEGER * blockSize;
  ASN1_INTEGER * parallelizationParameter;
  ASN1_INTEGER * keyLength;
};

c_typedef struct SCRYPT_PARAMS_st SCRYPT_PARAMS;

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern PBE2PARAM * PBE2PARAM_new(void);

c_proto extern void PBE2PARAM_free(PBE2PARAM * a);

c_proto extern const ASN1_ITEM * PBE2PARAM_it(void);

c_proto extern SCRYPT_PARAMS * SCRYPT_PARAMS_new(void);

c_proto extern void SCRYPT_PARAMS_free(SCRYPT_PARAMS * a);

c_proto extern const ASN1_ITEM * SCRYPT_PARAMS_it(void);

c_proto int RAND_bytes(unsigned char * buf, int num);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
};

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_global static const ASN1_TEMPLATE SCRYPT_PARAMS_seq_tt[5] = { { (0), (0), __builtin_offsetof(SCRYPT_PARAMS, salt), "salt", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(SCRYPT_PARAMS, costParameter), "costParameter", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(SCRYPT_PARAMS, blockSize), "blockSize", (ASN1_INTEGER_it) }, { (0), (0), __builtin_offsetof(SCRYPT_PARAMS, parallelizationParameter), "parallelizationParameter", (ASN1_INTEGER_it) }, { ((1)), (0), __builtin_offsetof(SCRYPT_PARAMS, keyLength), "keyLength", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * SCRYPT_PARAMS_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, SCRYPT_PARAMS_seq_tt, (sizeof((SCRYPT_PARAMS_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(SCRYPT_PARAMS)), "SCRYPT_PARAMS" };
  return &local_it;
}

c_fn SCRYPT_PARAMS * d2i_SCRYPT_PARAMS(SCRYPT_PARAMS * * a, const unsigned char * * in, long len) {
  return (SCRYPT_PARAMS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (SCRYPT_PARAMS_it()));
}

c_fn int i2d_SCRYPT_PARAMS(const SCRYPT_PARAMS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (SCRYPT_PARAMS_it()));
}

c_fn SCRYPT_PARAMS * SCRYPT_PARAMS_new(void) {
  return (SCRYPT_PARAMS *)ASN1_item_new((SCRYPT_PARAMS_it()));
}

c_fn void SCRYPT_PARAMS_free(SCRYPT_PARAMS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (SCRYPT_PARAMS_it()));
}

c_proto static X509_ALGOR * pkcs5_scrypt_set(const unsigned char * salt, int saltlen, size_t keylen, uint64_t N, uint64_t r, uint64_t p);

c_fn X509_ALGOR * PKCS5_pbe2_set_scrypt(const EVP_CIPHER * cipher, const unsigned char * salt, int saltlen, unsigned char * aiv, uint64_t N, uint64_t r, uint64_t p) {
  X509_ALGOR * scheme = ((void *)0);
  X509_ALGOR * ret = ((void *)0);
  int alg_nid;
  int ivlen;
  size_t keylen = 0;
  EVP_CIPHER_CTX * ctx = ((void *)0);
  unsigned char iv[16];
  PBE2PARAM * pbe2 = ((void *)0);
  if (!cipher) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 56, __func__), ERR_set_error)((13), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (EVP_PBE_scrypt(((void *)0), 0, ((void *)0), 0, N, r, p, 0, ((void *)0), 0) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 61, __func__), ERR_set_error)((13), (227), ((void *)0));
    goto err;
  }
  alg_nid = EVP_CIPHER_get_type(cipher);
  if (alg_nid == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 67, __func__), ERR_set_error)((13), (108), ((void *)0));
    goto err;
  }
  pbe2 = PBE2PARAM_new();
  if (pbe2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 73, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  scheme = pbe2->encryption;
  scheme->algorithm = OBJ_nid2obj(alg_nid);
  scheme->parameter = ASN1_TYPE_new();
  if (scheme->parameter == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 83, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ivlen = EVP_CIPHER_get_iv_length(cipher);
  if (ivlen > 0) {
    if (aiv)
      memcpy(iv, aiv, ivlen);
    else
      if (RAND_bytes(iv, ivlen) <= 0)
        goto err;
  }
  ctx = EVP_CIPHER_CTX_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 98, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_CipherInit_ex(ctx, cipher, ((void *)0), ((void *)0), iv, 0) == 0)
    goto err;
  if (EVP_CIPHER_param_to_asn1(ctx, scheme->parameter) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 106, __func__), ERR_set_error)((13), (114), ((void *)0));
    goto err;
  }
  EVP_CIPHER_CTX_free(ctx);
  ctx = ((void *)0);
  if (alg_nid == 37)
    keylen = EVP_CIPHER_get_key_length(cipher);
  X509_ALGOR_free(pbe2->keyfunc);
  pbe2->keyfunc = pkcs5_scrypt_set(salt, saltlen, keylen, N, r, p);
  if (pbe2->keyfunc == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 124, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret = X509_ALGOR_new();
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 132, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->algorithm = OBJ_nid2obj(161);
  if (ASN1_TYPE_pack_sequence((PBE2PARAM_it()), pbe2, &ret->parameter) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 143, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  PBE2PARAM_free(pbe2);
  pbe2 = ((void *)0);
  return ret;
  err:
  PBE2PARAM_free(pbe2);
  X509_ALGOR_free(ret);
  EVP_CIPHER_CTX_free(ctx);
  return ((void *)0);
}

c_fn static X509_ALGOR * pkcs5_scrypt_set(const unsigned char * salt, int saltlen, size_t keylen, uint64_t N, uint64_t r, uint64_t p) {
  X509_ALGOR * keyfunc = ((void *)0);
  SCRYPT_PARAMS * sparam = SCRYPT_PARAMS_new();
  if (sparam == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 168, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!saltlen)
    saltlen = 16;
  if (ossl_asn1_string_set1_data(sparam->salt, salt, saltlen) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 177, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (salt == ((void *)0) && RAND_bytes(sparam->salt->data, saltlen) <= 0)
    goto err;
  if (ASN1_INTEGER_set_uint64(sparam->costParameter, N) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 185, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (ASN1_INTEGER_set_uint64(sparam->blockSize, r) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 190, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (ASN1_INTEGER_set_uint64(sparam->parallelizationParameter, p) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 195, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (keylen > 0) {
    sparam->keyLength = ASN1_INTEGER_new();
    if (sparam->keyLength == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 204, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (ASN1_INTEGER_set_int64(sparam->keyLength, keylen) == 0) {
      (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 208, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  keyfunc = X509_ALGOR_new();
  if (keyfunc == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 217, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  keyfunc->algorithm = OBJ_nid2obj(973);
  if (ASN1_TYPE_pack_sequence((SCRYPT_PARAMS_it()), sparam, &keyfunc->parameter) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 228, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  SCRYPT_PARAMS_free(sparam);
  return keyfunc;
  err:
  SCRYPT_PARAMS_free(sparam);
  X509_ALGOR_free(keyfunc);
  return ((void *)0);
}

c_fn int PKCS5_v2_scrypt_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char * salt;
  unsigned char key[64];
  uint64_t p;
  uint64_t r;
  uint64_t N;
  size_t saltlen;
  size_t keylen = 0;
  int t;
  int rv = 0;
  SCRYPT_PARAMS * sparam = ((void *)0);
  if (EVP_CIPHER_CTX_get0_cipher(ctx) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 254, __func__), ERR_set_error)((6), (131), ((void *)0));
    goto err;
  }
  sparam = ASN1_TYPE_unpack_sequence((SCRYPT_PARAMS_it()), param);
  if (sparam == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 263, __func__), ERR_set_error)((6), (114), ((void *)0));
    goto err;
  }
  t = EVP_CIPHER_CTX_get_key_length(ctx);
  if (t < 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 269, __func__), ERR_set_error)((6), (130), ((void *)0));
    goto err;
  }
  keylen = t;
  if (sparam->keyLength) {
    uint64_t spkeylen;
    if ((ASN1_INTEGER_get_uint64(&spkeylen, sparam->keyLength) == 0) || (spkeylen != keylen)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 280, __func__), ERR_set_error)((6), (123), ((void *)0));
      goto err;
    }
  }
  if (ASN1_INTEGER_get_uint64(&N, sparam->costParameter) == 0 || ASN1_INTEGER_get_uint64(&r, sparam->blockSize) == 0 || ASN1_INTEGER_get_uint64(&p, sparam->parallelizationParameter) == 0 || EVP_PBE_scrypt_ex(((void *)0), 0, ((void *)0), 0, N, r, p, 0, ((void *)0), 0, libctx, propq) == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_scrypt.c", 291, __func__), ERR_set_error)((6), (171), ((void *)0));
    goto err;
  }
  salt = sparam->salt->data;
  saltlen = sparam->salt->length;
  if (EVP_PBE_scrypt_ex(pass, passlen, salt, saltlen, N, r, p, 0, key, keylen, libctx, propq) == 0)
    goto err;
  rv = EVP_CipherInit_ex(ctx, ((void *)0), ((void *)0), key, ((void *)0), en_de);
  err:
  if (keylen)
    OPENSSL_cleanse(key, keylen);
  SCRYPT_PARAMS_free(sparam);
  return rv;
}

c_fn int PKCS5_v2_scrypt_keyivgen(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de) {
  return PKCS5_v2_scrypt_keyivgen_ex(ctx, pass, passlen, param, c, md, en_de, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.P5Scrypt
