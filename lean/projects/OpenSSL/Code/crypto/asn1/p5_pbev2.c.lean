import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.P5Pbev2

open C99

c_tu_begin sourceTU "crypto/asn1/p5_pbev2.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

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

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto ASN1_TYPE * ASN1_TYPE_pack_sequence(const ASN1_ITEM * it, void * s, ASN1_TYPE * * t);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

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

c_proto X509_ALGOR * ossl_X509_ALGOR_from_nid(int nid, int ptype, void * pval);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_type(const EVP_CIPHER * cipher);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto int EVP_CIPHER_param_to_asn1(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct PBE2PARAM_st {
  X509_ALGOR * keyfunc;
  X509_ALGOR * encryption;
};

c_typedef struct PBE2PARAM_st PBE2PARAM;

c_struct PBKDF2PARAM_st {
  ASN1_TYPE * salt;
  ASN1_INTEGER * iter;
  ASN1_INTEGER * keylength;
  X509_ALGOR * prf;
};

c_typedef struct PBKDF2PARAM_st PBKDF2PARAM;

c_typedef struct {
  X509_ALGOR * keyDerivationFunc;
  X509_ALGOR * messageAuthScheme;
} PBMAC1PARAM;

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern PBE2PARAM * PBE2PARAM_new(void);

c_proto extern void PBE2PARAM_free(PBE2PARAM * a);

c_proto extern const ASN1_ITEM * PBE2PARAM_it(void);

c_proto extern PBKDF2PARAM * PBKDF2PARAM_new(void);

c_proto extern void PBKDF2PARAM_free(PBKDF2PARAM * a);

c_proto extern const ASN1_ITEM * PBKDF2PARAM_it(void);

c_proto extern const ASN1_ITEM * PBMAC1PARAM_it(void);

c_proto X509_ALGOR * PKCS5_pbe2_set_iv_ex(const EVP_CIPHER * cipher, int iter, unsigned char * salt, int saltlen, unsigned char * aiv, int prf_nid, OSSL_LIB_CTX * libctx);

c_proto X509_ALGOR * PKCS5_pbkdf2_set_ex(int iter, unsigned char * salt, int saltlen, int prf_nid, int keylen, OSSL_LIB_CTX * libctx);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_global static const ASN1_TEMPLATE PBE2PARAM_seq_tt[2] = { { (0), (0), __builtin_offsetof(PBE2PARAM, keyfunc), "keyfunc", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(PBE2PARAM, encryption), "encryption", (X509_ALGOR_it) } };

c_fn const ASN1_ITEM * PBE2PARAM_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PBE2PARAM_seq_tt, (sizeof((PBE2PARAM_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PBE2PARAM)), "PBE2PARAM" };
  return &local_it;
}

c_fn PBE2PARAM * d2i_PBE2PARAM(PBE2PARAM * * a, const unsigned char * * in, long len) {
  return (PBE2PARAM *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PBE2PARAM_it()));
}

c_fn int i2d_PBE2PARAM(const PBE2PARAM * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PBE2PARAM_it()));
}

c_fn PBE2PARAM * PBE2PARAM_new(void) {
  return (PBE2PARAM *)ASN1_item_new((PBE2PARAM_it()));
}

c_fn void PBE2PARAM_free(PBE2PARAM * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PBE2PARAM_it()));
}

c_global static const ASN1_TEMPLATE PBKDF2PARAM_seq_tt[4] = { { (0), (0), __builtin_offsetof(PBKDF2PARAM, salt), "salt", (ASN1_ANY_it) }, { (0), (0), __builtin_offsetof(PBKDF2PARAM, iter), "iter", (ASN1_INTEGER_it) }, { ((1)), (0), __builtin_offsetof(PBKDF2PARAM, keylength), "keylength", (ASN1_INTEGER_it) }, { ((1)), (0), __builtin_offsetof(PBKDF2PARAM, prf), "prf", (X509_ALGOR_it) } };

c_fn const ASN1_ITEM * PBKDF2PARAM_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PBKDF2PARAM_seq_tt, (sizeof((PBKDF2PARAM_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PBKDF2PARAM)), "PBKDF2PARAM" };
  return &local_it;
}

c_fn PBKDF2PARAM * d2i_PBKDF2PARAM(PBKDF2PARAM * * a, const unsigned char * * in, long len) {
  return (PBKDF2PARAM *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PBKDF2PARAM_it()));
}

c_fn int i2d_PBKDF2PARAM(const PBKDF2PARAM * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PBKDF2PARAM_it()));
}

c_fn PBKDF2PARAM * PBKDF2PARAM_new(void) {
  return (PBKDF2PARAM *)ASN1_item_new((PBKDF2PARAM_it()));
}

c_fn void PBKDF2PARAM_free(PBKDF2PARAM * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PBKDF2PARAM_it()));
}

c_global static const ASN1_TEMPLATE PBMAC1PARAM_seq_tt[2] = { { (0), (0), __builtin_offsetof(PBMAC1PARAM, keyDerivationFunc), "keyDerivationFunc", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(PBMAC1PARAM, messageAuthScheme), "messageAuthScheme", (X509_ALGOR_it) } };

c_fn const ASN1_ITEM * PBMAC1PARAM_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, PBMAC1PARAM_seq_tt, (sizeof((PBMAC1PARAM_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(PBMAC1PARAM)), "PBMAC1PARAM" };
  return &local_it;
}

c_fn PBMAC1PARAM * d2i_PBMAC1PARAM(PBMAC1PARAM * * a, const unsigned char * * in, long len) {
  return (PBMAC1PARAM *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (PBMAC1PARAM_it()));
}

c_fn int i2d_PBMAC1PARAM(const PBMAC1PARAM * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (PBMAC1PARAM_it()));
}

c_fn PBMAC1PARAM * PBMAC1PARAM_new(void) {
  return (PBMAC1PARAM *)ASN1_item_new((PBMAC1PARAM_it()));
}

c_fn void PBMAC1PARAM_free(PBMAC1PARAM * a) {
  ASN1_item_free((ASN1_VALUE *)a, (PBMAC1PARAM_it()));
}

c_fn X509_ALGOR * PKCS5_pbe2_set_iv_ex(const EVP_CIPHER * cipher, int iter, unsigned char * salt, int saltlen, unsigned char * aiv, int prf_nid, OSSL_LIB_CTX * libctx) {
  X509_ALGOR * scheme = ((void *)0);
  X509_ALGOR * ret = ((void *)0);
  int alg_nid;
  int keylen;
  int ivlen;
  EVP_CIPHER_CTX * ctx = ((void *)0);
  unsigned char iv[16];
  PBE2PARAM * pbe2 = ((void *)0);
  alg_nid = EVP_CIPHER_get_type(cipher);
  if (alg_nid == 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 64, __func__), ERR_set_error)((13), (108), ((void *)0));
    goto err;
  }
  if ((pbe2 = PBE2PARAM_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 69, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  scheme = pbe2->encryption;
  scheme->algorithm = OBJ_nid2obj(alg_nid);
  if ((scheme->parameter = ASN1_TYPE_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 77, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ivlen = EVP_CIPHER_get_iv_length(cipher);
  if (ivlen > 0) {
    if (aiv)
      memcpy(iv, aiv, ivlen);
    else
      if (RAND_bytes_ex(libctx, iv, ivlen, 0) <= 0)
        goto err;
  }
  ctx = EVP_CIPHER_CTX_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 92, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EVP_CipherInit_ex(ctx, cipher, ((void *)0), ((void *)0), iv, 0))
    goto err;
  if (EVP_CIPHER_param_to_asn1(ctx, scheme->parameter) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 100, __func__), ERR_set_error)((13), (114), ((void *)0));
    goto err;
  }
  ERR_set_mark();
  if ((prf_nid == -1) && EVP_CIPHER_CTX_ctrl(ctx, 7, 0, &prf_nid) <= 0) {
    prf_nid = 799;
  }
  ERR_pop_to_mark();
  EVP_CIPHER_CTX_free(ctx);
  ctx = ((void *)0);
  if (alg_nid == 37)
    keylen = EVP_CIPHER_get_key_length(cipher);
  else
    keylen = -1;
  X509_ALGOR_free(pbe2->keyfunc);
  pbe2->keyfunc = PKCS5_pbkdf2_set_ex(iter, salt, saltlen, prf_nid, keylen, libctx);
  if (pbe2->keyfunc == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 130, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((ret = X509_ALGOR_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 137, __func__), ERR_set_error)((13), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret->algorithm = OBJ_nid2obj(161);
  if (!ASN1_TYPE_pack_sequence((PBE2PARAM_it()), pbe2, &ret->parameter)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 147, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  PBE2PARAM_free(pbe2);
  pbe2 = ((void *)0);
  return ret;
  err:
  EVP_CIPHER_CTX_free(ctx);
  PBE2PARAM_free(pbe2);
  X509_ALGOR_free(ret);
  return ((void *)0);
}

c_fn X509_ALGOR * PKCS5_pbe2_set_iv(const EVP_CIPHER * cipher, int iter, unsigned char * salt, int saltlen, unsigned char * aiv, int prf_nid) {
  return PKCS5_pbe2_set_iv_ex(cipher, iter, salt, saltlen, aiv, prf_nid, ((void *)0));
}

c_fn X509_ALGOR * PKCS5_pbe2_set(const EVP_CIPHER * cipher, int iter, unsigned char * salt, int saltlen) {
  return PKCS5_pbe2_set_iv_ex(cipher, iter, salt, saltlen, ((void *)0), -1, ((void *)0));
}

c_fn X509_ALGOR * PKCS5_pbkdf2_set_ex(int iter, unsigned char * salt, int saltlen, int prf_nid, int keylen, OSSL_LIB_CTX * libctx) {
  X509_ALGOR * keyfunc = ((void *)0);
  PBKDF2PARAM * kdf = ((void *)0);
  ASN1_OCTET_STRING * osalt = ((void *)0);
  if ((kdf = PBKDF2PARAM_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 189, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((osalt = ASN1_OCTET_STRING_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 193, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  kdf->salt->value.octet_string = osalt;
  kdf->salt->type = 4;
  if (saltlen < 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 201, __func__), ERR_set_error)((13), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (salt == ((void *)0) && saltlen == 0)
    saltlen = 16;
  if (saltlen > 0) {
    if ((osalt->data = CRYPTO_malloc(saltlen, "crypto/asn1/p5_pbev2.c", 207)) == ((void *)0))
      goto err;
    osalt->length = saltlen;
    if (salt) {
      memcpy(osalt->data, salt, saltlen);
    } else
      if (RAND_bytes_ex(libctx, osalt->data, saltlen, 0) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 215, __func__), ERR_set_error)((13), ((36 | (2 << 18L))), ((void *)0));
        goto err;
      }
  }
  if (iter <= 0)
    iter = 2048;
  if (!ASN1_INTEGER_set(kdf->iter, iter)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 224, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (keylen > 0) {
    if ((kdf->keylength = ASN1_INTEGER_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 232, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!ASN1_INTEGER_set(kdf->keylength, keylen)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 236, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (prf_nid > 0 && prf_nid != 163) {
    kdf->prf = ossl_X509_ALGOR_from_nid(prf_nid, 5, ((void *)0));
    if (kdf->prf == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 245, __func__), ERR_set_error)((13), ((11 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  keyfunc = X509_ALGOR_new();
  if (keyfunc == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 254, __func__), ERR_set_error)((13), ((11 | (2 << 18L))), ((void *)0));
    goto err;
  }
  keyfunc->algorithm = OBJ_nid2obj(69);
  if (!ASN1_TYPE_pack_sequence((PBKDF2PARAM_it()), kdf, &keyfunc->parameter)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/p5_pbev2.c", 264, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  PBKDF2PARAM_free(kdf);
  return keyfunc;
  err:
  PBKDF2PARAM_free(kdf);
  X509_ALGOR_free(keyfunc);
  return ((void *)0);
}

c_fn X509_ALGOR * PKCS5_pbkdf2_set(int iter, unsigned char * salt, int saltlen, int prf_nid, int keylen) {
  return PKCS5_pbkdf2_set_ex(iter, salt, saltlen, prf_nid, keylen, ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.P5Pbev2
