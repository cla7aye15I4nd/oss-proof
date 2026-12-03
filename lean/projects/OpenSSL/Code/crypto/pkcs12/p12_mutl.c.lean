import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPkcs12.P12Mutl

open C99

c_tu_begin sourceTU "crypto/pkcs12/p12_mutl.c"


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

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_fwd struct stack_st_X509_ALGOR;

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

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

c_proto ASN1_TYPE * ASN1_TYPE_pack_sequence(const ASN1_ITEM * it, void * s, ASN1_TYPE * * t);

c_proto void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_safe_getenv(const char * name);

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

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int OBJ_txt2nid(const char * s);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto const EVP_MD * EVP_sha256(void);

c_proto unsigned char * EVP_Q_mac(OSSL_LIB_CTX * libctx, const char * name, const char * propq, const char * subalg, const OSSL_PARAM * params, const void * key, size_t keylen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outsize, size_t * outlen);

c_proto int PKCS5_PBKDF2_HMAC(const char * pass, int passlen, const unsigned char * salt, int saltlen, int iter, const EVP_MD * digest, int keylen, unsigned char * out);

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

c_proto int ossl_pkcs5_pbkdf2_hmac_ex(const char * pass, int passlen, const unsigned char * salt, int saltlen, int iter, const EVP_MD * digest, int keylen, unsigned char * out, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_md2hmacnid(int mdnid);

c_proto int ossl_hmac2mdnid(int hmac_nid);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_CRL;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct X509_sig_st;

c_typedef struct X509_sig_st X509_SIG;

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

c_struct PKCS7_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct PKCS7_CTX_st PKCS7_CTX;

c_fwd struct stack_st_PKCS7_SIGNER_INFO;

c_fwd struct stack_st_PKCS7_RECIP_INFO;

c_fwd struct pkcs7_st;

c_struct pkcs7_signed_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  struct pkcs7_st * contents;
};

c_typedef struct pkcs7_signed_st PKCS7_SIGNED;

c_struct pkcs7_enc_content_st {
  ASN1_OBJECT * content_type;
  X509_ALGOR * algorithm;
  ASN1_OCTET_STRING * enc_data;
  const EVP_CIPHER * cipher;
  const PKCS7_CTX * ctx;
};

c_typedef struct pkcs7_enc_content_st PKCS7_ENC_CONTENT;

c_struct pkcs7_enveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_enveloped_st PKCS7_ENVELOPE;

c_struct pkcs7_signedandenveloped_st {
  ASN1_INTEGER * version;
  struct stack_st_X509_ALGOR * md_algs;
  struct stack_st_X509 * cert;
  struct stack_st_X509_CRL * crl;
  struct stack_st_PKCS7_SIGNER_INFO * signer_info;
  PKCS7_ENC_CONTENT * enc_data;
  struct stack_st_PKCS7_RECIP_INFO * recipientinfo;
};

c_typedef struct pkcs7_signedandenveloped_st PKCS7_SIGN_ENVELOPE;

c_struct pkcs7_digest_st {
  ASN1_INTEGER * version;
  X509_ALGOR * md;
  struct pkcs7_st * contents;
  ASN1_OCTET_STRING * digest;
};

c_typedef struct pkcs7_digest_st PKCS7_DIGEST;

c_struct pkcs7_encrypted_st {
  ASN1_INTEGER * version;
  PKCS7_ENC_CONTENT * enc_data;
};

c_typedef struct pkcs7_encrypted_st PKCS7_ENCRYPT;

c_struct pkcs7_st {
  unsigned char * asn1;
  long length;
  int state;
  int detached;
  ASN1_OBJECT * type;
  union {
    char * ptr;
    ASN1_OCTET_STRING * data;
    PKCS7_SIGNED * sign;
    PKCS7_ENVELOPE * enveloped;
    PKCS7_SIGN_ENVELOPE * signed_and_enveloped;
    PKCS7_DIGEST * digest;
    PKCS7_ENCRYPT * encrypted;
    ASN1_TYPE * other;
  } d;
  PKCS7_CTX ctx;
};

c_typedef struct pkcs7_st PKCS7;

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto void X509_SIG_get0(const X509_SIG * sig, const X509_ALGOR * * palg, const ASN1_OCTET_STRING * * pdigest);

c_proto void X509_SIG_getm(X509_SIG * sig, X509_ALGOR * * palg, ASN1_OCTET_STRING * * pdigest);

c_proto extern void PBKDF2PARAM_free(PBKDF2PARAM * a);

c_proto extern const ASN1_ITEM * PBKDF2PARAM_it(void);

c_proto extern PBMAC1PARAM * PBMAC1PARAM_new(void);

c_proto extern void PBMAC1PARAM_free(PBMAC1PARAM * a);

c_proto extern const ASN1_ITEM * PBMAC1PARAM_it(void);

c_proto X509_ALGOR * PKCS5_pbkdf2_set_ex(int iter, unsigned char * salt, int saltlen, int prf_nid, int keylen, OSSL_LIB_CTX * libctx);

c_proto PBKDF2PARAM * PBMAC1_get1_pbkdf2_param(const X509_ALGOR * macalg);

c_fwd struct PKCS12_MAC_DATA_st;

c_typedef struct PKCS12_MAC_DATA_st PKCS12_MAC_DATA;

c_fwd struct PKCS12_st;

c_typedef struct PKCS12_st PKCS12;

c_proto int PKCS12_key_gen_utf8_ex(const char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int n, unsigned char * out, const EVP_MD * md_type, OSSL_LIB_CTX * ctx, const char * propq);

c_proto int PKCS12_setup_mac(PKCS12 * p12, int iter, unsigned char * salt, int saltlen, const EVP_MD * md_type);

c_proto extern PKCS12_MAC_DATA * PKCS12_MAC_DATA_new(void);

c_proto extern void PKCS12_MAC_DATA_free(PKCS12_MAC_DATA * a);

c_struct PKCS12_MAC_DATA_st {
  X509_SIG * dinfo;
  ASN1_OCTET_STRING * salt;
  ASN1_INTEGER * iter;
};

c_struct PKCS12_st {
  ASN1_INTEGER * version;
  PKCS12_MAC_DATA * mac;
  PKCS7 * authsafes;
};

c_proto int ossl_pkcs12_verify_mac(PKCS12 * p12, const char * pass, int passlen, OSSL_LIB_CTX * libctx, const char * propq);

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

c_proto static int pkcs12_pbmac1_pbkdf2_key_gen(const char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int keylen, unsigned char * out, const EVP_MD * md_type, OSSL_LIB_CTX * libctx, const char * propq);

c_fn int PKCS12_mac_present(const PKCS12 * p12) {
  return p12->mac ? 1 : 0;
}

c_fn void PKCS12_get0_mac(const ASN1_OCTET_STRING * * pmac, const X509_ALGOR * * pmacalg, const ASN1_OCTET_STRING * * psalt, const ASN1_INTEGER * * piter, const PKCS12 * p12) {
  if (p12->mac) {
    X509_SIG_get0(p12->mac->dinfo, pmacalg, pmac);
    if (psalt)
      *psalt = p12->mac->salt;
    if (piter)
      *piter = p12->mac->iter;
  } else {
    if (pmac)
      *pmac = ((void *)0);
    if (pmacalg)
      *pmacalg = ((void *)0);
    if (psalt)
      *psalt = ((void *)0);
    if (piter)
      *piter = ((void *)0);
  }
}

c_fn static int pkcs12_gen_gost_mac_key(const char * pass, int passlen, const unsigned char * salt, int saltlen, int iter, int keylen, unsigned char * key, const EVP_MD * digest) {
  unsigned char out[96];
  if (keylen != 32) {
    return 0;
  }
  if (!PKCS5_PBKDF2_HMAC(pass, passlen, salt, saltlen, iter, digest, (sizeof((out))), out)) {
    return 0;
  }
  memcpy(key, out + (sizeof((out))) - 32, 32);
  OPENSSL_cleanse(out, (sizeof((out))));
  return 1;
}

c_fn PBKDF2PARAM * PBMAC1_get1_pbkdf2_param(const X509_ALGOR * macalg) {
  PBMAC1PARAM * param = ((void *)0);
  PBKDF2PARAM * pbkdf2_param = ((void *)0);
  const ASN1_OBJECT * kdf_oid;
  param = ASN1_TYPE_unpack_sequence((PBMAC1PARAM_it()), macalg->parameter);
  if (param == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 93, __func__), ERR_set_error)((35), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  X509_ALGOR_get0(&kdf_oid, ((void *)0), ((void *)0), param->keyDerivationFunc);
  if (OBJ_obj2nid(kdf_oid) != 69) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 99, __func__), ERR_set_error)((35), ((262 | (2 << 18L))), ((void *)0));
    PBMAC1PARAM_free(param);
    return ((void *)0);
  }
  pbkdf2_param = ASN1_TYPE_unpack_sequence((PBKDF2PARAM_it()), param->keyDerivationFunc->parameter);
  PBMAC1PARAM_free(param);
  return pbkdf2_param;
}

c_fn static int PBMAC1_PBKDF2_HMAC(OSSL_LIB_CTX * ctx, const char * propq, const char * pass, int passlen, const X509_ALGOR * macalg, unsigned char * key) {
  PBKDF2PARAM * pbkdf2_param = ((void *)0);
  const ASN1_OBJECT * kdf_hmac_oid;
  int kdf_hmac_nid;
  int ret = -1;
  int keylen = 0;
  EVP_MD * kdf_md = ((void *)0);
  const ASN1_OCTET_STRING * pbkdf2_salt = ((void *)0);
  pbkdf2_param = PBMAC1_get1_pbkdf2_param(macalg);
  if (pbkdf2_param == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 125, __func__), ERR_set_error)((35), ((268 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (pbkdf2_param->prf == ((void *)0)) {
    kdf_hmac_nid = 163;
  } else {
    X509_ALGOR_get0(&kdf_hmac_oid, ((void *)0), ((void *)0), pbkdf2_param->prf);
    kdf_hmac_nid = OBJ_obj2nid(kdf_hmac_oid);
  }
  kdf_md = EVP_MD_fetch(ctx, OBJ_nid2sn(ossl_hmac2mdnid(kdf_hmac_nid)), propq);
  if (kdf_md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 138, __func__), ERR_set_error)((35), ((269 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (pbkdf2_param->salt == ((void *)0) || pbkdf2_param->salt->type != 4) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 145, __func__), ERR_set_error)(35, 114, "Invalid Salt");
    goto err;
  }
  pbkdf2_salt = pbkdf2_param->salt->value.octet_string;
  if (pbkdf2_param->keylength != ((void *)0))
    keylen = ASN1_INTEGER_get(pbkdf2_param->keylength);
  if (keylen < 20 || keylen > 64) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 155, __func__), ERR_set_error)(35, 114, "Invalid Key length (%d is not in the range 20..64)", keylen);
    goto err;
  }
  if (PKCS5_PBKDF2_HMAC(pass, passlen, pbkdf2_salt->data, pbkdf2_salt->length, ASN1_INTEGER_get(pbkdf2_param->iter), kdf_md, keylen, key) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 163, __func__), ERR_set_error)((35), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ret = keylen;
  err:
  EVP_MD_free(kdf_md);
  PBKDF2PARAM_free(pbkdf2_param);
  return ret;
}

c_fn static int pkcs12_gen_mac(PKCS12 * p12, const char * pass, int passlen, unsigned char * mac, unsigned int * maclen, int pbmac1_md_nid, int pbmac1_kdf_nid, int (*pkcs12_key_gen)(const char *, int, unsigned char *, int, int, int, int, unsigned char *, const EVP_MD *, OSSL_LIB_CTX *, const char *), OSSL_LIB_CTX * libctx, const char * propq) {
  int ret = 0;
  EVP_MD * md;
  unsigned char key[64];
  unsigned char * salt;
  int saltlen;
  int iter;
  char md_name[80];
  int keylen = 0;
  int md_nid = 0;
  const X509_ALGOR * macalg;
  const ASN1_OBJECT * macoid;
  size_t md_sz;
  size_t outlen;
  if (!(OBJ_obj2nid((p12->authsafes)->type) == 21)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 200, __func__), ERR_set_error)((35), (121), ((void *)0));
    return 0;
  }
  if (p12->authsafes->d.data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 205, __func__), ERR_set_error)((35), (101), ((void *)0));
    return 0;
  }
  if (p12->mac == ((void *)0) || p12->mac->salt == ((void *)0) || p12->mac->dinfo == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 209, __func__), ERR_set_error)((35), (108), ((void *)0));
    return 0;
  }
  salt = p12->mac->salt->data;
  saltlen = p12->mac->salt->length;
  if (p12->mac->iter == ((void *)0))
    iter = 1;
  else
    iter = ASN1_INTEGER_get(p12->mac->iter);
  X509_SIG_get0(p12->mac->dinfo, &macalg, ((void *)0));
  X509_ALGOR_get0(&macoid, ((void *)0), ((void *)0), macalg);
  if (OBJ_obj2nid(macoid) == 162) {
    if (OBJ_obj2txt(md_name, (sizeof((md_name))), OBJ_nid2obj(pbmac1_md_nid), 0) < 0)
      return 0;
  } else {
    if (OBJ_obj2txt(md_name, (sizeof((md_name))), macoid, 0) < 0)
      return 0;
  }
  md = EVP_MD_fetch(libctx, md_name, propq);
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 231, __func__), ERR_set_error)((35), (118), ((void *)0));
    return 0;
  }
  keylen = EVP_MD_get_size(md);
  md_nid = EVP_MD_get_type(md);
  if (keylen <= 0)
    goto err;
  md_sz = keylen;
  if (pbmac1_md_nid != 0 && pkcs12_key_gen == ((void *)0)) {
    keylen = PBMAC1_PBKDF2_HMAC(libctx, propq, pass, passlen, macalg, key);
    if (keylen < 0)
      goto err;
  } else
    if ((md_nid == 809 || md_nid == 982 || md_nid == 983) && ossl_safe_getenv("LEGACY_GOST_PKCS12") == ((void *)0)) {
      keylen = 32;
      if (!pkcs12_gen_gost_mac_key(pass, passlen, salt, saltlen, iter, keylen, key, md)) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 253, __func__), ERR_set_error)((35), (107), ((void *)0));
        goto err;
      }
    } else {
      EVP_MD * hmac_md = md;
      int fetched = 0;
      if (pbmac1_kdf_nid != 0) {
        char hmac_md_name[128];
        if (OBJ_obj2txt(hmac_md_name, (sizeof((hmac_md_name))), OBJ_nid2obj(pbmac1_kdf_nid), 0) < 0)
          goto err;
        hmac_md = EVP_MD_fetch(libctx, hmac_md_name, propq);
        if (hmac_md == ((void *)0))
          goto err;
        fetched = 1;
      }
      if (pkcs12_key_gen != ((void *)0)) {
        int res = (*pkcs12_key_gen)(pass, passlen, salt, saltlen, 3, iter, keylen, key, hmac_md, libctx, propq);
        if (fetched)
          EVP_MD_free(hmac_md);
        if (res != 1) {
          (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 277, __func__), ERR_set_error)((35), (107), ((void *)0));
          goto err;
        }
      } else {
        if (fetched)
          EVP_MD_free(hmac_md);
        if (!PKCS12_key_gen_utf8_ex(pass, passlen, salt, saltlen, 3, iter, keylen, key, md, libctx, propq)) {
          (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 286, __func__), ERR_set_error)((35), (107), ((void *)0));
          goto err;
        }
      }
    }
  if (EVP_Q_mac(libctx, "HMAC", propq, md_name, ((void *)0), key, keylen, p12->authsafes->d.data->data, p12->authsafes->d.data->length, mac, md_sz, &outlen) == ((void *)0))
    goto err;
  if (outlen > (2147483647 * 2U + 1U))
    goto err;
  *maclen = (unsigned int)outlen;
  ret = 1;
  err:
  OPENSSL_cleanse(key, (sizeof((key))));
  EVP_MD_free(md);
  return ret;
}

c_fn int PKCS12_gen_mac(PKCS12 * p12, const char * pass, int passlen, unsigned char * mac, unsigned int * maclen) {
  return pkcs12_gen_mac(p12, pass, passlen, mac, maclen, 0, 0, ((void *)0), p12->authsafes->ctx.libctx, p12->authsafes->ctx.propq);
}

c_fn int ossl_pkcs12_verify_mac(PKCS12 * p12, const char * pass, int passlen, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char mac[64];
  unsigned int maclen;
  const ASN1_OCTET_STRING * macoct;
  const X509_ALGOR * macalg;
  const ASN1_OBJECT * macoid;
  if (p12->mac == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 322, __func__), ERR_set_error)((35), (108), ((void *)0));
    return 0;
  }
  X509_SIG_get0(p12->mac->dinfo, &macalg, ((void *)0));
  X509_ALGOR_get0(&macoid, ((void *)0), ((void *)0), macalg);
  if (OBJ_obj2nid(macoid) == 162) {
    PBMAC1PARAM * param = ((void *)0);
    const ASN1_OBJECT * hmac_oid;
    int md_nid = 0;
    param = ASN1_TYPE_unpack_sequence((PBMAC1PARAM_it()), macalg->parameter);
    if (param == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 335, __func__), ERR_set_error)((35), ((268 | (2 << 18L))), ((void *)0));
      return 0;
    }
    X509_ALGOR_get0(&hmac_oid, ((void *)0), ((void *)0), param->messageAuthScheme);
    md_nid = ossl_hmac2mdnid(OBJ_obj2nid(hmac_oid));
    if (!pkcs12_gen_mac(p12, pass, passlen, mac, &maclen, md_nid, 0, ((void *)0), libctx, propq)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 342, __func__), ERR_set_error)((35), (109), ((void *)0));
      PBMAC1PARAM_free(param);
      return 0;
    }
    PBMAC1PARAM_free(param);
  } else {
    if (!pkcs12_gen_mac(p12, pass, passlen, mac, &maclen, 0, 0, ((void *)0), libctx, propq)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 349, __func__), ERR_set_error)((35), (109), ((void *)0));
      return 0;
    }
  }
  X509_SIG_get0(p12->mac->dinfo, ((void *)0), &macoct);
  if ((maclen != ASN1_STRING_get_length(macoct)) || CRYPTO_memcmp(mac, ASN1_STRING_get0_data(macoct), maclen) != 0)
    return 0;
  return 1;
}

c_fn int PKCS12_verify_mac(PKCS12 * p12, const char * pass, int passlen) {
  return ossl_pkcs12_verify_mac(p12, pass, passlen, p12->authsafes->ctx.libctx, p12->authsafes->ctx.propq);
}

c_fn int PKCS12_set_mac(PKCS12 * p12, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, const EVP_MD * md_type) {
  unsigned char mac[64];
  unsigned int maclen;
  ASN1_OCTET_STRING * macoct;
  if (md_type == ((void *)0))
    md_type = EVP_sha256();
  if (!iter)
    iter = 2048;
  if (PKCS12_setup_mac(p12, iter, salt, saltlen, md_type) == 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 382, __func__), ERR_set_error)((35), (110), ((void *)0));
    return 0;
  }
  if (!pkcs12_gen_mac(p12, pass, passlen, mac, &maclen, 0, 0, ((void *)0), p12->authsafes->ctx.libctx, p12->authsafes->ctx.propq)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 389, __func__), ERR_set_error)((35), (109), ((void *)0));
    return 0;
  }
  X509_SIG_getm(p12->mac->dinfo, ((void *)0), &macoct);
  if (!ASN1_OCTET_STRING_set(macoct, mac, maclen)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 394, __func__), ERR_set_error)((35), (111), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int pkcs12_pbmac1_pbkdf2_key_gen(const char * pass, int passlen, unsigned char * salt, int saltlen, int id, int iter, int keylen, unsigned char * out, const EVP_MD * md_type, OSSL_LIB_CTX * libctx, const char * propq) {
  return ossl_pkcs5_pbkdf2_hmac_ex(pass, passlen, salt, saltlen, iter, md_type, keylen, out, libctx, propq);
}

c_fn static int pkcs12_setup_mac(PKCS12 * p12, int iter, unsigned char * salt, int saltlen, int nid) {
  X509_ALGOR * macalg;
  PKCS12_MAC_DATA * mac;
  if ((mac = PKCS12_MAC_DATA_new()) == ((void *)0))
    return 0;
  if (iter > 1) {
    if ((mac->iter = ASN1_INTEGER_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 421, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!ASN1_INTEGER_set(mac->iter, iter)) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 425, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (saltlen < 0)
    goto err;
  if (salt == ((void *)0) && saltlen == 0)
    saltlen = 16;
  if (saltlen > 0) {
    if ((mac->salt->data = CRYPTO_malloc(saltlen, "crypto/pkcs12/p12_mutl.c", 434)) == ((void *)0))
      goto err;
    mac->salt->length = saltlen;
    if (salt == ((void *)0)) {
      if (RAND_bytes_ex(p12->authsafes->ctx.libctx, mac->salt->data, (size_t)saltlen, 0) <= 0)
        goto err;
    } else {
      memcpy(mac->salt->data, salt, saltlen);
    }
  }
  X509_SIG_getm(mac->dinfo, &macalg, ((void *)0));
  if (!X509_ALGOR_set0(macalg, OBJ_nid2obj(nid), 5, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 448, __func__), ERR_set_error)((35), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  PKCS12_MAC_DATA_free(p12->mac);
  p12->mac = mac;
  return 1;
  err:
  PKCS12_MAC_DATA_free(mac);
  return 0;
}

c_fn int PKCS12_setup_mac(PKCS12 * p12, int iter, unsigned char * salt, int saltlen, const EVP_MD * md_type) {
  return pkcs12_setup_mac(p12, iter, salt, saltlen, EVP_MD_get_type(md_type));
}

c_fn int PKCS12_set_pbmac1_pbkdf2(PKCS12 * p12, const char * pass, int passlen, unsigned char * salt, int saltlen, int iter, const EVP_MD * md_type, const char * prf_md_name) {
  unsigned char mac[64];
  unsigned int maclen;
  ASN1_OCTET_STRING * macoct;
  X509_ALGOR * alg = ((void *)0);
  int ret = 0;
  int prf_md_nid = 0;
  int prf_nid = 0;
  int hmac_nid;
  unsigned char * known_salt = ((void *)0);
  int keylen = 0;
  PBMAC1PARAM * param = ((void *)0);
  X509_ALGOR * hmac_alg = ((void *)0);
  X509_ALGOR * macalg = ((void *)0);
  OSSL_LIB_CTX * libctx = p12->authsafes->ctx.libctx;
  if (md_type == ((void *)0))
    md_type = EVP_sha256();
  if (prf_md_name == ((void *)0))
    prf_md_nid = EVP_MD_get_type(md_type);
  else
    prf_md_nid = OBJ_txt2nid(prf_md_name);
  if (iter == 0)
    iter = 2048;
  keylen = EVP_MD_get_size(md_type);
  prf_nid = ossl_md2hmacnid(prf_md_nid);
  hmac_nid = ossl_md2hmacnid(EVP_MD_get_type(md_type));
  if (prf_nid == 0 || hmac_nid == 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 501, __func__), ERR_set_error)((35), (118), ((void *)0));
    goto err;
  }
  if (salt == ((void *)0)) {
    if (saltlen < 0) {
      (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 507, __func__), ERR_set_error)((35), (117), ((void *)0));
      goto err;
    }
    if (saltlen > 0) {
      known_salt = CRYPTO_malloc(saltlen, "crypto/pkcs12/p12_mutl.c", 511);
      if (known_salt == ((void *)0))
        goto err;
      if (RAND_bytes_ex(libctx, known_salt, saltlen, 0) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 516, __func__), ERR_set_error)((35), ((36 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
  }
  param = PBMAC1PARAM_new();
  hmac_alg = X509_ALGOR_new();
  alg = PKCS5_pbkdf2_set_ex(iter, salt ? salt : known_salt, saltlen, prf_nid, keylen, libctx);
  if (param == ((void *)0) || hmac_alg == ((void *)0) || alg == ((void *)0))
    goto err;
  if (pkcs12_setup_mac(p12, iter, salt ? salt : known_salt, saltlen, 162) == 0) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 532, __func__), ERR_set_error)((35), (110), ((void *)0));
    goto err;
  }
  if (!X509_ALGOR_set0(hmac_alg, OBJ_nid2obj(hmac_nid), 5, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 537, __func__), ERR_set_error)((35), (110), ((void *)0));
    goto err;
  }
  X509_ALGOR_free(param->keyDerivationFunc);
  X509_ALGOR_free(param->messageAuthScheme);
  param->keyDerivationFunc = alg;
  param->messageAuthScheme = hmac_alg;
  alg = ((void *)0);
  hmac_alg = ((void *)0);
  X509_SIG_getm(p12->mac->dinfo, &macalg, &macoct);
  if (!ASN1_TYPE_pack_sequence((PBMAC1PARAM_it()), param, &macalg->parameter))
    goto err;
  if (!pkcs12_gen_mac(p12, pass, passlen, mac, &maclen, EVP_MD_get_type(md_type), prf_md_nid, pkcs12_pbmac1_pbkdf2_key_gen, p12->authsafes->ctx.libctx, p12->authsafes->ctx.propq)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 558, __func__), ERR_set_error)((35), (109), ((void *)0));
    goto err;
  }
  if (!ASN1_OCTET_STRING_set(macoct, mac, maclen)) {
    (ERR_new(), ERR_set_debug("crypto/pkcs12/p12_mutl.c", 562, __func__), ERR_set_error)((35), (111), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  X509_ALGOR_free(alg);
  X509_ALGOR_free(hmac_alg);
  PBMAC1PARAM_free(param);
  CRYPTO_free(known_salt, "crypto/pkcs12/p12_mutl.c", 571);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoPkcs12.P12Mutl
