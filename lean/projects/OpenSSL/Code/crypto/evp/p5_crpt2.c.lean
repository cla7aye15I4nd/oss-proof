import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.P5Crpt2

open C99

c_tu_begin sourceTU "crypto/evp/p5_crpt2.c"


c_typedef unsigned long size_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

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

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_proto int BIO_hex_string(BIO * out, int indent, int width, const void * data, int datalen);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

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

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_skey_fn(void *, void *, const char *);

c_typedef_fn void * OSSL_FUNC_kdf_derive_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_derive_multi_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_get_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *);

c_typedef_fn int OSSL_FUNC_kdf_get_iv_fn(void *, const char *, const unsigned char * *, size_t *);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_typedef_fn int EVP_PBE_KEYGEN(EVP_CIPHER_CTX *, const char *, int, ASN1_TYPE *, const EVP_CIPHER *, const EVP_MD *, int);

c_typedef_fn int EVP_PBE_KEYGEN_EX(EVP_CIPHER_CTX *, const char *, int, ASN1_TYPE *, const EVP_CIPHER *, const EVP_MD *, int, OSSL_LIB_CTX *, const char *);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CIPHER_asn1_to_param(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto int PKCS5_v2_PBE_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int EVP_PBE_find(int type, int pbe_nid, int * pcnid, int * pmnid, EVP_PBE_KEYGEN * * pkeygen);

c_proto int EVP_PBE_find_ex(int type, int pbe_nid, int * pcnid, int * pmnid, EVP_PBE_KEYGEN * * pkeygen, EVP_PBE_KEYGEN_EX * * pkeygen_ex);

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

c_proto extern void PBE2PARAM_free(PBE2PARAM * a);

c_proto extern const ASN1_ITEM * PBE2PARAM_it(void);

c_proto extern void PBKDF2PARAM_free(PBKDF2PARAM * a);

c_proto extern const ASN1_ITEM * PBKDF2PARAM_it(void);

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_iter;

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_kdf_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_kdf_newctx_fn * newctx;
  OSSL_FUNC_kdf_dupctx_fn * dupctx;
  OSSL_FUNC_kdf_freectx_fn * freectx;
  OSSL_FUNC_kdf_reset_fn * reset;
  OSSL_FUNC_kdf_derive_fn * derive;
  OSSL_FUNC_kdf_gettable_params_fn * gettable_params;
  OSSL_FUNC_kdf_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_kdf_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_kdf_get_params_fn * get_params;
  OSSL_FUNC_kdf_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_kdf_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_kdf_set_skey_fn * set_skey;
  OSSL_FUNC_kdf_derive_skey_fn * derive_skey;
  OSSL_FUNC_kdf_derive_multi_fn * derive_multi;
  OSSL_FUNC_kdf_get_skey_fn * get_skey;
  OSSL_FUNC_kdf_get_iv_fn * get_iv;
};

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

c_struct evp_cipher_ctx_st {
  const EVP_CIPHER * cipher;
  int encrypt;
  int buf_len;
  unsigned char oiv[16];
  unsigned char iv[16];
  unsigned char buf[32];
  int num;
  void * app_data;
  int key_len;
  int iv_len;
  unsigned long flags;
  void * cipher_data;
  int final_used;
  int block_mask;
  unsigned char final[32];
  size_t numpipes;
  void * algctx;
  EVP_CIPHER * fetched_cipher;
};

c_struct evp_kdf_ctx_st {
  EVP_KDF * meth;
  void * algctx;
};

c_proto int PKCS5_v2_PBKDF2_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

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

c_fn int ossl_pkcs5_pbkdf2_hmac_ex(const char * pass, int passlen, const unsigned char * salt, int saltlen, int iter, const EVP_MD * digest, int keylen, unsigned char * out, OSSL_LIB_CTX * libctx, const char * propq) {
  const char * empty = "";
  int rv = 1;
  EVP_KDF * kdf;
  EVP_KDF_CTX * kctx;
  const char * mdname = EVP_MD_get0_name(digest);
  OSSL_PARAM params[5];
  OSSL_PARAM * p = params;
  if (pass == ((void *)0)) {
    pass = empty;
    passlen = 0;
  } else
    if (passlen == -1) {
      size_t plen = strlen(pass);
      if (plen > 2147483647)
        return 0;
      passlen = (int)plen;
    } else
      if (passlen < 0) {
        return 0;
      }
  if (saltlen < 0 || keylen < 0 || (salt == ((void *)0) && saltlen > 0))
    return 0;
  if (salt == ((void *)0) && saltlen == 0)
    salt = (unsigned char *)empty;
  kdf = EVP_KDF_fetch(libctx, "PBKDF2", propq);
  if (kdf == ((void *)0))
    return 0;
  kctx = EVP_KDF_CTX_new(kdf);
  EVP_KDF_free(kdf);
  if (kctx == ((void *)0))
    return 0;
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_password, (char *)pass, (size_t)passlen);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_salt, (unsigned char *)salt, saltlen);
  *p++ = OSSL_PARAM_construct_int(OSSL_KDF_PARAM_iter, &iter);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_digest, (char *)mdname, 0);
  *p = OSSL_PARAM_construct_end();
  if (EVP_KDF_derive(kctx, out, keylen, params) != 1)
    rv = 0;
  EVP_KDF_CTX_free(kctx);
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "Password:\x0a");
      BIO_hex_string(trc_out, 0, passlen, pass, passlen);
      BIO_printf(trc_out, "\x0a");
      BIO_printf(trc_out, "Salt:\x0a");
      BIO_hex_string(trc_out, 0, saltlen, salt, saltlen);
      BIO_printf(trc_out, "\x0a");
      BIO_printf(trc_out, "Iteration count %d\x0a", iter);
      BIO_printf(trc_out, "Key:\x0a");
      BIO_hex_string(trc_out, 0, keylen, out, keylen);
      BIO_printf(trc_out, "\x0a");
    }
  } while (0);
  return rv;
}

c_fn int PKCS5_PBKDF2_HMAC(const char * pass, int passlen, const unsigned char * salt, int saltlen, int iter, const EVP_MD * digest, int keylen, unsigned char * out) {
  return ossl_pkcs5_pbkdf2_hmac_ex(pass, passlen, salt, saltlen, iter, digest, keylen, out, ((void *)0), ((void *)0));
}

c_fn int PKCS5_PBKDF2_HMAC_SHA1(const char * pass, int passlen, const unsigned char * salt, int saltlen, int iter, int keylen, unsigned char * out) {
  EVP_MD * digest;
  int r = 0;
  if ((digest = EVP_MD_fetch(((void *)0), "SHA1", ((void *)0))) != ((void *)0))
    r = ossl_pkcs5_pbkdf2_hmac_ex(pass, passlen, salt, saltlen, iter, digest, keylen, out, ((void *)0), ((void *)0));
  EVP_MD_free(digest);
  return r;
}

c_fn int PKCS5_v2_PBE_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq) {
  PBE2PARAM * pbe2 = ((void *)0);
  char ciph_name[80];
  EVP_CIPHER * cipher = ((void *)0);
  EVP_PBE_KEYGEN_EX * kdf;
  int rv = 0;
  pbe2 = ASN1_TYPE_unpack_sequence((PBE2PARAM_it()), param);
  if (pbe2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 136, __func__), ERR_set_error)((6), (114), ((void *)0));
    goto err;
  }
  if (!EVP_PBE_find_ex(2, OBJ_obj2nid(pbe2->keyfunc->algorithm), ((void *)0), ((void *)0), ((void *)0), &kdf)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 143, __func__), ERR_set_error)((6), (124), ((void *)0));
    goto err;
  }
  if (OBJ_obj2txt(ciph_name, (sizeof((ciph_name))), pbe2->encryption->algorithm, 0) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 151, __func__), ERR_set_error)((6), (107), ((void *)0));
    goto err;
  }
  cipher = EVP_CIPHER_fetch(libctx, ciph_name, propq);
  if (cipher == ((void *)0)) {
    (void)ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 159, __func__), ERR_set_error)((6), (107), ((void *)0));
    goto err;
  }
  (void)ERR_pop_to_mark();
  if (!EVP_CipherInit_ex(ctx, cipher, ((void *)0), ((void *)0), ((void *)0), en_de))
    goto err;
  if (EVP_CIPHER_asn1_to_param(ctx, pbe2->encryption->parameter) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 168, __func__), ERR_set_error)((6), (122), ((void *)0));
    goto err;
  }
  rv = kdf(ctx, pass, passlen, pbe2->keyfunc->parameter, ((void *)0), ((void *)0), en_de, libctx, propq);
  err:
  EVP_CIPHER_free(cipher);
  PBE2PARAM_free(pbe2);
  return rv;
}

c_fn int PKCS5_v2_PBE_keyivgen(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de) {
  return PKCS5_v2_PBE_keyivgen_ex(ctx, pass, passlen, param, c, md, en_de, ((void *)0), ((void *)0));
}

c_fn int PKCS5_v2_PBKDF2_keyivgen_ex(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char * salt;
  unsigned char key[64];
  int saltlen;
  int iter;
  int t;
  int rv = 0;
  unsigned int keylen = 0;
  int prf_nid;
  int hmac_md_nid;
  PBKDF2PARAM * kdf = ((void *)0);
  EVP_MD * prfmd = ((void *)0);
  if (EVP_CIPHER_CTX_get0_cipher(ctx) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 199, __func__), ERR_set_error)((6), (131), ((void *)0));
    goto err;
  }
  keylen = EVP_CIPHER_CTX_get_key_length(ctx);
  (void)((keylen <= (sizeof((key)))) ? 0 : (OPENSSL_die("assertion failed: keylen <= sizeof(key)", "crypto/evp/p5_crpt2.c", 203), 1));
  kdf = ASN1_TYPE_unpack_sequence((PBKDF2PARAM_it()), param);
  if (kdf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 210, __func__), ERR_set_error)((6), (114), ((void *)0));
    goto err;
  }
  t = EVP_CIPHER_CTX_get_key_length(ctx);
  if (t < 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 216, __func__), ERR_set_error)((6), (130), ((void *)0));
    goto err;
  }
  keylen = t;
  if (kdf->keylength && (ASN1_INTEGER_get(kdf->keylength) != (int)keylen)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 224, __func__), ERR_set_error)((6), (123), ((void *)0));
    goto err;
  }
  if (kdf->prf)
    prf_nid = OBJ_obj2nid(kdf->prf->algorithm);
  else
    prf_nid = 163;
  if (!EVP_PBE_find(1, prf_nid, ((void *)0), &hmac_md_nid, 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 234, __func__), ERR_set_error)((6), (125), ((void *)0));
    goto err;
  }
  prfmd = EVP_MD_fetch(libctx, OBJ_nid2sn(hmac_md_nid), propq);
  if (prfmd == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 240, __func__), ERR_set_error)((6), (125), ((void *)0));
    goto err;
  }
  if (kdf->salt->type != 4) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt2.c", 245, __func__), ERR_set_error)((6), (126), ((void *)0));
    goto err;
  }
  salt = kdf->salt->value.octet_string->data;
  saltlen = kdf->salt->value.octet_string->length;
  iter = ASN1_INTEGER_get(kdf->iter);
  if (!ossl_pkcs5_pbkdf2_hmac_ex(pass, passlen, salt, saltlen, iter, prfmd, keylen, key, libctx, propq))
    goto err;
  rv = EVP_CipherInit_ex(ctx, ((void *)0), ((void *)0), key, ((void *)0), en_de);
  err:
  OPENSSL_cleanse(key, keylen);
  PBKDF2PARAM_free(kdf);
  EVP_MD_free(prfmd);
  return rv;
}

c_fn int PKCS5_v2_PBKDF2_keyivgen(EVP_CIPHER_CTX * ctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * c, const EVP_MD * md, int en_de) {
  return PKCS5_v2_PBKDF2_keyivgen_ex(ctx, pass, passlen, param, c, md, en_de, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.P5Crpt2
