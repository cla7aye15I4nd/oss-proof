import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.P5Crpt

open C99

c_tu_begin sourceTU "crypto/evp/p5_crpt.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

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

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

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

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int PKCS5_PBE_keyivgen_ex(EVP_CIPHER_CTX * cctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_struct PBEPARAM_st {
  ASN1_OCTET_STRING * salt;
  ASN1_INTEGER * iter;
};

c_typedef struct PBEPARAM_st PBEPARAM;

c_proto extern void PBEPARAM_free(PBEPARAM * a);

c_proto extern const ASN1_ITEM * PBEPARAM_it(void);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_iter;

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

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

c_fn void PKCS5_PBE_add(void) {
}

c_fn int PKCS5_PBE_keyivgen_ex(EVP_CIPHER_CTX * cctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md, int en_de, OSSL_LIB_CTX * libctx, const char * propq) {
  unsigned char md_tmp[64];
  unsigned char key[64];
  unsigned char iv[16];
  int ivl;
  int kl;
  PBEPARAM * pbe = ((void *)0);
  int saltlen;
  int iter;
  unsigned char * salt;
  int mdsize;
  int rv = 0;
  EVP_KDF * kdf;
  EVP_KDF_CTX * kctx = ((void *)0);
  OSSL_PARAM params[5];
  OSSL_PARAM * p = params;
  const char * mdname = EVP_MD_get0_name(md);
  if (param == ((void *)0) || param->type != 16 || param->value.sequence == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt.c", 48, __func__), ERR_set_error)((6), (114), ((void *)0));
    return 0;
  }
  pbe = ASN1_TYPE_unpack_sequence((PBEPARAM_it()), param);
  if (pbe == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt.c", 54, __func__), ERR_set_error)((6), (114), ((void *)0));
    return 0;
  }
  ivl = EVP_CIPHER_get_iv_length(cipher);
  if (ivl < 0 || ivl > 16) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt.c", 60, __func__), ERR_set_error)((6), (194), ((void *)0));
    goto err;
  }
  kl = EVP_CIPHER_get_key_length(cipher);
  if (kl < 0 || kl > (int)(sizeof((md_tmp)))) {
    (ERR_new(), ERR_set_debug("crypto/evp/p5_crpt.c", 65, __func__), ERR_set_error)((6), (130), ((void *)0));
    goto err;
  }
  if (pbe->iter == ((void *)0))
    iter = 1;
  else
    iter = ASN1_INTEGER_get(pbe->iter);
  salt = pbe->salt->data;
  saltlen = pbe->salt->length;
  if (pass == ((void *)0))
    passlen = 0;
  else
    if (passlen == -1)
      passlen = (int)strlen(pass);
  mdsize = EVP_MD_get_size(md);
  if (mdsize <= 0)
    goto err;
  kdf = EVP_KDF_fetch(libctx, "PBKDF1", propq);
  kctx = EVP_KDF_CTX_new(kdf);
  EVP_KDF_free(kdf);
  if (kctx == ((void *)0))
    goto err;
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_password, (char *)pass, (size_t)passlen);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_salt, salt, saltlen);
  *p++ = OSSL_PARAM_construct_int(OSSL_KDF_PARAM_iter, &iter);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_digest, (char *)mdname, 0);
  *p = OSSL_PARAM_construct_end();
  if (EVP_KDF_derive(kctx, md_tmp, mdsize, params) != 1)
    goto err;
  memcpy(key, md_tmp, kl);
  memcpy(iv, md_tmp + (16 - ivl), ivl);
  if (!EVP_CipherInit_ex(cctx, cipher, ((void *)0), key, iv, en_de))
    goto err;
  OPENSSL_cleanse(md_tmp, 64);
  OPENSSL_cleanse(key, 64);
  OPENSSL_cleanse(iv, 16);
  rv = 1;
  err:
  EVP_KDF_CTX_free(kctx);
  PBEPARAM_free(pbe);
  return rv;
}

c_fn int PKCS5_PBE_keyivgen(EVP_CIPHER_CTX * cctx, const char * pass, int passlen, ASN1_TYPE * param, const EVP_CIPHER * cipher, const EVP_MD * md, int en_de) {
  return PKCS5_PBE_keyivgen_ex(cctx, pass, passlen, param, cipher, md, en_de, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.P5Crpt
