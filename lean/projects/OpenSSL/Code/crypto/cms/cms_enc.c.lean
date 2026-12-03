import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsEnc

open C99

c_tu_begin sourceTU "crypto/cms/cms_enc.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_fwd struct stack_st_X509_ALGOR;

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

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto size_t OBJ_length(const ASN1_OBJECT * obj);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_type(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_tag_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CIPHER_CTX_set_key_length(EVP_CIPHER_CTX * x, int keylen);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto int EVP_CIPHER_CTX_rand_key(EVP_CIPHER_CTX * ctx, unsigned char * key);

c_proto const BIO_METHOD * BIO_f_cipher(void);

c_proto const EVP_CIPHER * EVP_get_cipherbyname(const char * name);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_ContentInfo_st;

c_typedef struct CMS_ContentInfo_st CMS_ContentInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct stack_st_CMS_SignerInfo;

c_fwd struct stack_st_CMS_RecipientInfo;

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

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

c_typedef struct {
  unsigned char iv[16];
  unsigned int iv_len;
  unsigned int tag_len;
} evp_cipher_aead_asn1_params;

c_proto int evp_cipher_param_to_asn1_ex(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * params);

c_proto int evp_cipher_asn1_to_param_ex(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * params);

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

c_fwd struct CMS_EncapsulatedContentInfo_st;

c_typedef struct CMS_EncapsulatedContentInfo_st CMS_EncapsulatedContentInfo;

c_fwd struct CMS_OriginatorInfo_st;

c_typedef struct CMS_OriginatorInfo_st CMS_OriginatorInfo;

c_fwd struct CMS_EncryptedContentInfo_st;

c_typedef struct CMS_EncryptedContentInfo_st CMS_EncryptedContentInfo;

c_fwd struct CMS_DigestedData_st;

c_typedef struct CMS_DigestedData_st CMS_DigestedData;

c_fwd struct CMS_EncryptedData_st;

c_typedef struct CMS_EncryptedData_st CMS_EncryptedData;

c_fwd struct CMS_AuthenticatedData_st;

c_typedef struct CMS_AuthenticatedData_st CMS_AuthenticatedData;

c_fwd struct CMS_AuthEnvelopedData_st;

c_typedef struct CMS_AuthEnvelopedData_st CMS_AuthEnvelopedData;

c_fwd struct CMS_CompressedData_st;

c_typedef struct CMS_CompressedData_st CMS_CompressedData;

c_fwd struct CMS_CTX_st;

c_typedef struct CMS_CTX_st CMS_CTX;

c_struct CMS_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct CMS_ContentInfo_st {
  ASN1_OBJECT * contentType;
  union {
    ASN1_OCTET_STRING * data;
    CMS_SignedData * signedData;
    CMS_EnvelopedData * envelopedData;
    CMS_DigestedData * digestedData;
    CMS_EncryptedData * encryptedData;
    CMS_AuthEnvelopedData * authEnvelopedData;
    CMS_AuthenticatedData * authenticatedData;
    CMS_CompressedData * compressedData;
    ASN1_TYPE * other;
    void * otherData;
  } d;
  CMS_CTX ctx;
  int contentIncomplete;
};

c_fwd struct stack_st_CMS_CertificateChoices;

c_struct CMS_SignedData_st {
  int32_t version;
  struct stack_st_X509_ALGOR * digestAlgorithms;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
  struct stack_st_CMS_SignerInfo * signerInfos;
};

c_struct CMS_EncapsulatedContentInfo_st {
  ASN1_OBJECT * eContentType;
  ASN1_OCTET_STRING * eContent;
  int partial;
};

c_struct CMS_EnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_OriginatorInfo_st {
  struct stack_st_CMS_CertificateChoices * certificates;
  struct stack_st_CMS_RevocationInfoChoice * crls;
};

c_struct CMS_EncryptedContentInfo_st {
  ASN1_OBJECT * contentType;
  X509_ALGOR * contentEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedContent;
  const EVP_CIPHER * cipher;
  unsigned char * key;
  size_t keylen;
  unsigned char * tag;
  size_t taglen;
  int debug;
  int havenocert;
  int harderr;
};

c_struct CMS_DigestedData_st {
  int32_t version;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  ASN1_OCTET_STRING * digest;
};

c_struct CMS_EncryptedData_st {
  int32_t version;
  CMS_EncryptedContentInfo * encryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * unprotectedAttrs;
};

c_struct CMS_AuthenticatedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  X509_ALGOR * macAlgorithm;
  X509_ALGOR * digestAlgorithm;
  CMS_EncapsulatedContentInfo * encapContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_AuthEnvelopedData_st {
  int32_t version;
  CMS_OriginatorInfo * originatorInfo;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncryptedContentInfo * authEncryptedContentInfo;
  struct stack_st_X509_ATTRIBUTE * authAttrs;
  ASN1_OCTET_STRING * mac;
  struct stack_st_X509_ATTRIBUTE * unauthAttrs;
};

c_struct CMS_CompressedData_st {
  int32_t version;
  X509_ALGOR * compressionAlgorithm;
  struct stack_st_CMS_RecipientInfo * recipientInfos;
  CMS_EncapsulatedContentInfo * encapContentInfo;
};

c_proto const CMS_CTX * ossl_cms_get0_cmsctx(const CMS_ContentInfo * cms);

c_proto OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx);

c_proto const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx);

c_proto BIO * ossl_cms_EncryptedContent_init_bio(CMS_EncryptedContentInfo * ec, const CMS_CTX * ctx, int auth);

c_proto int ossl_cms_EncryptedContent_init(CMS_EncryptedContentInfo * ec, const EVP_CIPHER * cipher, const unsigned char * key, size_t keylen, const CMS_CTX * ctx);

c_proto extern const ASN1_ITEM * CMS_EncryptedData_it(void);

c_fn BIO * ossl_cms_EncryptedContent_init_bio(CMS_EncryptedContentInfo * ec, const CMS_CTX * cms_ctx, int auth) {
  BIO * b;
  EVP_CIPHER_CTX * ctx;
  EVP_CIPHER * fetched_ciph = ((void *)0);
  const EVP_CIPHER * cipher = ((void *)0);
  X509_ALGOR * calg = ec->contentEncryptionAlgorithm;
  evp_cipher_aead_asn1_params aparams;
  unsigned char iv[16];
  unsigned char * piv = ((void *)0);
  unsigned char * tkey = ((void *)0);
  int len;
  int ivlen = 0;
  size_t tkeylen = 0;
  int ok = 0;
  int enc;
  int keep_key = 0;
  OSSL_LIB_CTX * libctx = ossl_cms_ctx_get0_libctx(cms_ctx);
  const char * propq = ossl_cms_ctx_get0_propq(cms_ctx);
  enc = ec->cipher ? 1 : 0;
  b = BIO_new(BIO_f_cipher());
  if (b == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 49, __func__), ERR_set_error)((46), ((32 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  BIO_ctrl(b, 129, 0, (&ctx));
  (void)ERR_set_mark();
  if (enc) {
    cipher = ec->cipher;
    if (ec->key != ((void *)0))
      ec->cipher = ((void *)0);
  } else {
    cipher = EVP_get_cipherbyname(OBJ_nid2sn(OBJ_obj2nid(calg->algorithm)));
  }
  if (cipher != ((void *)0)) {
    fetched_ciph = EVP_CIPHER_fetch(libctx, EVP_CIPHER_get0_name(cipher), propq);
  } else {
    char txtoid[50];
    if (OBJ_obj2txt(txtoid, (sizeof((txtoid))), calg->algorithm, 1) > 0)
      fetched_ciph = EVP_CIPHER_fetch(libctx, txtoid, propq);
  }
  if (fetched_ciph != ((void *)0))
    cipher = fetched_ciph;
  if (cipher == ((void *)0)) {
    (void)ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 78, __func__), ERR_set_error)((46), (148), ((void *)0));
    goto err;
  }
  (void)ERR_pop_to_mark();
  if (EVP_CipherInit_ex(ctx, cipher, ((void *)0), ((void *)0), ((void *)0), enc) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 84, __func__), ERR_set_error)((46), (101), ((void *)0));
    goto err;
  }
  if (enc) {
    (void)ERR_set_mark();
    calg->algorithm = OBJ_nid2obj(EVP_CIPHER_get_type(EVP_CIPHER_CTX_get0_cipher(ctx)));
    (void)ERR_pop_to_mark();
    if (calg->algorithm == ((void *)0) || calg->algorithm->nid == 0)
      calg->algorithm = OBJ_txt2obj(EVP_CIPHER_get0_name(cipher), 0);
    if (calg->algorithm == ((void *)0) || OBJ_length(calg->algorithm) == 0) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 97, __func__), ERR_set_error)((46), (194), ((void *)0));
      goto err;
    }
    ivlen = EVP_CIPHER_CTX_get_iv_length(ctx);
    if (ivlen > 0) {
      if (RAND_bytes_ex(libctx, iv, ivlen, 0) <= 0)
        goto err;
      piv = iv;
    }
  } else {
    if (evp_cipher_asn1_to_param_ex(ctx, calg->parameter, &aparams) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 110, __func__), ERR_set_error)((46), (102), ((void *)0));
      goto err;
    }
    if ((EVP_CIPHER_get_flags(cipher) & 2097152)) {
      if (!auth) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 115, __func__), ERR_set_error)((46), (200), ((void *)0));
        goto err;
      }
      piv = aparams.iv;
      if (ec->taglen < 4 || ec->taglen > 16 || EVP_CIPHER_CTX_ctrl(ctx, 17, (int)ec->taglen, ec->tag) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 122, __func__), ERR_set_error)((46), (184), ((void *)0));
        goto err;
      }
    } else
      if (auth) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 126, __func__), ERR_set_error)((46), (194), ((void *)0));
        goto err;
      }
  }
  len = EVP_CIPHER_CTX_get_key_length(ctx);
  if (len <= 0)
    goto err;
  tkeylen = (size_t)len;
  if (!enc || !ec->key) {
    tkey = CRYPTO_malloc(tkeylen, "crypto/cms/cms_enc.c", 137);
    if (tkey == ((void *)0))
      goto err;
    if (EVP_CIPHER_CTX_rand_key(ctx, tkey) <= 0)
      goto err;
  }
  if (!ec->key) {
    ec->key = tkey;
    ec->keylen = tkeylen;
    tkey = ((void *)0);
    if (enc)
      keep_key = 1;
    else
      ERR_clear_error();
  }
  if (ec->keylen != tkeylen && EVP_CIPHER_CTX_set_key_length(ctx, (int)ec->keylen) <= 0) {
    if (enc || ec->debug || ec->harderr) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 158, __func__), ERR_set_error)((46), (118), ((void *)0));
      goto err;
    }
    CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_enc.c", 162);
    ec->key = tkey;
    ec->keylen = tkeylen;
    tkey = ((void *)0);
    ERR_clear_error();
  }
  if (EVP_CipherInit_ex(ctx, ((void *)0), ((void *)0), ec->key, piv, enc) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 170, __func__), ERR_set_error)((46), (101), ((void *)0));
    goto err;
  }
  if (enc) {
    calg->parameter = ASN1_TYPE_new();
    if (calg->parameter == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 176, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if ((EVP_CIPHER_get_flags(cipher) & 2097152)) {
      if (ivlen > 16 || ivlen < 0) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 181, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (ivlen != 0)
        memcpy(aparams.iv, piv, ivlen);
      aparams.iv_len = ivlen;
      aparams.tag_len = EVP_CIPHER_CTX_get_tag_length(ctx);
      if (aparams.tag_len <= 0) {
        ASN1_TYPE_free(calg->parameter);
        calg->parameter = ((void *)0);
        goto err;
      }
    }
    if (evp_cipher_param_to_asn1_ex(ctx, calg->parameter, &aparams) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 196, __func__), ERR_set_error)((46), (102), ((void *)0));
      ASN1_TYPE_free(calg->parameter);
      calg->parameter = ((void *)0);
      goto err;
    }
    if (calg->parameter->type == -1) {
      ASN1_TYPE_free(calg->parameter);
      calg->parameter = ((void *)0);
    }
  }
  ok = 1;
  err:
  EVP_CIPHER_free(fetched_ciph);
  if (!keep_key || !ok) {
    CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_enc.c", 212);
    ec->key = ((void *)0);
  }
  CRYPTO_clear_free(tkey, tkeylen, "crypto/cms/cms_enc.c", 215);
  if (ok)
    return b;
  BIO_free(b);
  return ((void *)0);
}

c_fn int ossl_cms_EncryptedContent_init(CMS_EncryptedContentInfo * ec, const EVP_CIPHER * cipher, const unsigned char * key, size_t keylen, const CMS_CTX * cms_ctx) {
  unsigned char * newkey = ((void *)0);
  if (key != ((void *)0)) {
    if ((newkey = CRYPTO_malloc(keylen, "crypto/cms/cms_enc.c", 230)) == ((void *)0))
      return 0;
    memcpy(newkey, key, keylen);
  }
  CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_enc.c", 234);
  ec->key = newkey;
  ec->keylen = keylen;
  ec->cipher = cipher;
  if (cipher != ((void *)0)) {
    ASN1_OBJECT_free(ec->contentType);
    ec->contentType = OBJ_nid2obj(21);
  }
  return 1;
}

c_fn int CMS_EncryptedData_set1_key(CMS_ContentInfo * cms, const EVP_CIPHER * ciph, const unsigned char * key, size_t keylen) {
  CMS_EncryptedContentInfo * ec;
  if (!key || !keylen) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 251, __func__), ERR_set_error)((46), (130), ((void *)0));
    return 0;
  }
  if (ciph) {
    if ((EVP_CIPHER_get_flags(ciph) & 2097152) != 0) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 256, __func__), ERR_set_error)((46), (194), ((void *)0));
      return 0;
    }
    if (cms->d.other != ((void *)0)) {
      if (OBJ_obj2nid(cms->contentType) != 26) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 261, __func__), ERR_set_error)((46), (122), ((void *)0));
        return 0;
      }
      ASN1_item_free(((void *)(1 ? cms->d.encryptedData : (CMS_EncryptedData *)0)), (CMS_EncryptedData_it()));
      cms->d.encryptedData = ((void *)0);
    }
    cms->d.encryptedData = (CMS_EncryptedData *)ASN1_item_new((CMS_EncryptedData_it()));
    if (!cms->d.encryptedData) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 269, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
      return 0;
    }
    ASN1_OBJECT_free(cms->contentType);
    cms->contentType = OBJ_nid2obj(26);
    cms->d.encryptedData->version = 0;
  } else
    if (OBJ_obj2nid(cms->contentType) != 26 || cms->d.encryptedData == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_enc.c", 277, __func__), ERR_set_error)((46), (122), ((void *)0));
      return 0;
    }
  ec = cms->d.encryptedData->encryptedContentInfo;
  return ossl_cms_EncryptedContent_init(ec, ciph, key, keylen, ossl_cms_get0_cmsctx(cms));
}

c_fn BIO * ossl_cms_EncryptedData_init_bio(const CMS_ContentInfo * cms) {
  CMS_EncryptedData * enc = cms->d.encryptedData;
  if (enc->encryptedContentInfo->cipher && enc->unprotectedAttrs)
    enc->version = 2;
  return ossl_cms_EncryptedContent_init_bio(enc->encryptedContentInfo, ossl_cms_get0_cmsctx(cms), 0);
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsEnc
