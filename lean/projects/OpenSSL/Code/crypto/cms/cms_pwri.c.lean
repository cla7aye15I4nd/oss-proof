import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsPwri

open C99

c_tu_begin sourceTU "crypto/cms/cms_pwri.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef __int32_t int32_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint32_t uint32_t;

c_typedef ssize_t ossl_ssize_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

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

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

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

c_proto void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t);

c_proto ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_OCTET_STRING * * oct);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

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

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_type(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_DecryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_DecryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_set_padding(EVP_CIPHER_CTX * c, int pad);

c_proto int EVP_CIPHER_param_to_asn1(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto int EVP_CIPHER_asn1_to_param(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto int EVP_PBE_CipherInit_ex(ASN1_OBJECT * pbe_obj, const char * pass, int passlen, ASN1_TYPE * param, EVP_CIPHER_CTX * ctx, int en_de, OSSL_LIB_CTX * libctx, const char * propq);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto X509_ALGOR * PKCS5_pbkdf2_set_ex(int iter, unsigned char * salt, int saltlen, int prf_nid, int keylen, OSSL_LIB_CTX * libctx);

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_ContentInfo_st;

c_typedef struct CMS_ContentInfo_st CMS_ContentInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct CMS_RecipientInfo_st;

c_typedef struct CMS_RecipientInfo_st CMS_RecipientInfo;

c_fwd struct CMS_OtherKeyAttribute_st;

c_typedef struct CMS_OtherKeyAttribute_st CMS_OtherKeyAttribute;

c_fwd struct stack_st_CMS_SignerInfo;

c_fwd struct stack_st_CMS_RecipientEncryptedKey;

c_fwd struct stack_st_CMS_RecipientInfo;

c_pp "__attribute__((unused))"
c_fn static inline CMS_RecipientInfo * ossl_check_CMS_RecipientInfo_type(CMS_RecipientInfo * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CMS_RecipientInfo_sk_type(struct stack_st_CMS_RecipientInfo * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_proto struct stack_st_CMS_RecipientInfo * CMS_get0_RecipientInfos(CMS_ContentInfo * cms);

c_proto int CMS_RecipientInfo_set0_password(CMS_RecipientInfo * ri, unsigned char * pass, ossl_ssize_t passlen);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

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

c_fwd struct CMS_IssuerAndSerialNumber_st;

c_typedef struct CMS_IssuerAndSerialNumber_st CMS_IssuerAndSerialNumber;

c_fwd struct CMS_EncapsulatedContentInfo_st;

c_typedef struct CMS_EncapsulatedContentInfo_st CMS_EncapsulatedContentInfo;

c_fwd struct CMS_SignerIdentifier_st;

c_typedef struct CMS_SignerIdentifier_st CMS_SignerIdentifier;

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

c_fwd struct CMS_KeyTransRecipientInfo_st;

c_typedef struct CMS_KeyTransRecipientInfo_st CMS_KeyTransRecipientInfo;

c_fwd struct CMS_OriginatorPublicKey_st;

c_typedef struct CMS_OriginatorPublicKey_st CMS_OriginatorPublicKey;

c_fwd struct CMS_OriginatorIdentifierOrKey_st;

c_typedef struct CMS_OriginatorIdentifierOrKey_st CMS_OriginatorIdentifierOrKey;

c_fwd struct CMS_KeyAgreeRecipientInfo_st;

c_typedef struct CMS_KeyAgreeRecipientInfo_st CMS_KeyAgreeRecipientInfo;

c_fwd struct CMS_KEKIdentifier_st;

c_typedef struct CMS_KEKIdentifier_st CMS_KEKIdentifier;

c_fwd struct CMS_KEKRecipientInfo_st;

c_typedef struct CMS_KEKRecipientInfo_st CMS_KEKRecipientInfo;

c_fwd struct CMS_PasswordRecipientInfo_st;

c_typedef struct CMS_PasswordRecipientInfo_st CMS_PasswordRecipientInfo;

c_fwd struct CMS_OtherRecipientInfo_st;

c_typedef struct CMS_OtherRecipientInfo_st CMS_OtherRecipientInfo;

c_fwd struct CMS_KEMRecipientInfo_st;

c_typedef struct CMS_KEMRecipientInfo_st CMS_KEMRecipientInfo;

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

c_struct CMS_SignerIdentifier_st {
  int type;
  union {
    CMS_IssuerAndSerialNumber * issuerAndSerialNumber;
    ASN1_OCTET_STRING * subjectKeyIdentifier;
  } d;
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

c_struct CMS_RecipientInfo_st {
  int encoded_type;
  union {
    CMS_KeyTransRecipientInfo * ktri;
    CMS_KeyAgreeRecipientInfo * kari;
    CMS_KEKRecipientInfo * kekri;
    CMS_PasswordRecipientInfo * pwri;
    CMS_OtherRecipientInfo * ori;
  } d;
  int type;
};

c_typedef CMS_SignerIdentifier CMS_RecipientIdentifier;

c_struct CMS_KeyTransRecipientInfo_st {
  int32_t version;
  CMS_RecipientIdentifier * rid;
  X509_ALGOR * keyEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedKey;
  X509 * recip;
  EVP_PKEY * pkey;
  EVP_PKEY_CTX * pctx;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_KeyAgreeRecipientInfo_st {
  int32_t version;
  CMS_OriginatorIdentifierOrKey * originator;
  ASN1_OCTET_STRING * ukm;
  X509_ALGOR * keyEncryptionAlgorithm;
  struct stack_st_CMS_RecipientEncryptedKey * recipientEncryptedKeys;
  EVP_PKEY_CTX * pctx;
  EVP_CIPHER_CTX * ctx;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_OriginatorIdentifierOrKey_st {
  int type;
  union {
    CMS_IssuerAndSerialNumber * issuerAndSerialNumber;
    ASN1_OCTET_STRING * subjectKeyIdentifier;
    CMS_OriginatorPublicKey * originatorKey;
  } d;
};

c_struct CMS_OriginatorPublicKey_st {
  X509_ALGOR * algorithm;
  ASN1_BIT_STRING * publicKey;
};

c_struct CMS_KEKRecipientInfo_st {
  int32_t version;
  CMS_KEKIdentifier * kekid;
  X509_ALGOR * keyEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedKey;
  unsigned char * key;
  size_t keylen;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_KEKIdentifier_st {
  ASN1_OCTET_STRING * keyIdentifier;
  ASN1_GENERALIZEDTIME * date;
  CMS_OtherKeyAttribute * other;
};

c_struct CMS_PasswordRecipientInfo_st {
  int32_t version;
  X509_ALGOR * keyDerivationAlgorithm;
  X509_ALGOR * keyEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedKey;
  unsigned char * pass;
  size_t passlen;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_OtherRecipientInfo_st {
  ASN1_OBJECT * oriType;
  union {
    CMS_KEMRecipientInfo * kemri;
    ASN1_TYPE * other;
  } d;
};

c_struct CMS_KEMRecipientInfo_st {
  int32_t version;
  CMS_RecipientIdentifier * rid;
  X509_ALGOR * kem;
  ASN1_OCTET_STRING * kemct;
  X509_ALGOR * kdf;
  uint32_t kekLength;
  ASN1_OCTET_STRING * ukm;
  X509_ALGOR * wrap;
  ASN1_OCTET_STRING * encryptedKey;
  EVP_PKEY_CTX * pctx;
  EVP_CIPHER_CTX * ctx;
  const CMS_CTX * cms_ctx;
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

c_struct CMS_IssuerAndSerialNumber_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_struct CMS_OtherKeyAttribute_st {
  ASN1_OBJECT * keyAttrId;
  ASN1_TYPE * keyAttr;
};

c_proto extern const ASN1_ITEM * CMS_RecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_PasswordRecipientInfo_it(void);

c_proto const CMS_CTX * ossl_cms_get0_cmsctx(const CMS_ContentInfo * cms);

c_proto OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx);

c_proto const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx);

c_proto CMS_EncryptedContentInfo * ossl_cms_get0_env_enc_content(const CMS_ContentInfo * cms);

c_fn int CMS_RecipientInfo_set0_password(CMS_RecipientInfo * ri, unsigned char * pass, ossl_ssize_t passlen) {
  CMS_PasswordRecipientInfo * pwri;
  if (ri->type != 3) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 27, __func__), ERR_set_error)((46), (177), ((void *)0));
    return 0;
  }
  pwri = ri->d.pwri;
  pwri->pass = pass;
  if (pass && passlen < 0)
    passlen = strlen((char *)pass);
  pwri->passlen = passlen;
  return 1;
}

c_fn CMS_RecipientInfo * CMS_add0_recipient_password(CMS_ContentInfo * cms, int iter, int wrap_nid, int pbe_nid, unsigned char * pass, ossl_ssize_t passlen, const EVP_CIPHER * kekciph) {
  struct stack_st_CMS_RecipientInfo * ris;
  CMS_RecipientInfo * ri = ((void *)0);
  CMS_EncryptedContentInfo * ec;
  CMS_PasswordRecipientInfo * pwri;
  EVP_CIPHER_CTX * ctx = ((void *)0);
  X509_ALGOR * encalg = ((void *)0);
  unsigned char iv[16];
  int ivlen;
  const CMS_CTX * cms_ctx = ossl_cms_get0_cmsctx(cms);
  ec = ossl_cms_get0_env_enc_content(cms);
  if (ec == ((void *)0))
    return ((void *)0);
  ris = CMS_get0_RecipientInfos(cms);
  if (ris == ((void *)0))
    return ((void *)0);
  if (wrap_nid <= 0)
    wrap_nid = 893;
  if (kekciph == ((void *)0))
    kekciph = ec->cipher;
  if (kekciph == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 71, __func__), ERR_set_error)((46), (126), ((void *)0));
    return ((void *)0);
  }
  if ((EVP_CIPHER_get_flags(kekciph) & 2097152) != 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 75, __func__), ERR_set_error)((46), (153), ((void *)0));
    return ((void *)0);
  }
  if (wrap_nid != 893) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 79, __func__), ERR_set_error)((46), (179), ((void *)0));
    return ((void *)0);
  }
  encalg = X509_ALGOR_new();
  if (encalg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 86, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ctx = EVP_CIPHER_CTX_new();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 91, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_EncryptInit_ex(ctx, kekciph, ((void *)0), ((void *)0), ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 96, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ivlen = EVP_CIPHER_CTX_get_iv_length(ctx);
  if (ivlen < 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 102, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (ivlen > 0) {
    if (RAND_bytes_ex(ossl_cms_ctx_get0_libctx(cms_ctx), iv, ivlen, 0) <= 0)
      goto err;
    if (EVP_EncryptInit_ex(ctx, ((void *)0), ((void *)0), ((void *)0), iv) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 110, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
      goto err;
    }
    encalg->parameter = ASN1_TYPE_new();
    if (!encalg->parameter) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 115, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (EVP_CIPHER_param_to_asn1(ctx, encalg->parameter) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 119, __func__), ERR_set_error)((46), (102), ((void *)0));
      goto err;
    }
  }
  encalg->algorithm = OBJ_nid2obj(EVP_CIPHER_get_type(EVP_CIPHER_CTX_get0_cipher(ctx)));
  EVP_CIPHER_CTX_free(ctx);
  ctx = ((void *)0);
  ri = (CMS_RecipientInfo *)ASN1_item_new((CMS_RecipientInfo_it()));
  if (ri == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 132, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ri->d.pwri = (CMS_PasswordRecipientInfo *)ASN1_item_new((CMS_PasswordRecipientInfo_it()));
  if (ri->d.pwri == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 138, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ri->encoded_type = ri->type = 3;
  pwri = ri->d.pwri;
  pwri->cms_ctx = cms_ctx;
  X509_ALGOR_free(pwri->keyEncryptionAlgorithm);
  pwri->keyEncryptionAlgorithm = X509_ALGOR_new();
  if (pwri->keyEncryptionAlgorithm == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 149, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  pwri->keyEncryptionAlgorithm->algorithm = OBJ_nid2obj(wrap_nid);
  pwri->keyEncryptionAlgorithm->parameter = ASN1_TYPE_new();
  if (pwri->keyEncryptionAlgorithm->parameter == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 155, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!ASN1_item_pack(encalg, (X509_ALGOR_it()), &pwri->keyEncryptionAlgorithm->parameter->value.sequence)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 161, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  pwri->keyEncryptionAlgorithm->parameter->type = 16;
  X509_ALGOR_free(encalg);
  encalg = ((void *)0);
  pwri->keyDerivationAlgorithm = PKCS5_pbkdf2_set_ex(iter, ((void *)0), 0, -1, -1, cms_ctx->libctx);
  if (pwri->keyDerivationAlgorithm == ((void *)0))
    goto err;
  CMS_RecipientInfo_set0_password(ri, pass, passlen);
  pwri->version = 0;
  if (!OPENSSL_sk_push(ossl_check_CMS_RecipientInfo_sk_type(ris), ossl_check_CMS_RecipientInfo_type(ri))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 181, __func__), ERR_set_error)((46), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return ri;
  err:
  EVP_CIPHER_CTX_free(ctx);
  if (ri)
    ASN1_item_free(((void *)(1 ? ri : (CMS_RecipientInfo *)0)), (CMS_RecipientInfo_it()));
  X509_ALGOR_free(encalg);
  return ((void *)0);
}

c_fn static int kek_unwrap_key(unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen, EVP_CIPHER_CTX * ctx) {
  int blocklen = EVP_CIPHER_CTX_get_block_size(ctx);
  unsigned char * tmp;
  int outl;
  int rv = 0;
  if (blocklen < 4)
    return 0;
  if (inlen < 2 * (size_t)blocklen) {
    return 0;
  }
  if (inlen > 2147483647 || inlen % blocklen) {
    return 0;
  }
  if ((tmp = CRYPTO_malloc(inlen, "crypto/cms/cms_pwri.c", 219)) == ((void *)0))
    return 0;
  if (!EVP_DecryptUpdate(ctx, tmp + inlen - 2 * blocklen, &outl, in + inlen - 2 * blocklen, blocklen * 2) || !EVP_DecryptUpdate(ctx, tmp, &outl, tmp + inlen - blocklen, blocklen) || !EVP_DecryptUpdate(ctx, tmp, &outl, in, (int)(inlen - blocklen)) || !EVP_DecryptInit_ex(ctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0)) || !EVP_DecryptUpdate(ctx, tmp, &outl, tmp, (int)inlen))
    goto err;
  if (((tmp[1] ^ tmp[4]) & (tmp[2] ^ tmp[5]) & (tmp[3] ^ tmp[6])) != 255) {
    goto err;
  }
  if (inlen < 4 + (size_t)tmp[0]) {
    goto err;
  }
  *outlen = (size_t)tmp[0];
  memcpy(out, tmp + 4, *outlen);
  rv = 1;
  err:
  CRYPTO_clear_free(tmp, inlen, "crypto/cms/cms_pwri.c", 252);
  return rv;
}

c_fn static int kek_wrap_key(unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen, EVP_CIPHER_CTX * ctx, const CMS_CTX * cms_ctx) {
  size_t blocklen = EVP_CIPHER_CTX_get_block_size(ctx);
  size_t olen;
  int dummy;
  if (blocklen == 0)
    return 0;
  olen = (inlen + 4 + blocklen - 1) / blocklen;
  olen *= blocklen;
  if (olen < 2 * blocklen) {
    return 0;
  }
  if (inlen > 255) {
    return 0;
  }
  if (out) {
    out[0] = (unsigned char)inlen;
    out[1] = in[0] ^ 255;
    out[2] = in[1] ^ 255;
    out[3] = in[2] ^ 255;
    memcpy(out + 4, in, inlen);
    if (olen > inlen + 4 && RAND_bytes_ex(ossl_cms_ctx_get0_libctx(cms_ctx), out + 4 + inlen, olen - 4 - inlen, 0) <= 0)
      return 0;
    if (!EVP_EncryptUpdate(ctx, out, &dummy, out, (int)olen) || !EVP_EncryptUpdate(ctx, out, &dummy, out, (int)olen))
      return 0;
  }
  *outlen = olen;
  return 1;
}

c_fn int ossl_cms_RecipientInfo_pwri_crypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri, int en_de) {
  CMS_EncryptedContentInfo * ec;
  CMS_PasswordRecipientInfo * pwri;
  int r = 0;
  X509_ALGOR * algtmp;
  X509_ALGOR * kekalg = ((void *)0);
  EVP_CIPHER_CTX * kekctx = ((void *)0);
  char name[50];
  EVP_CIPHER * kekcipher;
  unsigned char * key = ((void *)0);
  size_t keylen;
  size_t key_alloc_len = 0;
  const CMS_CTX * cms_ctx = ossl_cms_get0_cmsctx(cms);
  ec = ossl_cms_get0_env_enc_content(cms);
  if (ec == ((void *)0))
    return 0;
  pwri = ri->d.pwri;
  if (pwri->pass == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 329, __func__), ERR_set_error)((46), (178), ((void *)0));
    return 0;
  }
  algtmp = pwri->keyEncryptionAlgorithm;
  if (!algtmp || OBJ_obj2nid(algtmp->algorithm) != 893) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 335, __func__), ERR_set_error)((46), (179), ((void *)0));
    return 0;
  }
  kekalg = ASN1_TYPE_unpack_sequence((X509_ALGOR_it()), algtmp->parameter);
  if (kekalg == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 343, __func__), ERR_set_error)((46), (176), ((void *)0));
    return 0;
  }
  OBJ_obj2txt(name, (sizeof((name))), kekalg->algorithm, 0);
  kekcipher = EVP_CIPHER_fetch(ossl_cms_ctx_get0_libctx(cms_ctx), name, ossl_cms_ctx_get0_propq(cms_ctx));
  if (kekcipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 352, __func__), ERR_set_error)((46), (148), ((void *)0));
    goto err;
  }
  kekctx = EVP_CIPHER_CTX_new();
  if (kekctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 358, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EVP_CipherInit_ex(kekctx, kekcipher, ((void *)0), ((void *)0), ((void *)0), en_de))
    goto err;
  EVP_CIPHER_CTX_set_padding(kekctx, 0);
  if (EVP_CIPHER_asn1_to_param(kekctx, kekalg->parameter) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 366, __func__), ERR_set_error)((46), (102), ((void *)0));
    goto err;
  }
  algtmp = pwri->keyDerivationAlgorithm;
  if (algtmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 375, __func__), ERR_set_error)(46, 176, "Missing KeyDerivationAlgorithm");
    goto err;
  }
  if (!EVP_PBE_CipherInit_ex(algtmp->algorithm, (char *)pwri->pass, (int)pwri->passlen, algtmp->parameter, kekctx, en_de, cms_ctx->libctx, cms_ctx->propq)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 383, __func__), ERR_set_error)((46), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (en_de) {
    if (!kek_wrap_key(((void *)0), &keylen, ec->key, ec->keylen, kekctx, cms_ctx))
      goto err;
    key = CRYPTO_malloc(keylen, "crypto/cms/cms_pwri.c", 394);
    if (key == ((void *)0))
      goto err;
    key_alloc_len = keylen;
    if (!kek_wrap_key(key, &keylen, ec->key, ec->keylen, kekctx, cms_ctx))
      goto err;
    pwri->encryptedKey->data = key;
    pwri->encryptedKey->length = (int)keylen;
  } else {
    key = CRYPTO_malloc(pwri->encryptedKey->length, "crypto/cms/cms_pwri.c", 405);
    if (key == ((void *)0))
      goto err;
    key_alloc_len = (size_t)pwri->encryptedKey->length;
    if (!kek_unwrap_key(key, &keylen, pwri->encryptedKey->data, pwri->encryptedKey->length, kekctx)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_pwri.c", 412, __func__), ERR_set_error)((46), (180), ((void *)0));
      goto err;
    }
    CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_pwri.c", 416);
    ec->key = key;
    ec->keylen = keylen;
  }
  r = 1;
  err:
  EVP_CIPHER_free(kekcipher);
  EVP_CIPHER_CTX_free(kekctx);
  if (!r)
    CRYPTO_clear_free(key, key_alloc_len, "crypto/cms/cms_pwri.c", 428);
  X509_ALGOR_free(kekalg);
  return r;
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsPwri
