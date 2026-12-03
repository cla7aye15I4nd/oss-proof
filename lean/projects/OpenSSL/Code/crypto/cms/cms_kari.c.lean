import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsKari

open C99

c_tu_begin sourceTU "crypto/cms/cms_kari.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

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

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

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

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_CIPHER_CTX_reset(EVP_CIPHER_CTX * c);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_set_peer(EVP_PKEY_CTX * ctx, EVP_PKEY * peer);

c_proto int EVP_PKEY_derive(EVP_PKEY_CTX * ctx, unsigned char * key, size_t * keylen);

c_proto int EVP_PKEY_keygen_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_keygen(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto EVP_PKEY * X509_get0_pubkey(const X509 * x);

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_ContentInfo_st;

c_typedef struct CMS_ContentInfo_st CMS_ContentInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct CMS_RecipientInfo_st;

c_typedef struct CMS_RecipientInfo_st CMS_RecipientInfo;

c_fwd struct CMS_RecipientEncryptedKey_st;

c_typedef struct CMS_RecipientEncryptedKey_st CMS_RecipientEncryptedKey;

c_fwd struct CMS_OtherKeyAttribute_st;

c_typedef struct CMS_OtherKeyAttribute_st CMS_OtherKeyAttribute;

c_fwd struct stack_st_CMS_SignerInfo;

c_fwd struct stack_st_CMS_RecipientEncryptedKey;

c_pp "__attribute__((unused))"
c_fn static inline CMS_RecipientEncryptedKey * ossl_check_CMS_RecipientEncryptedKey_type(CMS_RecipientEncryptedKey * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_RecipientEncryptedKey_sk_type(const struct stack_st_CMS_RecipientEncryptedKey * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CMS_RecipientEncryptedKey_sk_type(struct stack_st_CMS_RecipientEncryptedKey * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_CMS_RecipientInfo;

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_proto int CMS_RecipientInfo_kari_set0_pkey_and_peer(CMS_RecipientInfo * ri, EVP_PKEY * pk, X509 * peer);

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

c_fwd struct CMS_RecipientKeyIdentifier_st;

c_typedef struct CMS_RecipientKeyIdentifier_st CMS_RecipientKeyIdentifier;

c_fwd struct CMS_KeyAgreeRecipientIdentifier_st;

c_typedef struct CMS_KeyAgreeRecipientIdentifier_st CMS_KeyAgreeRecipientIdentifier;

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

c_struct CMS_RecipientEncryptedKey_st {
  CMS_KeyAgreeRecipientIdentifier * rid;
  ASN1_OCTET_STRING * encryptedKey;
  EVP_PKEY * pkey;
};

c_struct CMS_KeyAgreeRecipientIdentifier_st {
  int type;
  union {
    CMS_IssuerAndSerialNumber * issuerAndSerialNumber;
    CMS_RecipientKeyIdentifier * rKeyId;
  } d;
};

c_struct CMS_RecipientKeyIdentifier_st {
  ASN1_OCTET_STRING * subjectKeyIdentifier;
  ASN1_GENERALIZEDTIME * date;
  CMS_OtherKeyAttribute * other;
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

c_proto OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx);

c_proto const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx);

c_proto int ossl_cms_ias_cert_cmp(CMS_IssuerAndSerialNumber * ias, X509 * cert);

c_proto int ossl_cms_keyid_cert_cmp(ASN1_OCTET_STRING * keyid, X509 * cert);

c_proto int ossl_cms_set1_ias(CMS_IssuerAndSerialNumber * * pias, X509 * cert);

c_proto int ossl_cms_set1_keyid(ASN1_OCTET_STRING * * pkeyid, X509 * cert);

c_proto CMS_EncryptedContentInfo * ossl_cms_get0_env_enc_content(const CMS_ContentInfo * cms);

c_proto int ossl_cms_env_asn1_ctrl(CMS_RecipientInfo * ri, int cmd);

c_proto int ossl_cms_RecipientInfo_wrap_init(CMS_RecipientInfo * ri, const EVP_CIPHER * cipher);

c_proto extern const ASN1_ITEM * CMS_KeyAgreeRecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_OriginatorPublicKey_it(void);

c_proto extern const ASN1_ITEM * CMS_RecipientEncryptedKey_it(void);

c_proto extern const ASN1_ITEM * CMS_RecipientKeyIdentifier_it(void);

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

c_fn int CMS_RecipientInfo_kari_get0_alg(CMS_RecipientInfo * ri, X509_ALGOR * * palg, ASN1_OCTET_STRING * * pukm) {
  if (ri->type != 1) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_kari.c", 27, __func__), ERR_set_error)((46), (181), ((void *)0));
    return 0;
  }
  if (palg)
    *palg = ri->d.kari->keyEncryptionAlgorithm;
  if (pukm)
    *pukm = ri->d.kari->ukm;
  return 1;
}

c_fn struct stack_st_CMS_RecipientEncryptedKey * CMS_RecipientInfo_kari_get0_reks(CMS_RecipientInfo * ri) {
  if (ri->type != 1) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_kari.c", 43, __func__), ERR_set_error)((46), (181), ((void *)0));
    return ((void *)0);
  }
  return ri->d.kari->recipientEncryptedKeys;
}

c_fn int CMS_RecipientInfo_kari_get0_orig_id(CMS_RecipientInfo * ri, X509_ALGOR * * pubalg, ASN1_BIT_STRING * * pubkey, ASN1_OCTET_STRING * * keyid, X509_NAME * * issuer, ASN1_INTEGER * * sno) {
  CMS_OriginatorIdentifierOrKey * oik;
  if (ri->type != 1) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_kari.c", 59, __func__), ERR_set_error)((46), (181), ((void *)0));
    return 0;
  }
  oik = ri->d.kari->originator;
  if (issuer)
    *issuer = ((void *)0);
  if (sno)
    *sno = ((void *)0);
  if (keyid)
    *keyid = ((void *)0);
  if (pubalg)
    *pubalg = ((void *)0);
  if (pubkey)
    *pubkey = ((void *)0);
  if (oik->type == 0) {
    if (issuer)
      *issuer = oik->d.issuerAndSerialNumber->issuer;
    if (sno)
      *sno = oik->d.issuerAndSerialNumber->serialNumber;
  } else
    if (oik->type == 1) {
      if (keyid)
        *keyid = oik->d.subjectKeyIdentifier;
    } else
      if (oik->type == 2) {
        if (pubalg)
          *pubalg = oik->d.originatorKey->algorithm;
        if (pubkey)
          *pubkey = oik->d.originatorKey->publicKey;
      } else
        return 0;
  return 1;
}

c_fn int CMS_RecipientInfo_kari_orig_id_cmp(CMS_RecipientInfo * ri, X509 * cert) {
  CMS_OriginatorIdentifierOrKey * oik;
  if (ri->type != 1) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_kari.c", 96, __func__), ERR_set_error)((46), (181), ((void *)0));
    return -2;
  }
  oik = ri->d.kari->originator;
  if (oik->type == 0)
    return ossl_cms_ias_cert_cmp(oik->d.issuerAndSerialNumber, cert);
  else
    if (oik->type == 1)
      return ossl_cms_keyid_cert_cmp(oik->d.subjectKeyIdentifier, cert);
  return -1;
}

c_fn int CMS_RecipientEncryptedKey_get0_id(CMS_RecipientEncryptedKey * rek, ASN1_OCTET_STRING * * keyid, ASN1_GENERALIZEDTIME * * tm, CMS_OtherKeyAttribute * * other, X509_NAME * * issuer, ASN1_INTEGER * * sno) {
  CMS_KeyAgreeRecipientIdentifier * rid = rek->rid;
  if (rid->type == 0) {
    if (issuer)
      *issuer = rid->d.issuerAndSerialNumber->issuer;
    if (sno)
      *sno = rid->d.issuerAndSerialNumber->serialNumber;
    if (keyid)
      *keyid = ((void *)0);
    if (tm)
      *tm = ((void *)0);
    if (other)
      *other = ((void *)0);
  } else
    if (rid->type == 1) {
      if (keyid)
        *keyid = rid->d.rKeyId->subjectKeyIdentifier;
      if (tm)
        *tm = rid->d.rKeyId->date;
      if (other)
        *other = rid->d.rKeyId->other;
      if (issuer)
        *issuer = ((void *)0);
      if (sno)
        *sno = ((void *)0);
    } else
      return 0;
  return 1;
}

c_fn int CMS_RecipientEncryptedKey_cert_cmp(CMS_RecipientEncryptedKey * rek, X509 * cert) {
  CMS_KeyAgreeRecipientIdentifier * rid = rek->rid;
  if (rid->type == 0)
    return ossl_cms_ias_cert_cmp(rid->d.issuerAndSerialNumber, cert);
  else
    if (rid->type == 1)
      return ossl_cms_keyid_cert_cmp(rid->d.rKeyId->subjectKeyIdentifier, cert);
    else
      return -1;
}

c_fn int CMS_RecipientInfo_kari_set0_pkey_and_peer(CMS_RecipientInfo * ri, EVP_PKEY * pk, X509 * peer) {
  EVP_PKEY_CTX * pctx;
  CMS_KeyAgreeRecipientInfo * kari;
  if (ri == ((void *)0) || ri->type != 1) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_kari.c", 163, __func__), ERR_set_error)((46), (181), ((void *)0));
    return 0;
  }
  kari = ri->d.kari;
  EVP_PKEY_CTX_free(kari->pctx);
  kari->pctx = ((void *)0);
  if (pk == ((void *)0))
    return 1;
  pctx = EVP_PKEY_CTX_new_from_pkey(ossl_cms_ctx_get0_libctx(kari->cms_ctx), pk, ossl_cms_ctx_get0_propq(kari->cms_ctx));
  if (pctx == ((void *)0) || EVP_PKEY_derive_init(pctx) <= 0)
    goto err;
  if (peer != ((void *)0)) {
    EVP_PKEY * pub_pkey = X509_get0_pubkey(peer);
    if (EVP_PKEY_derive_set_peer(pctx, pub_pkey) <= 0)
      goto err;
  }
  kari->pctx = pctx;
  return 1;
  err:
  EVP_PKEY_CTX_free(pctx);
  return 0;
}

c_fn int CMS_RecipientInfo_kari_set0_pkey(CMS_RecipientInfo * ri, EVP_PKEY * pk) {
  return CMS_RecipientInfo_kari_set0_pkey_and_peer(ri, pk, ((void *)0));
}

c_fn EVP_CIPHER_CTX * CMS_RecipientInfo_kari_get0_ctx(CMS_RecipientInfo * ri) {
  if (ri != ((void *)0) && ri->type == 1)
    return ri->d.kari->ctx;
  return ((void *)0);
}

c_fn static int cms_kek_cipher(unsigned char * * pout, size_t * poutlen, const unsigned char * in, size_t inlen, CMS_KeyAgreeRecipientInfo * kari, int enc) {
  unsigned char kek[64];
  size_t keklen;
  int rv = 0;
  unsigned char * out = ((void *)0);
  size_t out_alloc_len = 0;
  int outlen;
  size_t outsize;
  keklen = EVP_CIPHER_CTX_get_key_length(kari->ctx);
  if (keklen > 64 || inlen > 2147483647)
    return 0;
  if (EVP_PKEY_derive(kari->pctx, kek, &keklen) <= 0)
    goto err;
  if (!EVP_CipherInit_ex(kari->ctx, ((void *)0), ((void *)0), kek, ((void *)0), enc))
    goto err;
  if (!EVP_CipherUpdate(kari->ctx, ((void *)0), &outlen, in, (int)inlen))
    goto err;
  outsize = (size_t)outlen < inlen ? inlen : (size_t)outlen;
  out = CRYPTO_malloc(outsize, "crypto/cms/cms_kari.c", 241);
  if (out == ((void *)0))
    goto err;
  out_alloc_len = (size_t)outlen;
  if (!EVP_CipherUpdate(kari->ctx, out, &outlen, in, (int)inlen))
    goto err;
  *pout = out;
  *poutlen = (size_t)outlen;
  rv = 1;
  err:
  OPENSSL_cleanse(kek, keklen);
  if (!rv)
    CRYPTO_clear_free(out, out_alloc_len, "crypto/cms/cms_kari.c", 254);
  EVP_CIPHER_CTX_reset(kari->ctx);
  EVP_PKEY_CTX_free(kari->pctx);
  kari->pctx = ((void *)0);
  return rv;
}

c_fn int CMS_RecipientInfo_kari_decrypt(CMS_ContentInfo * cms, CMS_RecipientInfo * ri, CMS_RecipientEncryptedKey * rek) {
  int rv = 0;
  unsigned char * enckey = ((void *)0);
  unsigned char * cek = ((void *)0);
  size_t enckeylen;
  size_t ceklen;
  CMS_EncryptedContentInfo * ec;
  if (cms == ((void *)0) || ri == ((void *)0) || rek == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_kari.c", 273, __func__), ERR_set_error)((46), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ri->type != 1) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_kari.c", 277, __func__), ERR_set_error)((46), (181), ((void *)0));
    return 0;
  }
  ec = ossl_cms_get0_env_enc_content(cms);
  if (ec == ((void *)0))
    return 0;
  enckeylen = rek->encryptedKey->length;
  enckey = rek->encryptedKey->data;
  if (!ossl_cms_env_asn1_ctrl(ri, 1))
    goto err;
  if (!cms_kek_cipher(&cek, &ceklen, enckey, enckeylen, ri->d.kari, 0))
    goto err;
  CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_kari.c", 292);
  ec->key = cek;
  ec->keylen = ceklen;
  cek = ((void *)0);
  rv = 1;
  err:
  CRYPTO_free(cek, "crypto/cms/cms_kari.c", 298);
  return rv;
}

c_fn static int cms_kari_create_ephemeral_key(CMS_KeyAgreeRecipientInfo * kari, EVP_PKEY * pk) {
  EVP_PKEY_CTX * pctx = ((void *)0);
  EVP_PKEY * ekey = ((void *)0);
  int rv = 0;
  const CMS_CTX * ctx = kari->cms_ctx;
  OSSL_LIB_CTX * libctx = ossl_cms_ctx_get0_libctx(ctx);
  const char * propq = ossl_cms_ctx_get0_propq(ctx);
  pctx = EVP_PKEY_CTX_new_from_pkey(libctx, pk, propq);
  if (pctx == ((void *)0))
    goto err;
  if (EVP_PKEY_keygen_init(pctx) <= 0)
    goto err;
  if (EVP_PKEY_keygen(pctx, &ekey) <= 0)
    goto err;
  EVP_PKEY_CTX_free(pctx);
  pctx = EVP_PKEY_CTX_new_from_pkey(libctx, ekey, propq);
  if (pctx == ((void *)0))
    goto err;
  if (EVP_PKEY_derive_init(pctx) <= 0)
    goto err;
  kari->pctx = pctx;
  rv = 1;
  err:
  if (!rv)
    EVP_PKEY_CTX_free(pctx);
  EVP_PKEY_free(ekey);
  return rv;
}

c_fn static int cms_kari_set_originator_private_key(CMS_KeyAgreeRecipientInfo * kari, EVP_PKEY * originatorPrivKey) {
  EVP_PKEY_CTX * pctx = ((void *)0);
  int rv = 0;
  const CMS_CTX * ctx = kari->cms_ctx;
  pctx = EVP_PKEY_CTX_new_from_pkey(ossl_cms_ctx_get0_libctx(ctx), originatorPrivKey, ossl_cms_ctx_get0_propq(ctx));
  if (pctx == ((void *)0))
    goto err;
  if (EVP_PKEY_derive_init(pctx) <= 0)
    goto err;
  kari->pctx = pctx;
  rv = 1;
  err:
  if (rv == 0)
    EVP_PKEY_CTX_free(pctx);
  return rv;
}

c_fn int ossl_cms_RecipientInfo_kari_init(CMS_RecipientInfo * ri, X509 * recip, EVP_PKEY * recipPubKey, X509 * originator, EVP_PKEY * originatorPrivKey, unsigned int flags, const CMS_CTX * ctx) {
  CMS_KeyAgreeRecipientInfo * kari;
  CMS_RecipientEncryptedKey * rek = ((void *)0);
  ri->d.kari = (CMS_KeyAgreeRecipientInfo *)ASN1_item_new((CMS_KeyAgreeRecipientInfo_it()));
  if (ri->d.kari == ((void *)0))
    return 0;
  ri->encoded_type = ri->type = 1;
  kari = ri->d.kari;
  kari->version = 3;
  kari->cms_ctx = ctx;
  rek = (CMS_RecipientEncryptedKey *)ASN1_item_new((CMS_RecipientEncryptedKey_it()));
  if (rek == ((void *)0))
    return 0;
  if (!OPENSSL_sk_push(ossl_check_CMS_RecipientEncryptedKey_sk_type(kari->recipientEncryptedKeys), ossl_check_CMS_RecipientEncryptedKey_type(rek))) {
    ASN1_item_free(((void *)(1 ? rek : (CMS_RecipientEncryptedKey *)0)), (CMS_RecipientEncryptedKey_it()));
    return 0;
  }
  if (flags & 65536) {
    rek->rid->type = 1;
    rek->rid->d.rKeyId = (CMS_RecipientKeyIdentifier *)ASN1_item_new((CMS_RecipientKeyIdentifier_it()));
    if (rek->rid->d.rKeyId == ((void *)0))
      return 0;
    if (!ossl_cms_set1_keyid(&rek->rid->d.rKeyId->subjectKeyIdentifier, recip))
      return 0;
  } else {
    rek->rid->type = 0;
    if (!ossl_cms_set1_ias(&rek->rid->d.issuerAndSerialNumber, recip))
      return 0;
  }
  if (originatorPrivKey == ((void *)0) && originator == ((void *)0)) {
    if (!cms_kari_create_ephemeral_key(kari, recipPubKey))
      return 0;
  } else {
    CMS_OriginatorIdentifierOrKey * oik = ri->d.kari->originator;
    if (originatorPrivKey == ((void *)0) || originator == ((void *)0))
      return 0;
    if (flags & 2097152) {
      oik->type = 1;
      oik->d.subjectKeyIdentifier = ASN1_OCTET_STRING_new();
      if (oik->d.subjectKeyIdentifier == ((void *)0))
        return 0;
      if (!ossl_cms_set1_keyid(&oik->d.subjectKeyIdentifier, originator))
        return 0;
    } else {
      oik->type = 0;
      if (!ossl_cms_set1_ias(&oik->d.issuerAndSerialNumber, originator))
        return 0;
    }
    if (!cms_kari_set_originator_private_key(kari, originatorPrivKey))
      return 0;
  }
  if (!EVP_PKEY_up_ref(recipPubKey))
    return 0;
  rek->pkey = recipPubKey;
  return 1;
}

c_fn int ossl_cms_RecipientInfo_kari_encrypt(const CMS_ContentInfo * cms, CMS_RecipientInfo * ri) {
  CMS_KeyAgreeRecipientInfo * kari;
  CMS_EncryptedContentInfo * ec;
  CMS_RecipientEncryptedKey * rek;
  struct stack_st_CMS_RecipientEncryptedKey * reks;
  int i;
  if (ri->type != 1) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_kari.c", 447, __func__), ERR_set_error)((46), (181), ((void *)0));
    return 0;
  }
  kari = ri->d.kari;
  reks = kari->recipientEncryptedKeys;
  ec = ossl_cms_get0_env_enc_content(cms);
  if (!ossl_cms_RecipientInfo_wrap_init(ri, ec->cipher))
    return 0;
  if (kari->originator->type == -1) {
    CMS_OriginatorIdentifierOrKey * oik = kari->originator;
    oik->type = 2;
    oik->d.originatorKey = (CMS_OriginatorPublicKey *)ASN1_item_new((CMS_OriginatorPublicKey_it()));
    if (!oik->d.originatorKey)
      return 0;
  } else {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_kari.c", 471, __func__), ERR_set_error)((46), (196), ((void *)0));
    return 0;
  }
  if (!ossl_cms_env_asn1_ctrl(ri, 0))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_RecipientEncryptedKey_sk_type(reks)); i++) {
    unsigned char * enckey;
    size_t enckeylen;
    rek = ((CMS_RecipientEncryptedKey *)OPENSSL_sk_value(ossl_check_const_CMS_RecipientEncryptedKey_sk_type(reks), (i)));
    if (EVP_PKEY_derive_set_peer(kari->pctx, rek->pkey) <= 0)
      return 0;
    if (!cms_kek_cipher(&enckey, &enckeylen, ec->key, ec->keylen, kari, 1))
      return 0;
    ASN1_STRING_set0(rek->encryptedKey, enckey, (int)enckeylen);
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsKari
