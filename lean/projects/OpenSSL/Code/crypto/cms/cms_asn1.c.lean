import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsAsn1

open C99

c_tu_begin sourceTU "crypto/cms/cms_asn1.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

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

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_it(void);

c_proto extern const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void);

c_proto extern const ASN1_ITEM * ASN1_OCTET_STRING_NDEF_it(void);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_struct ASN1_TEMPLATE_st {
  unsigned long flags;
  long tag;
  unsigned long offset;
  const char * field_name;
  ASN1_ITEM_EXP * item;
};

c_fwd struct ASN1_ADB_TABLE_st;

c_typedef struct ASN1_ADB_TABLE_st ASN1_ADB_TABLE;

c_fwd struct ASN1_ADB_st;

c_typedef struct ASN1_ADB_st ASN1_ADB;

c_struct ASN1_ADB_st {
  unsigned long flags;
  unsigned long offset;
  int (*adb_cb)(long *);
  const ASN1_ADB_TABLE * tbl;
  long tblcount;
  const ASN1_TEMPLATE * default_tt;
  const ASN1_TEMPLATE * null_tt;
};

c_struct ASN1_ADB_TABLE_st {
  long value;
  const ASN1_TEMPLATE tt;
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

c_typedef_fn int ASN1_aux_cb(int, ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_typedef_fn int ASN1_aux_const_cb(int, const ASN1_VALUE * *, const ASN1_ITEM *, void *);

c_struct ASN1_AUX_st {
  void * app_data;
  int flags;
  int ref_offset;
  int ref_lock;
  ASN1_aux_cb * asn1_cb;
  int enc_offset;
  ASN1_aux_const_cb * asn1_const_cb;
};

c_typedef struct ASN1_AUX_st ASN1_AUX;

c_struct ASN1_STREAM_ARG_st {
  BIO * out;
  BIO * ndef_bio;
  unsigned char * * boundary;
};

c_typedef struct ASN1_STREAM_ARG_st ASN1_STREAM_ARG;

c_proto extern const ASN1_ITEM * ASN1_SEQUENCE_it(void);

c_proto extern const ASN1_ITEM * INT32_it(void);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto void EVP_CIPHER_CTX_set_flags(EVP_CIPHER_CTX * ctx, int flags);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern const ASN1_ITEM * X509_ATTRIBUTE_it(void);

c_proto extern const ASN1_ITEM * X509_NAME_it(void);

c_proto extern void X509_free(X509 * a);

c_proto extern const ASN1_ITEM * X509_it(void);

c_proto extern const ASN1_ITEM * X509_CRL_it(void);

c_fwd struct stack_st_GENERAL_NAMES;

c_proto extern const ASN1_ITEM * GENERAL_NAMES_it(void);

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_ContentInfo_st;

c_typedef struct CMS_ContentInfo_st CMS_ContentInfo;

c_fwd struct CMS_SignerInfo_st;

c_typedef struct CMS_SignerInfo_st CMS_SignerInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct CMS_CertificateChoices;

c_typedef struct CMS_CertificateChoices CMS_CertificateChoices;

c_fwd struct CMS_RevocationInfoChoice_st;

c_typedef struct CMS_RevocationInfoChoice_st CMS_RevocationInfoChoice;

c_fwd struct CMS_RecipientInfo_st;

c_typedef struct CMS_RecipientInfo_st CMS_RecipientInfo;

c_fwd struct CMS_ReceiptRequest_st;

c_typedef struct CMS_ReceiptRequest_st CMS_ReceiptRequest;

c_fwd struct CMS_Receipt_st;

c_typedef struct CMS_Receipt_st CMS_Receipt;

c_fwd struct CMS_RecipientEncryptedKey_st;

c_typedef struct CMS_RecipientEncryptedKey_st CMS_RecipientEncryptedKey;

c_fwd struct CMS_OtherKeyAttribute_st;

c_typedef struct CMS_OtherKeyAttribute_st CMS_OtherKeyAttribute;

c_fwd struct stack_st_CMS_SignerInfo;

c_fwd struct stack_st_CMS_RecipientEncryptedKey;

c_fwd struct stack_st_CMS_RecipientInfo;

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_proto extern const ASN1_ITEM * CMS_EnvelopedData_it(void);

c_proto BIO * CMS_dataInit(CMS_ContentInfo * cms, BIO * icont);

c_proto int CMS_dataFinal(CMS_ContentInfo * cms, BIO * bio);

c_proto ASN1_OCTET_STRING * * CMS_get0_content(CMS_ContentInfo * cms);

c_fwd struct CMS_IssuerAndSerialNumber_st;

c_typedef struct CMS_IssuerAndSerialNumber_st CMS_IssuerAndSerialNumber;

c_fwd struct CMS_EncapsulatedContentInfo_st;

c_typedef struct CMS_EncapsulatedContentInfo_st CMS_EncapsulatedContentInfo;

c_fwd struct CMS_SignerIdentifier_st;

c_typedef struct CMS_SignerIdentifier_st CMS_SignerIdentifier;

c_fwd struct CMS_OtherRevocationInfoFormat_st;

c_typedef struct CMS_OtherRevocationInfoFormat_st CMS_OtherRevocationInfoFormat;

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

c_fwd struct CMS_OtherCertificateFormat_st;

c_typedef struct CMS_OtherCertificateFormat_st CMS_OtherCertificateFormat;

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

c_fwd struct CMS_ReceiptsFrom_st;

c_typedef struct CMS_ReceiptsFrom_st CMS_ReceiptsFrom;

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

c_struct CMS_SignerInfo_st {
  int32_t version;
  CMS_SignerIdentifier * sid;
  X509_ALGOR * digestAlgorithm;
  struct stack_st_X509_ATTRIBUTE * signedAttrs;
  X509_ALGOR * signatureAlgorithm;
  ASN1_OCTET_STRING * signature;
  struct stack_st_X509_ATTRIBUTE * unsignedAttrs;
  X509 * signer;
  EVP_PKEY * pkey;
  EVP_MD_CTX * mctx;
  EVP_PKEY_CTX * pctx;
  const CMS_CTX * cms_ctx;
  int omit_signing_time;
  int verify_result;
  int cert_verified;
  int attr_verified;
  int content_verified;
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

c_struct CMS_RevocationInfoChoice_st {
  int type;
  union {
    X509_CRL * crl;
    CMS_OtherRevocationInfoFormat * other;
  } d;
};

c_struct CMS_OtherRevocationInfoFormat_st {
  ASN1_OBJECT * otherRevInfoFormat;
  ASN1_TYPE * otherRevInfo;
};

c_struct CMS_CertificateChoices {
  int type;
  union {
    X509 * certificate;
    ASN1_STRING * extendedCertificate;
    ASN1_STRING * v1AttrCert;
    ASN1_STRING * v2AttrCert;
    CMS_OtherCertificateFormat * other;
  } d;
};

c_struct CMS_OtherCertificateFormat_st {
  ASN1_OBJECT * otherCertFormat;
  ASN1_TYPE * otherCert;
};

c_struct CMS_IssuerAndSerialNumber_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_struct CMS_OtherKeyAttribute_st {
  ASN1_OBJECT * keyAttrId;
  ASN1_TYPE * keyAttr;
};

c_struct CMS_ReceiptRequest_st {
  ASN1_OCTET_STRING * signedContentIdentifier;
  CMS_ReceiptsFrom * receiptsFrom;
  struct stack_st_GENERAL_NAMES * receiptsTo;
};

c_struct CMS_ReceiptsFrom_st {
  int type;
  union {
    int32_t allOrFirstTier;
    struct stack_st_GENERAL_NAMES * receiptList;
  } d;
};

c_struct CMS_Receipt_st {
  int32_t version;
  const ASN1_OBJECT * contentType;
  ASN1_OCTET_STRING * signedContentIdentifier;
  ASN1_OCTET_STRING * originatorSignatureValue;
};

c_proto extern const ASN1_ITEM * CMS_SignerInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_EncryptedContentInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_IssuerAndSerialNumber_it(void);

c_proto extern const ASN1_ITEM * CMS_RecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_PasswordRecipientInfo_it(void);

c_proto int ossl_cms_stream(CMS_ContentInfo * cms);

c_proto extern const ASN1_ITEM * CMS_CertificateChoices_it(void);

c_proto extern const ASN1_ITEM * CMS_DigestedData_it(void);

c_proto extern const ASN1_ITEM * CMS_EncryptedData_it(void);

c_proto extern const ASN1_ITEM * CMS_AuthEnvelopedData_it(void);

c_proto extern const ASN1_ITEM * CMS_KEKRecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_KEMRecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_KeyAgreeRecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_KeyTransRecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_OriginatorPublicKey_it(void);

c_proto extern const ASN1_ITEM * CMS_OtherKeyAttribute_it(void);

c_proto extern const ASN1_ITEM * CMS_OtherRecipientInfo_it(void);

c_proto extern const ASN1_ITEM * CMS_RecipientEncryptedKey_it(void);

c_proto extern const ASN1_ITEM * CMS_RecipientKeyIdentifier_it(void);

c_proto extern const ASN1_ITEM * CMS_RevocationInfoChoice_it(void);

c_proto extern const ASN1_ITEM * CMS_SignedData_it(void);

c_proto extern const ASN1_ITEM * CMS_CompressedData_it(void);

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

c_global static const ASN1_TEMPLATE CMS_IssuerAndSerialNumber_seq_tt[2] = { { (0), (0), __builtin_offsetof(CMS_IssuerAndSerialNumber, issuer), "issuer", (X509_NAME_it) }, { (0), (0), __builtin_offsetof(CMS_IssuerAndSerialNumber, serialNumber), "serialNumber", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * CMS_IssuerAndSerialNumber_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_IssuerAndSerialNumber_seq_tt, (sizeof((CMS_IssuerAndSerialNumber_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_IssuerAndSerialNumber)), "CMS_IssuerAndSerialNumber" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_OtherCertificateFormat_seq_tt[2] = { { (0), (0), __builtin_offsetof(CMS_OtherCertificateFormat, otherCertFormat), "otherCertFormat", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(CMS_OtherCertificateFormat, otherCert), "otherCert", (ASN1_ANY_it) } };

c_fn static const ASN1_ITEM * CMS_OtherCertificateFormat_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_OtherCertificateFormat_seq_tt, (sizeof((CMS_OtherCertificateFormat_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_OtherCertificateFormat)), "CMS_OtherCertificateFormat" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_CertificateChoices_ch_tt[5] = { { (0), (0), __builtin_offsetof(CMS_CertificateChoices, d.certificate), "d.certificate", (X509_it) }, { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(CMS_CertificateChoices, d.extendedCertificate), "d.extendedCertificate", (ASN1_SEQUENCE_it) }, { (((1 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(CMS_CertificateChoices, d.v1AttrCert), "d.v1AttrCert", (ASN1_SEQUENCE_it) }, { (((1 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(CMS_CertificateChoices, d.v2AttrCert), "d.v2AttrCert", (ASN1_SEQUENCE_it) }, { (((1 << 3) | (2 << 6)) | (0)), (3), __builtin_offsetof(CMS_CertificateChoices, d.other), "d.other", (CMS_OtherCertificateFormat_it) } };

c_fn const ASN1_ITEM * CMS_CertificateChoices_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(CMS_CertificateChoices, type), CMS_CertificateChoices_ch_tt, (sizeof((CMS_CertificateChoices_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_CertificateChoices)), "CMS_CertificateChoices" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_SignerIdentifier_ch_tt[2] = { { (0), (0), __builtin_offsetof(CMS_SignerIdentifier, d.issuerAndSerialNumber), "d.issuerAndSerialNumber", (CMS_IssuerAndSerialNumber_it) }, { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(CMS_SignerIdentifier, d.subjectKeyIdentifier), "d.subjectKeyIdentifier", (ASN1_OCTET_STRING_it) } };

c_fn static const ASN1_ITEM * CMS_SignerIdentifier_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(CMS_SignerIdentifier, type), CMS_SignerIdentifier_ch_tt, (sizeof((CMS_SignerIdentifier_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_SignerIdentifier)), "CMS_SignerIdentifier" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_EncapsulatedContentInfo_seq_tt[2] = { { (0), (0), __builtin_offsetof(CMS_EncapsulatedContentInfo, eContentType), "eContentType", (ASN1_OBJECT_it) }, { (((2 << 3) | (2 << 6)) | ((1) | (1 << 11))), (0), __builtin_offsetof(CMS_EncapsulatedContentInfo, eContent), "eContent", (ASN1_OCTET_STRING_NDEF_it) } };

c_fn static const ASN1_ITEM * CMS_EncapsulatedContentInfo_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_EncapsulatedContentInfo_seq_tt, (sizeof((CMS_EncapsulatedContentInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_EncapsulatedContentInfo)), "CMS_EncapsulatedContentInfo" };
  return &local_it;
}

c_fn static int cms_si_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 3) {
    CMS_SignerInfo * si = (CMS_SignerInfo *)*pval;
    EVP_PKEY_free(si->pkey);
    X509_free(si->signer);
    EVP_MD_CTX_free(si->mctx);
    EVP_PKEY_CTX_free(si->pctx);
  }
  return 1;
}

c_global static const ASN1_AUX CMS_SignerInfo_aux = { ((void *)0), 0, 0, 0, cms_si_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE CMS_SignerInfo_seq_tt[7] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_SignerInfo, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(CMS_SignerInfo, sid), "sid", (CMS_SignerIdentifier_it) }, { (0), (0), __builtin_offsetof(CMS_SignerInfo, digestAlgorithm), "digestAlgorithm", (X509_ALGOR_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (0), __builtin_offsetof(CMS_SignerInfo, signedAttrs), "signedAttrs", (X509_ATTRIBUTE_it) }, { (0), (0), __builtin_offsetof(CMS_SignerInfo, signatureAlgorithm), "signatureAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_SignerInfo, signature), "signature", (ASN1_OCTET_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (1), __builtin_offsetof(CMS_SignerInfo, unsignedAttrs), "unsignedAttrs", (X509_ATTRIBUTE_it) } };

c_fn const ASN1_ITEM * CMS_SignerInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_SignerInfo_seq_tt, (sizeof((CMS_SignerInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &CMS_SignerInfo_aux, (sizeof(CMS_SignerInfo)), "CMS_SignerInfo" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_OtherRevocationInfoFormat_seq_tt[2] = { { (0), (0), __builtin_offsetof(CMS_OtherRevocationInfoFormat, otherRevInfoFormat), "otherRevInfoFormat", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(CMS_OtherRevocationInfoFormat, otherRevInfo), "otherRevInfo", (ASN1_ANY_it) } };

c_fn static const ASN1_ITEM * CMS_OtherRevocationInfoFormat_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_OtherRevocationInfoFormat_seq_tt, (sizeof((CMS_OtherRevocationInfoFormat_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_OtherRevocationInfoFormat)), "CMS_OtherRevocationInfoFormat" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_RevocationInfoChoice_ch_tt[2] = { { (0), (0), __builtin_offsetof(CMS_RevocationInfoChoice, d.crl), "d.crl", (X509_CRL_it) }, { (((1 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(CMS_RevocationInfoChoice, d.other), "d.other", (CMS_OtherRevocationInfoFormat_it) } };

c_fn const ASN1_ITEM * CMS_RevocationInfoChoice_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(CMS_RevocationInfoChoice, type), CMS_RevocationInfoChoice_ch_tt, (sizeof((CMS_RevocationInfoChoice_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_RevocationInfoChoice)), "CMS_RevocationInfoChoice" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_SignedData_seq_tt[6] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_SignedData, version), "version", (INT32_it) }, { ((1 << 1)), (0), __builtin_offsetof(CMS_SignedData, digestAlgorithms), "digestAlgorithms", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_SignedData, encapContentInfo), "encapContentInfo", (CMS_EncapsulatedContentInfo_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (0), __builtin_offsetof(CMS_SignedData, certificates), "certificates", (CMS_CertificateChoices_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (1), __builtin_offsetof(CMS_SignedData, crls), "crls", (CMS_RevocationInfoChoice_it) }, { ((1 << 1)), (0), __builtin_offsetof(CMS_SignedData, signerInfos), "signerInfos", (CMS_SignerInfo_it) } };

c_fn const ASN1_ITEM * CMS_SignedData_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_SignedData_seq_tt, (sizeof((CMS_SignedData_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_SignedData)), "CMS_SignedData" };
  return &local_it;
}

c_fn CMS_SignedData * CMS_SignedData_new(void) {
  return (CMS_SignedData *)ASN1_item_new((CMS_SignedData_it()));
}

c_fn void CMS_SignedData_free(CMS_SignedData * a) {
  ASN1_item_free((ASN1_VALUE *)a, (CMS_SignedData_it()));
}

c_global static const ASN1_TEMPLATE CMS_OriginatorInfo_seq_tt[2] = { { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (0), __builtin_offsetof(CMS_OriginatorInfo, certificates), "certificates", (CMS_CertificateChoices_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (1), __builtin_offsetof(CMS_OriginatorInfo, crls), "crls", (CMS_RevocationInfoChoice_it) } };

c_fn static const ASN1_ITEM * CMS_OriginatorInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_OriginatorInfo_seq_tt, (sizeof((CMS_OriginatorInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_OriginatorInfo)), "CMS_OriginatorInfo" };
  return &local_it;
}

c_fn static int cms_ec_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  CMS_EncryptedContentInfo * ec = (CMS_EncryptedContentInfo *)*pval;
  if (operation == 3)
    CRYPTO_clear_free(ec->key, ec->keylen, "crypto/cms/cms_asn1.c", 90);
  return 1;
}

c_global static const ASN1_AUX CMS_EncryptedContentInfo_aux = { ((void *)0), 0, 0, 0, cms_ec_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE CMS_EncryptedContentInfo_seq_tt[3] = { { (0), (0), __builtin_offsetof(CMS_EncryptedContentInfo, contentType), "contentType", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(CMS_EncryptedContentInfo, contentEncryptionAlgorithm), "contentEncryptionAlgorithm", (X509_ALGOR_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(CMS_EncryptedContentInfo, encryptedContent), "encryptedContent", (ASN1_OCTET_STRING_NDEF_it) } };

c_fn const ASN1_ITEM * CMS_EncryptedContentInfo_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_EncryptedContentInfo_seq_tt, (sizeof((CMS_EncryptedContentInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &CMS_EncryptedContentInfo_aux, (sizeof(CMS_EncryptedContentInfo)), "CMS_EncryptedContentInfo" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_KeyTransRecipientInfo_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_KeyTransRecipientInfo, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(CMS_KeyTransRecipientInfo, rid), "rid", (CMS_SignerIdentifier_it) }, { (0), (0), __builtin_offsetof(CMS_KeyTransRecipientInfo, keyEncryptionAlgorithm), "keyEncryptionAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_KeyTransRecipientInfo, encryptedKey), "encryptedKey", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * CMS_KeyTransRecipientInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_KeyTransRecipientInfo_seq_tt, (sizeof((CMS_KeyTransRecipientInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_KeyTransRecipientInfo)), "CMS_KeyTransRecipientInfo" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_OtherKeyAttribute_seq_tt[2] = { { (0), (0), __builtin_offsetof(CMS_OtherKeyAttribute, keyAttrId), "keyAttrId", (ASN1_OBJECT_it) }, { ((1)), (0), __builtin_offsetof(CMS_OtherKeyAttribute, keyAttr), "keyAttr", (ASN1_ANY_it) } };

c_fn const ASN1_ITEM * CMS_OtherKeyAttribute_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_OtherKeyAttribute_seq_tt, (sizeof((CMS_OtherKeyAttribute_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_OtherKeyAttribute)), "CMS_OtherKeyAttribute" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_RecipientKeyIdentifier_seq_tt[3] = { { (0), (0), __builtin_offsetof(CMS_RecipientKeyIdentifier, subjectKeyIdentifier), "subjectKeyIdentifier", (ASN1_OCTET_STRING_it) }, { ((1)), (0), __builtin_offsetof(CMS_RecipientKeyIdentifier, date), "date", (ASN1_GENERALIZEDTIME_it) }, { ((1)), (0), __builtin_offsetof(CMS_RecipientKeyIdentifier, other), "other", (CMS_OtherKeyAttribute_it) } };

c_fn const ASN1_ITEM * CMS_RecipientKeyIdentifier_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_RecipientKeyIdentifier_seq_tt, (sizeof((CMS_RecipientKeyIdentifier_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_RecipientKeyIdentifier)), "CMS_RecipientKeyIdentifier" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_KeyAgreeRecipientIdentifier_ch_tt[2] = { { (0), (0), __builtin_offsetof(CMS_KeyAgreeRecipientIdentifier, d.issuerAndSerialNumber), "d.issuerAndSerialNumber", (CMS_IssuerAndSerialNumber_it) }, { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(CMS_KeyAgreeRecipientIdentifier, d.rKeyId), "d.rKeyId", (CMS_RecipientKeyIdentifier_it) } };

c_fn static const ASN1_ITEM * CMS_KeyAgreeRecipientIdentifier_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(CMS_KeyAgreeRecipientIdentifier, type), CMS_KeyAgreeRecipientIdentifier_ch_tt, (sizeof((CMS_KeyAgreeRecipientIdentifier_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_KeyAgreeRecipientIdentifier)), "CMS_KeyAgreeRecipientIdentifier" };
  return &local_it;
}

c_fn static int cms_rek_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  CMS_RecipientEncryptedKey * rek = (CMS_RecipientEncryptedKey *)*pval;
  if (operation == 3) {
    EVP_PKEY_free(rek->pkey);
  }
  return 1;
}

c_global static const ASN1_AUX CMS_RecipientEncryptedKey_aux = { ((void *)0), 0, 0, 0, cms_rek_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE CMS_RecipientEncryptedKey_seq_tt[2] = { { (0), (0), __builtin_offsetof(CMS_RecipientEncryptedKey, rid), "rid", (CMS_KeyAgreeRecipientIdentifier_it) }, { (0), (0), __builtin_offsetof(CMS_RecipientEncryptedKey, encryptedKey), "encryptedKey", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * CMS_RecipientEncryptedKey_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_RecipientEncryptedKey_seq_tt, (sizeof((CMS_RecipientEncryptedKey_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &CMS_RecipientEncryptedKey_aux, (sizeof(CMS_RecipientEncryptedKey)), "CMS_RecipientEncryptedKey" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_OriginatorPublicKey_seq_tt[2] = { { (0), (0), __builtin_offsetof(CMS_OriginatorPublicKey, algorithm), "algorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_OriginatorPublicKey, publicKey), "publicKey", (ASN1_BIT_STRING_it) } };

c_fn const ASN1_ITEM * CMS_OriginatorPublicKey_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_OriginatorPublicKey_seq_tt, (sizeof((CMS_OriginatorPublicKey_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_OriginatorPublicKey)), "CMS_OriginatorPublicKey" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_OriginatorIdentifierOrKey_ch_tt[3] = { { (0), (0), __builtin_offsetof(CMS_OriginatorIdentifierOrKey, d.issuerAndSerialNumber), "d.issuerAndSerialNumber", (CMS_IssuerAndSerialNumber_it) }, { (((1 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(CMS_OriginatorIdentifierOrKey, d.subjectKeyIdentifier), "d.subjectKeyIdentifier", (ASN1_OCTET_STRING_it) }, { (((1 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(CMS_OriginatorIdentifierOrKey, d.originatorKey), "d.originatorKey", (CMS_OriginatorPublicKey_it) } };

c_fn static const ASN1_ITEM * CMS_OriginatorIdentifierOrKey_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(CMS_OriginatorIdentifierOrKey, type), CMS_OriginatorIdentifierOrKey_ch_tt, (sizeof((CMS_OriginatorIdentifierOrKey_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_OriginatorIdentifierOrKey)), "CMS_OriginatorIdentifierOrKey" };
  return &local_it;
}

c_fn static int cms_kari_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  CMS_KeyAgreeRecipientInfo * kari = (CMS_KeyAgreeRecipientInfo *)*pval;
  if (operation == 1) {
    kari->ctx = EVP_CIPHER_CTX_new();
    if (kari->ctx == ((void *)0))
      return 0;
    EVP_CIPHER_CTX_set_flags(kari->ctx, 1);
    kari->pctx = ((void *)0);
  } else
    if (operation == 3) {
      EVP_PKEY_CTX_free(kari->pctx);
      EVP_CIPHER_CTX_free(kari->ctx);
    }
  return 1;
}

c_global static const ASN1_AUX CMS_KeyAgreeRecipientInfo_aux = { ((void *)0), 0, 0, 0, cms_kari_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE CMS_KeyAgreeRecipientInfo_seq_tt[5] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_KeyAgreeRecipientInfo, version), "version", (INT32_it) }, { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(CMS_KeyAgreeRecipientInfo, originator), "originator", (CMS_OriginatorIdentifierOrKey_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(CMS_KeyAgreeRecipientInfo, ukm), "ukm", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(CMS_KeyAgreeRecipientInfo, keyEncryptionAlgorithm), "keyEncryptionAlgorithm", (X509_ALGOR_it) }, { ((2 << 1)), (0), __builtin_offsetof(CMS_KeyAgreeRecipientInfo, recipientEncryptedKeys), "recipientEncryptedKeys", (CMS_RecipientEncryptedKey_it) } };

c_fn const ASN1_ITEM * CMS_KeyAgreeRecipientInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_KeyAgreeRecipientInfo_seq_tt, (sizeof((CMS_KeyAgreeRecipientInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &CMS_KeyAgreeRecipientInfo_aux, (sizeof(CMS_KeyAgreeRecipientInfo)), "CMS_KeyAgreeRecipientInfo" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_KEKIdentifier_seq_tt[3] = { { (0), (0), __builtin_offsetof(CMS_KEKIdentifier, keyIdentifier), "keyIdentifier", (ASN1_OCTET_STRING_it) }, { ((1)), (0), __builtin_offsetof(CMS_KEKIdentifier, date), "date", (ASN1_GENERALIZEDTIME_it) }, { ((1)), (0), __builtin_offsetof(CMS_KEKIdentifier, other), "other", (CMS_OtherKeyAttribute_it) } };

c_fn static const ASN1_ITEM * CMS_KEKIdentifier_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_KEKIdentifier_seq_tt, (sizeof((CMS_KEKIdentifier_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_KEKIdentifier)), "CMS_KEKIdentifier" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_KEKRecipientInfo_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_KEKRecipientInfo, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(CMS_KEKRecipientInfo, kekid), "kekid", (CMS_KEKIdentifier_it) }, { (0), (0), __builtin_offsetof(CMS_KEKRecipientInfo, keyEncryptionAlgorithm), "keyEncryptionAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_KEKRecipientInfo, encryptedKey), "encryptedKey", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * CMS_KEKRecipientInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_KEKRecipientInfo_seq_tt, (sizeof((CMS_KEKRecipientInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_KEKRecipientInfo)), "CMS_KEKRecipientInfo" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_PasswordRecipientInfo_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_PasswordRecipientInfo, version), "version", (INT32_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(CMS_PasswordRecipientInfo, keyDerivationAlgorithm), "keyDerivationAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_PasswordRecipientInfo, keyEncryptionAlgorithm), "keyEncryptionAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_PasswordRecipientInfo, encryptedKey), "encryptedKey", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * CMS_PasswordRecipientInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_PasswordRecipientInfo_seq_tt, (sizeof((CMS_PasswordRecipientInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_PasswordRecipientInfo)), "CMS_PasswordRecipientInfo" };
  return &local_it;
}

c_fn static int cms_kemri_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  CMS_KEMRecipientInfo * kemri = (CMS_KEMRecipientInfo *)*pval;
  if (operation == 1) {
    kemri->ctx = EVP_CIPHER_CTX_new();
    if (kemri->ctx == ((void *)0))
      return 0;
    EVP_CIPHER_CTX_set_flags(kemri->ctx, 1);
    kemri->pctx = ((void *)0);
  } else
    if (operation == 3) {
      EVP_PKEY_CTX_free(kemri->pctx);
      EVP_CIPHER_CTX_free(kemri->ctx);
      ASN1_OCTET_STRING_free(kemri->ukm);
    }
  return 1;
}

c_global static const ASN1_AUX CMS_KEMRecipientInfo_aux = { ((void *)0), 0, 0, 0, cms_kemri_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE CMS_KEMRecipientInfo_seq_tt[9] = {
  { ((1 << 12)), (0), __builtin_offsetof(CMS_KEMRecipientInfo, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(CMS_KEMRecipientInfo, rid), "rid", (CMS_SignerIdentifier_it) }, { (0), (0), __builtin_offsetof(CMS_KEMRecipientInfo, kem), "kem", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_KEMRecipientInfo, kemct), "kemct", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(CMS_KEMRecipientInfo, kdf), "kdf", (X509_ALGOR_it) }, { ((1 << 12)), (0), __builtin_offsetof(CMS_KEMRecipientInfo, kekLength), "kekLength", (INT32_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(CMS_KEMRecipientInfo, ukm), "ukm", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(CMS_KEMRecipientInfo, wrap), "wrap", (X509_ALGOR_it) },
  { (0), (0), __builtin_offsetof(CMS_KEMRecipientInfo, encryptedKey), "encryptedKey", (ASN1_OCTET_STRING_it) }
};

c_fn const ASN1_ITEM * CMS_KEMRecipientInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_KEMRecipientInfo_seq_tt, (sizeof((CMS_KEMRecipientInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &CMS_KEMRecipientInfo_aux, (sizeof(CMS_KEMRecipientInfo)), "CMS_KEMRecipientInfo" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE ori_def_tt = { (0), (0), __builtin_offsetof(CMS_OtherRecipientInfo, d.other), "d.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE CMS_OtherRecipientInfo_adbtbl[1] = { { 1500, { (0), (0), __builtin_offsetof(CMS_OtherRecipientInfo, d.kemri), "d.kemri", (CMS_KEMRecipientInfo_it) } } };

c_fn static const ASN1_ITEM * CMS_OtherRecipientInfo_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(CMS_OtherRecipientInfo, oriType), 0, CMS_OtherRecipientInfo_adbtbl, (sizeof((CMS_OtherRecipientInfo_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &ori_def_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_proto void dummy_function(void);

c_proto extern CMS_OtherRecipientInfo * CMS_OtherRecipientInfo_new(void);

c_proto extern void CMS_OtherRecipientInfo_free(CMS_OtherRecipientInfo * a);

c_proto extern CMS_OtherRecipientInfo * d2i_CMS_OtherRecipientInfo(CMS_OtherRecipientInfo * * a, const unsigned char * * in, long len);

c_proto extern int i2d_CMS_OtherRecipientInfo(const CMS_OtherRecipientInfo * a, unsigned char * * out);

c_global static const ASN1_TEMPLATE CMS_OtherRecipientInfo_seq_tt[2] = { { (0), (0), __builtin_offsetof(CMS_OtherRecipientInfo, oriType), "oriType", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "CMS_OtherRecipientInfo", CMS_OtherRecipientInfo_adb } };

c_fn const ASN1_ITEM * CMS_OtherRecipientInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_OtherRecipientInfo_seq_tt, (sizeof((CMS_OtherRecipientInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_OtherRecipientInfo)), "CMS_OtherRecipientInfo" };
  return &local_it;
}

c_fn CMS_OtherRecipientInfo * d2i_CMS_OtherRecipientInfo(CMS_OtherRecipientInfo * * a, const unsigned char * * in, long len) {
  return (CMS_OtherRecipientInfo *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (CMS_OtherRecipientInfo_it()));
}

c_fn int i2d_CMS_OtherRecipientInfo(const CMS_OtherRecipientInfo * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (CMS_OtherRecipientInfo_it()));
}

c_fn CMS_OtherRecipientInfo * CMS_OtherRecipientInfo_new(void) {
  return (CMS_OtherRecipientInfo *)ASN1_item_new((CMS_OtherRecipientInfo_it()));
}

c_fn void CMS_OtherRecipientInfo_free(CMS_OtherRecipientInfo * a) {
  ASN1_item_free((ASN1_VALUE *)a, (CMS_OtherRecipientInfo_it()));
}

c_fn static int cms_ri_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  if (operation == 2) {
    CMS_RecipientInfo * ri = (CMS_RecipientInfo *)*pval;
    if (ri->type == 0) {
      CMS_KeyTransRecipientInfo * ktri = ri->d.ktri;
      EVP_PKEY_free(ktri->pkey);
      X509_free(ktri->recip);
      EVP_PKEY_CTX_free(ktri->pctx);
    } else
      if (ri->type == 2) {
        CMS_KEKRecipientInfo * kekri = ri->d.kekri;
        CRYPTO_clear_free(kekri->key, kekri->keylen, "crypto/cms/cms_asn1.c", 247);
      } else
        if (ri->type == 3) {
          CMS_PasswordRecipientInfo * pwri = ri->d.pwri;
          CRYPTO_clear_free(pwri->pass, pwri->passlen, "crypto/cms/cms_asn1.c", 250);
        }
  } else
    if (operation == 5) {
      CMS_RecipientInfo * ri = (CMS_RecipientInfo *)*pval;
      ri->type = ri->encoded_type;
      if (ri->type == 4) {
        int nid;
        nid = OBJ_obj2nid(ri->d.ori->oriType);
        if (nid == 1500)
          ri->type = 5;
      }
    } else
      if (operation == 1) {
        CMS_RecipientInfo * ri = (CMS_RecipientInfo *)*pval;
        ri->type = ri->encoded_type;
      }
  return 1;
}

c_global static const ASN1_AUX CMS_RecipientInfo_aux = { ((void *)0), 0, 0, 0, cms_ri_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE CMS_RecipientInfo_ch_tt[5] = { { (0), (0), __builtin_offsetof(CMS_RecipientInfo, d.ktri), "d.ktri", (CMS_KeyTransRecipientInfo_it) }, { (((1 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(CMS_RecipientInfo, d.kari), "d.kari", (CMS_KeyAgreeRecipientInfo_it) }, { (((1 << 3) | (2 << 6)) | (0)), (2), __builtin_offsetof(CMS_RecipientInfo, d.kekri), "d.kekri", (CMS_KEKRecipientInfo_it) }, { (((1 << 3) | (2 << 6)) | (0)), (3), __builtin_offsetof(CMS_RecipientInfo, d.pwri), "d.pwri", (CMS_PasswordRecipientInfo_it) }, { (((1 << 3) | (2 << 6)) | (0)), (4), __builtin_offsetof(CMS_RecipientInfo, d.ori), "d.ori", (CMS_OtherRecipientInfo_it) } };

c_fn const ASN1_ITEM * CMS_RecipientInfo_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(CMS_RecipientInfo, encoded_type), CMS_RecipientInfo_ch_tt, (sizeof((CMS_RecipientInfo_ch_tt))) / (sizeof(ASN1_TEMPLATE)), &CMS_RecipientInfo_aux, (sizeof(CMS_RecipientInfo)), "CMS_RecipientInfo" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_EnvelopedData_seq_tt[5] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_EnvelopedData, version), "version", (INT32_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(CMS_EnvelopedData, originatorInfo), "originatorInfo", (CMS_OriginatorInfo_it) }, { ((1 << 1)), (0), __builtin_offsetof(CMS_EnvelopedData, recipientInfos), "recipientInfos", (CMS_RecipientInfo_it) }, { (0), (0), __builtin_offsetof(CMS_EnvelopedData, encryptedContentInfo), "encryptedContentInfo", (CMS_EncryptedContentInfo_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (1), __builtin_offsetof(CMS_EnvelopedData, unprotectedAttrs), "unprotectedAttrs", (X509_ATTRIBUTE_it) } };

c_fn const ASN1_ITEM * CMS_EnvelopedData_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_EnvelopedData_seq_tt, (sizeof((CMS_EnvelopedData_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_EnvelopedData)), "CMS_EnvelopedData" };
  return &local_it;
}

c_fn CMS_EnvelopedData * CMS_EnvelopedData_dup(const CMS_EnvelopedData * x) {
  return ASN1_item_dup((CMS_EnvelopedData_it()), x);
}

c_global static const ASN1_TEMPLATE CMS_DigestedData_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_DigestedData, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(CMS_DigestedData, digestAlgorithm), "digestAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_DigestedData, encapContentInfo), "encapContentInfo", (CMS_EncapsulatedContentInfo_it) }, { (0), (0), __builtin_offsetof(CMS_DigestedData, digest), "digest", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * CMS_DigestedData_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_DigestedData_seq_tt, (sizeof((CMS_DigestedData_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_DigestedData)), "CMS_DigestedData" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_EncryptedData_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_EncryptedData, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(CMS_EncryptedData, encryptedContentInfo), "encryptedContentInfo", (CMS_EncryptedContentInfo_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (1), __builtin_offsetof(CMS_EncryptedData, unprotectedAttrs), "unprotectedAttrs", (X509_ATTRIBUTE_it) } };

c_fn const ASN1_ITEM * CMS_EncryptedData_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_EncryptedData_seq_tt, (sizeof((CMS_EncryptedData_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_EncryptedData)), "CMS_EncryptedData" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_AuthEnvelopedData_seq_tt[7] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_AuthEnvelopedData, version), "version", (INT32_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(CMS_AuthEnvelopedData, originatorInfo), "originatorInfo", (CMS_OriginatorInfo_it) }, { ((1 << 1)), (0), __builtin_offsetof(CMS_AuthEnvelopedData, recipientInfos), "recipientInfos", (CMS_RecipientInfo_it) }, { (0), (0), __builtin_offsetof(CMS_AuthEnvelopedData, authEncryptedContentInfo), "authEncryptedContentInfo", (CMS_EncryptedContentInfo_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (1), __builtin_offsetof(CMS_AuthEnvelopedData, authAttrs), "authAttrs", (X509_ATTRIBUTE_it) }, { (0), (0), __builtin_offsetof(CMS_AuthEnvelopedData, mac), "mac", (ASN1_OCTET_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (2), __builtin_offsetof(CMS_AuthEnvelopedData, unauthAttrs), "unauthAttrs", (X509_ATTRIBUTE_it) } };

c_fn const ASN1_ITEM * CMS_AuthEnvelopedData_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_AuthEnvelopedData_seq_tt, (sizeof((CMS_AuthEnvelopedData_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_AuthEnvelopedData)), "CMS_AuthEnvelopedData" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_AuthenticatedData_seq_tt[9] = {
  { ((1 << 12)), (0), __builtin_offsetof(CMS_AuthenticatedData, version), "version", (INT32_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(CMS_AuthenticatedData, originatorInfo), "originatorInfo", (CMS_OriginatorInfo_it) }, { ((1 << 1)), (0), __builtin_offsetof(CMS_AuthenticatedData, recipientInfos), "recipientInfos", (CMS_RecipientInfo_it) }, { (0), (0), __builtin_offsetof(CMS_AuthenticatedData, macAlgorithm), "macAlgorithm", (X509_ALGOR_it) }, { (((1 << 3) | (2 << 6)) | (0)), (1), __builtin_offsetof(CMS_AuthenticatedData, digestAlgorithm), "digestAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_AuthenticatedData, encapContentInfo), "encapContentInfo", (CMS_EncapsulatedContentInfo_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (2), __builtin_offsetof(CMS_AuthenticatedData, authAttrs), "authAttrs", (X509_ATTRIBUTE_it) }, { (0), (0), __builtin_offsetof(CMS_AuthenticatedData, mac), "mac", (ASN1_OCTET_STRING_it) },
  { (((1 << 3) | (2 << 6)) | ((1 << 1) | (1))), (3), __builtin_offsetof(CMS_AuthenticatedData, unauthAttrs), "unauthAttrs", (X509_ATTRIBUTE_it) }
};

c_fn static const ASN1_ITEM * CMS_AuthenticatedData_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_AuthenticatedData_seq_tt, (sizeof((CMS_AuthenticatedData_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_AuthenticatedData)), "CMS_AuthenticatedData" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_CompressedData_seq_tt[3] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_CompressedData, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(CMS_CompressedData, compressionAlgorithm), "compressionAlgorithm", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(CMS_CompressedData, encapContentInfo), "encapContentInfo", (CMS_EncapsulatedContentInfo_it) } };

c_fn const ASN1_ITEM * CMS_CompressedData_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_CompressedData_seq_tt, (sizeof((CMS_CompressedData_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_CompressedData)), "CMS_CompressedData" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE cms_default_tt = { (((2 << 3) | (2 << 6)) | (0)), (0), __builtin_offsetof(CMS_ContentInfo, d.other), "d.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE CMS_ContentInfo_adbtbl[8] = { { 21, { (((2 << 3) | (2 << 6)) | ((1 << 11))), (0), __builtin_offsetof(CMS_ContentInfo, d.data), "d.data", (ASN1_OCTET_STRING_NDEF_it) } }, { 22, { (((2 << 3) | (2 << 6)) | ((1 << 11))), (0), __builtin_offsetof(CMS_ContentInfo, d.signedData), "d.signedData", (CMS_SignedData_it) } }, { 23, { (((2 << 3) | (2 << 6)) | ((1 << 11))), (0), __builtin_offsetof(CMS_ContentInfo, d.envelopedData), "d.envelopedData", (CMS_EnvelopedData_it) } }, { 25, { (((2 << 3) | (2 << 6)) | ((1 << 11))), (0), __builtin_offsetof(CMS_ContentInfo, d.digestedData), "d.digestedData", (CMS_DigestedData_it) } }, { 26, { (((2 << 3) | (2 << 6)) | ((1 << 11))), (0), __builtin_offsetof(CMS_ContentInfo, d.encryptedData), "d.encryptedData", (CMS_EncryptedData_it) } }, { 1059, { (((2 << 3) | (2 << 6)) | ((1 << 11))), (0), __builtin_offsetof(CMS_ContentInfo, d.authEnvelopedData), "d.authEnvelopedData", (CMS_AuthEnvelopedData_it) } }, { 205, { (((2 << 3) | (2 << 6)) | ((1 << 11))), (0), __builtin_offsetof(CMS_ContentInfo, d.authenticatedData), "d.authenticatedData", (CMS_AuthenticatedData_it) } }, { 786, { (((2 << 3) | (2 << 6)) | ((1 << 11))), (0), __builtin_offsetof(CMS_ContentInfo, d.compressedData), "d.compressedData", (CMS_CompressedData_it) } } };

c_fn static const ASN1_ITEM * CMS_ContentInfo_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(CMS_ContentInfo, contentType), 0, CMS_ContentInfo_adbtbl, (sizeof((CMS_ContentInfo_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &cms_default_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_fn static int cms_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  ASN1_STREAM_ARG * sarg = exarg;
  CMS_ContentInfo * cms = ((void *)0);
  if (pval)
    cms = (CMS_ContentInfo *)*pval;
  else
    return 1;
  switch (operation) {
  case 10:
    if (ossl_cms_stream(cms) <= 0)
      return 0;
  case 12:
    sarg->ndef_bio = CMS_dataInit(cms, sarg->out);
  if (!sarg->ndef_bio)
    return 0;
  break;
  case 11:
  case 13:
    if (CMS_dataFinal(cms, sarg->ndef_bio) <= 0)
      return 0;
  break;
  case 18:
    {
      ASN1_STRING * * content = exarg;
      ASN1_OCTET_STRING * * pos = CMS_get0_content(cms);
      *content = pos == ((void *)0) ? ((void *)0) : *pos;
    }
  break;
  case 3:
    CRYPTO_free(cms->ctx.propq, "crypto/cms/cms_asn1.c", 384);
  break;
  }
  return 1;
}

c_global static const ASN1_AUX CMS_ContentInfo_aux = { ((void *)0), 0, 0, 0, cms_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE CMS_ContentInfo_seq_tt[2] = { { (0), (0), __builtin_offsetof(CMS_ContentInfo, contentType), "contentType", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "CMS_ContentInfo", CMS_ContentInfo_adb } };

c_fn const ASN1_ITEM * CMS_ContentInfo_it(void) {
  static const ASN1_ITEM local_it = { 6, 16, CMS_ContentInfo_seq_tt, (sizeof((CMS_ContentInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), &CMS_ContentInfo_aux, (sizeof(CMS_ContentInfo)), "CMS_ContentInfo" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_Attributes_Sign_item_tt = { ((3 << 1)), (0), 0, "CMS_ATTRIBUTES", (X509_ATTRIBUTE_it) };

c_fn const ASN1_ITEM * CMS_Attributes_Sign_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &CMS_Attributes_Sign_item_tt, 0, ((void *)0), 0, "CMS_Attributes_Sign" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_Attributes_Verify_item_tt = { ((2 << 1) | (1 << 3) | (0 << 6)), (17), 0, "CMS_ATTRIBUTES", (X509_ATTRIBUTE_it) };

c_fn const ASN1_ITEM * CMS_Attributes_Verify_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &CMS_Attributes_Verify_item_tt, 0, ((void *)0), 0, "CMS_Attributes_Verify" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_ReceiptsFrom_ch_tt[2] = { { (((1 << 3) | (2 << 6)) | ((1 << 12))), (0), __builtin_offsetof(CMS_ReceiptsFrom, d.allOrFirstTier), "d.allOrFirstTier", (INT32_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1))), (1), __builtin_offsetof(CMS_ReceiptsFrom, d.receiptList), "d.receiptList", (GENERAL_NAMES_it) } };

c_fn static const ASN1_ITEM * CMS_ReceiptsFrom_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(CMS_ReceiptsFrom, type), CMS_ReceiptsFrom_ch_tt, (sizeof((CMS_ReceiptsFrom_ch_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_ReceiptsFrom)), "CMS_ReceiptsFrom" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_ReceiptRequest_seq_tt[3] = { { (0), (0), __builtin_offsetof(CMS_ReceiptRequest, signedContentIdentifier), "signedContentIdentifier", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(CMS_ReceiptRequest, receiptsFrom), "receiptsFrom", (CMS_ReceiptsFrom_it) }, { ((2 << 1)), (0), __builtin_offsetof(CMS_ReceiptRequest, receiptsTo), "receiptsTo", (GENERAL_NAMES_it) } };

c_fn const ASN1_ITEM * CMS_ReceiptRequest_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_ReceiptRequest_seq_tt, (sizeof((CMS_ReceiptRequest_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_ReceiptRequest)), "CMS_ReceiptRequest" };
  return &local_it;
}

c_global static const ASN1_TEMPLATE CMS_Receipt_seq_tt[4] = { { ((1 << 12)), (0), __builtin_offsetof(CMS_Receipt, version), "version", (INT32_it) }, { (0), (0), __builtin_offsetof(CMS_Receipt, contentType), "contentType", (ASN1_OBJECT_it) }, { (0), (0), __builtin_offsetof(CMS_Receipt, signedContentIdentifier), "signedContentIdentifier", (ASN1_OCTET_STRING_it) }, { (0), (0), __builtin_offsetof(CMS_Receipt, originatorSignatureValue), "originatorSignatureValue", (ASN1_OCTET_STRING_it) } };

c_fn const ASN1_ITEM * CMS_Receipt_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_Receipt_seq_tt, (sizeof((CMS_Receipt_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_Receipt)), "CMS_Receipt" };
  return &local_it;
}

c_typedef struct {
  X509_ALGOR * keyInfo;
  ASN1_OCTET_STRING * entityUInfo;
  ASN1_OCTET_STRING * suppPubInfo;
} CMS_SharedInfo;

c_global static const ASN1_TEMPLATE CMS_SharedInfo_seq_tt[3] = { { (0), (0), __builtin_offsetof(CMS_SharedInfo, keyInfo), "keyInfo", (X509_ALGOR_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(CMS_SharedInfo, entityUInfo), "entityUInfo", (ASN1_OCTET_STRING_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(CMS_SharedInfo, suppPubInfo), "suppPubInfo", (ASN1_OCTET_STRING_it) } };

c_fn static const ASN1_ITEM * CMS_SharedInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_SharedInfo_seq_tt, (sizeof((CMS_SharedInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_SharedInfo)), "CMS_SharedInfo" };
  return &local_it;
}

c_union c2lean_anon_1 {
  CMS_SharedInfo * pecsi;
  ASN1_VALUE * a;
};

c_fn int CMS_SharedInfo_encode(unsigned char * * pder, X509_ALGOR * kekalg, ASN1_OCTET_STRING * ukm, int keylen) {
  union c2lean_anon_1 intsi = { .pecsi = ((void *)0) };
  ASN1_OCTET_STRING oklen;
  unsigned char kl[4];
  CMS_SharedInfo ecsi;
  uint32_t klen;
  if (keylen < 0 || (unsigned int)keylen > (4294967295U >> 3))
    return 0;
  klen = (uint32_t)keylen << 3;
  kl[0] = (klen >> 24) & 255;
  kl[1] = (klen >> 16) & 255;
  kl[2] = (klen >> 8) & 255;
  kl[3] = klen & 255;
  oklen.length = 4;
  oklen.data = kl;
  oklen.type = 4;
  oklen.flags = 0;
  ecsi.keyInfo = kekalg;
  ecsi.entityUInfo = ukm;
  ecsi.suppPubInfo = &oklen;
  intsi.pecsi = &ecsi;
  return ASN1_item_i2d(intsi.a, pder, (CMS_SharedInfo_it()));
}

c_typedef struct {
  X509_ALGOR * wrap;
  uint32_t kekLength;
  ASN1_OCTET_STRING * ukm;
} CMS_CMSORIforKEMOtherInfo;

c_global static const ASN1_TEMPLATE CMS_CMSORIforKEMOtherInfo_seq_tt[3] = { { (0), (0), __builtin_offsetof(CMS_CMSORIforKEMOtherInfo, wrap), "wrap", (X509_ALGOR_it) }, { ((1 << 12)), (0), __builtin_offsetof(CMS_CMSORIforKEMOtherInfo, kekLength), "kekLength", (INT32_it) }, { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(CMS_CMSORIforKEMOtherInfo, ukm), "ukm", (ASN1_OCTET_STRING_it) } };

c_fn static const ASN1_ITEM * CMS_CMSORIforKEMOtherInfo_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, CMS_CMSORIforKEMOtherInfo_seq_tt, (sizeof((CMS_CMSORIforKEMOtherInfo_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(CMS_CMSORIforKEMOtherInfo)), "CMS_CMSORIforKEMOtherInfo" };
  return &local_it;
}

c_fn int CMS_CMSORIforKEMOtherInfo_encode(unsigned char * * pder, X509_ALGOR * wrap, ASN1_OCTET_STRING * ukm, int keylen) {
  CMS_CMSORIforKEMOtherInfo kem_otherinfo;
  kem_otherinfo.wrap = wrap;
  kem_otherinfo.kekLength = keylen;
  kem_otherinfo.ukm = ukm;
  return ASN1_item_i2d((ASN1_VALUE *)&kem_otherinfo, pder, (CMS_CMSORIforKEMOtherInfo_it()));
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsAsn1
