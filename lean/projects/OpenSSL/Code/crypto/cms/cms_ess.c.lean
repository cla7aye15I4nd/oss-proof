import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsEss

open C99

c_tu_begin sourceTU "crypto/cms/cms_ess.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_typedef struct asn1_string_st ASN1_TIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_typedef int ASN1_NULL;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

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

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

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

c_fwd struct stack_st_ASN1_OBJECT;

c_proto int ASN1_STRING_cmp(const ASN1_STRING * a, const ASN1_STRING * b);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto void * ASN1_item_unpack(const ASN1_STRING * oct, const ASN1_ITEM * it);

c_proto ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_OCTET_STRING * * oct);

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

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_fwd struct stack_st_X509;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_struct X509_val_st {
  ASN1_TIME * notBefore;
  ASN1_TIME * notAfter;
};

c_typedef struct X509_val_st X509_VAL;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_GENERAL_NAMES;

c_typedef void (*sk_GENERAL_NAMES_freefunc)(GENERAL_NAMES *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAMES_sk_type(struct stack_st_GENERAL_NAMES * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_GENERAL_NAMES_freefunc_type(sk_GENERAL_NAMES_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct stack_st_DIST_POINT;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_fwd struct stack_st_POLICYINFO;

c_fwd struct stack_st_GENERAL_SUBTREE;

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_fwd struct stack_st_ASIdOrRange;

c_typedef struct stack_st_ASIdOrRange ASIdOrRanges;

c_struct ASIdentifierChoice_st {
  int type;
  union {
    ASN1_NULL * inherit;
    ASIdOrRanges * asIdsOrRanges;
  } u;
};

c_typedef struct ASIdentifierChoice_st ASIdentifierChoice;

c_struct ASIdentifiers_st {
  ASIdentifierChoice * asnum;
  ASIdentifierChoice * rdi;
};

c_fwd struct stack_st_IPAddressFamily;

c_fwd struct CMS_EnvelopedData_st;

c_typedef struct CMS_EnvelopedData_st CMS_EnvelopedData;

c_fwd struct CMS_ContentInfo_st;

c_typedef struct CMS_ContentInfo_st CMS_ContentInfo;

c_fwd struct CMS_SignerInfo_st;

c_typedef struct CMS_SignerInfo_st CMS_SignerInfo;

c_fwd struct CMS_SignedData_st;

c_typedef struct CMS_SignedData_st CMS_SignedData;

c_fwd struct CMS_ReceiptRequest_st;

c_typedef struct CMS_ReceiptRequest_st CMS_ReceiptRequest;

c_fwd struct CMS_Receipt_st;

c_typedef struct CMS_Receipt_st CMS_Receipt;

c_fwd struct stack_st_CMS_SignerInfo;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CMS_SignerInfo_sk_type(const struct stack_st_CMS_SignerInfo * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd struct stack_st_CMS_RecipientInfo;

c_fwd struct stack_st_CMS_RevocationInfoChoice;

c_proto extern CMS_ReceiptRequest * CMS_ReceiptRequest_new(void);

c_proto extern void CMS_ReceiptRequest_free(CMS_ReceiptRequest * a);

c_proto extern int i2d_CMS_ReceiptRequest(const CMS_ReceiptRequest * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * CMS_ReceiptRequest_it(void);

c_proto ASN1_OCTET_STRING * * CMS_get0_content(CMS_ContentInfo * cms);

c_proto const ASN1_OBJECT * CMS_get0_eContentType(CMS_ContentInfo * cms);

c_proto struct stack_st_CMS_SignerInfo * CMS_get0_SignerInfos(CMS_ContentInfo * cms);

c_proto int CMS_signed_add1_attr_by_NID(CMS_SignerInfo * si, int nid, int type, const void * bytes, int len);

c_proto const void * CMS_signed_get0_data_by_OBJ(const CMS_SignerInfo * si, const ASN1_OBJECT * oid, int lastpos, int type);

c_proto int CMS_get1_ReceiptRequest(CMS_SignerInfo * si, CMS_ReceiptRequest * * prr);

c_proto CMS_ReceiptRequest * CMS_ReceiptRequest_create0_ex(unsigned char * id, int idlen, int allorfirst, struct stack_st_GENERAL_NAMES * receiptList, struct stack_st_GENERAL_NAMES * receiptsTo, OSSL_LIB_CTX * libctx);

c_fwd struct ESS_signing_cert;

c_typedef struct ESS_signing_cert ESS_SIGNING_CERT;

c_fwd struct stack_st_ESS_CERT_ID;

c_fwd struct ESS_signing_cert_v2_st;

c_typedef struct ESS_signing_cert_v2_st ESS_SIGNING_CERT_V2;

c_fwd struct stack_st_ESS_CERT_ID_V2;

c_proto extern void ESS_SIGNING_CERT_free(ESS_SIGNING_CERT * a);

c_proto extern const ASN1_ITEM * ESS_SIGNING_CERT_it(void);

c_proto extern void ESS_SIGNING_CERT_V2_free(ESS_SIGNING_CERT_V2 * a);

c_proto extern const ASN1_ITEM * ESS_SIGNING_CERT_V2_it(void);

c_proto int OSSL_ESS_check_signing_certs_ex(const ESS_SIGNING_CERT * ss, const ESS_SIGNING_CERT_V2 * ssv2, const struct stack_st_X509 * chain, OSSL_LIB_CTX * libctx, const char * propq, int require_signing_cert);

c_struct ESS_signing_cert {
  struct stack_st_ESS_CERT_ID * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

c_struct ESS_signing_cert_v2_st {
  struct stack_st_ESS_CERT_ID_V2 * cert_ids;
  struct stack_st_POLICYINFO * policy_info;
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct x509_cert_aux_st {
  struct stack_st_ASN1_OBJECT * trust;
  struct stack_st_ASN1_OBJECT * reject;
  ASN1_UTF8STRING * alias;
  ASN1_OCTET_STRING * keyid;
  struct stack_st_X509_ALGOR * other;
};

c_struct x509_cinf_st {
  ASN1_INTEGER * version;
  ASN1_INTEGER serialNumber;
  X509_ALGOR signature;
  X509_NAME * issuer;
  X509_VAL validity;
  X509_NAME * subject;
  X509_PUBKEY * key;
  ASN1_BIT_STRING * issuerUID;
  ASN1_BIT_STRING * subjectUID;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct x509_st {
  X509_CINF cert_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  long ex_pathlen;
  long ex_pcpathlen;
  uint32_t ex_flags;
  uint32_t ex_kusage;
  uint32_t ex_xkusage;
  uint32_t ex_nscert;
  ASN1_OCTET_STRING * skid;
  AUTHORITY_KEYID * akid;
  X509_POLICY_CACHE * policy_cache;
  struct stack_st_DIST_POINT * crldp;
  struct stack_st_GENERAL_NAME * altname;
  NAME_CONSTRAINTS * nc;
  struct stack_st_IPAddressFamily * rfc3779_addr;
  struct ASIdentifiers_st * rfc3779_asid;
  unsigned char fingerprint[8];
  X509_CERT_AUX * aux;
  CRYPTO_RWLOCK * lock;
  volatile int ex_cached;
  ASN1_OCTET_STRING * distinguishing_id;
};

c_proto int ossl_asn1_item_digest_ex(const ASN1_ITEM * it, const EVP_MD * type, void * data, unsigned char * md, unsigned int * len, OSSL_LIB_CTX * libctx, const char * propq);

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

c_proto extern const ASN1_ITEM * CMS_Attributes_Verify_it(void);

c_proto OSSL_LIB_CTX * ossl_cms_ctx_get0_libctx(const CMS_CTX * ctx);

c_proto const char * ossl_cms_ctx_get0_propq(const CMS_CTX * ctx);

c_proto extern const ASN1_ITEM * CMS_Receipt_it(void);

c_fn CMS_ReceiptRequest * d2i_CMS_ReceiptRequest(CMS_ReceiptRequest * * a, const unsigned char * * in, long len) {
  return (CMS_ReceiptRequest *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (CMS_ReceiptRequest_it()));
}

c_fn int i2d_CMS_ReceiptRequest(const CMS_ReceiptRequest * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (CMS_ReceiptRequest_it()));
}

c_fn CMS_ReceiptRequest * CMS_ReceiptRequest_new(void) {
  return (CMS_ReceiptRequest *)ASN1_item_new((CMS_ReceiptRequest_it()));
}

c_fn void CMS_ReceiptRequest_free(CMS_ReceiptRequest * a) {
  ASN1_item_free((ASN1_VALUE *)a, (CMS_ReceiptRequest_it()));
}

c_fn int CMS_get1_ReceiptRequest(CMS_SignerInfo * si, CMS_ReceiptRequest * * prr) {
  const ASN1_STRING * str;
  CMS_ReceiptRequest * rr;
  ASN1_OBJECT * obj = OBJ_nid2obj(212);
  if (prr != ((void *)0))
    *prr = ((void *)0);
  str = CMS_signed_get0_data_by_OBJ(si, obj, -3, 16);
  if (str == ((void *)0))
    return 0;
  rr = ASN1_item_unpack(str, (CMS_ReceiptRequest_it()));
  if (rr == ((void *)0))
    return -1;
  if (prr != ((void *)0))
    *prr = rr;
  else
    CMS_ReceiptRequest_free(rr);
  return 1;
}

c_fn static int ossl_cms_signerinfo_get_signing_cert(const CMS_SignerInfo * si, ESS_SIGNING_CERT * * psc) {
  const ASN1_STRING * str;
  ESS_SIGNING_CERT * sc;
  ASN1_OBJECT * obj = OBJ_nid2obj(223);
  if (psc != ((void *)0))
    *psc = ((void *)0);
  str = CMS_signed_get0_data_by_OBJ(si, obj, -3, 16);
  if (str == ((void *)0))
    return 0;
  sc = ASN1_item_unpack(str, (ESS_SIGNING_CERT_it()));
  if (sc == ((void *)0))
    return -1;
  if (psc != ((void *)0))
    *psc = sc;
  else
    ESS_SIGNING_CERT_free(sc);
  return 1;
}

c_fn static int ossl_cms_signerinfo_get_signing_cert_v2(const CMS_SignerInfo * si, ESS_SIGNING_CERT_V2 * * psc) {
  const ASN1_STRING * str;
  ESS_SIGNING_CERT_V2 * sc;
  ASN1_OBJECT * obj = OBJ_nid2obj(1086);
  if (psc != ((void *)0))
    *psc = ((void *)0);
  str = CMS_signed_get0_data_by_OBJ(si, obj, -3, 16);
  if (str == ((void *)0))
    return 0;
  sc = ASN1_item_unpack(str, (ESS_SIGNING_CERT_V2_it()));
  if (sc == ((void *)0))
    return -1;
  if (psc != ((void *)0))
    *psc = sc;
  else
    ESS_SIGNING_CERT_V2_free(sc);
  return 1;
}

c_fn int ossl_cms_check_signing_certs(const CMS_SignerInfo * si, const struct stack_st_X509 * chain) {
  ESS_SIGNING_CERT * ss = ((void *)0);
  ESS_SIGNING_CERT_V2 * ssv2 = ((void *)0);
  int ret = ossl_cms_signerinfo_get_signing_cert(si, &ss) >= 0 && ossl_cms_signerinfo_get_signing_cert_v2(si, &ssv2) >= 0 && OSSL_ESS_check_signing_certs_ex(ss, ssv2, chain, ossl_cms_ctx_get0_libctx(si->cms_ctx), ossl_cms_ctx_get0_propq(si->cms_ctx), 1) > 0;
  ESS_SIGNING_CERT_free(ss);
  ESS_SIGNING_CERT_V2_free(ssv2);
  return ret;
}

c_fn CMS_ReceiptRequest * CMS_ReceiptRequest_create0_ex(unsigned char * id, int idlen, int allorfirst, struct stack_st_GENERAL_NAMES * receiptList, struct stack_st_GENERAL_NAMES * receiptsTo, OSSL_LIB_CTX * libctx) {
  CMS_ReceiptRequest * rr;
  rr = CMS_ReceiptRequest_new();
  if (rr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 128, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (id)
    ASN1_STRING_set0(rr->signedContentIdentifier, id, idlen);
  else {
    if (!ossl_asn1_string_set1_data(rr->signedContentIdentifier, ((void *)0), 32)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 135, __func__), ERR_set_error)((46), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (RAND_bytes_ex(libctx, rr->signedContentIdentifier->data, 32, 0) <= 0)
      goto err;
  }
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAMES_sk_type(rr->receiptsTo), ossl_check_GENERAL_NAMES_freefunc_type(GENERAL_NAMES_free));
  rr->receiptsTo = receiptsTo;
  if (receiptList != ((void *)0)) {
    rr->receiptsFrom->type = 1;
    rr->receiptsFrom->d.receiptList = receiptList;
  } else {
    rr->receiptsFrom->type = 0;
    rr->receiptsFrom->d.allOrFirstTier = allorfirst;
  }
  return rr;
  err:
  CMS_ReceiptRequest_free(rr);
  return ((void *)0);
}

c_fn CMS_ReceiptRequest * CMS_ReceiptRequest_create0(unsigned char * id, int idlen, int allorfirst, struct stack_st_GENERAL_NAMES * receiptList, struct stack_st_GENERAL_NAMES * receiptsTo) {
  return CMS_ReceiptRequest_create0_ex(id, idlen, allorfirst, receiptList, receiptsTo, ((void *)0));
}

c_fn int CMS_add1_ReceiptRequest(CMS_SignerInfo * si, CMS_ReceiptRequest * rr) {
  unsigned char * rrder = ((void *)0);
  int rrderlen;
  int r = 0;
  rrderlen = i2d_CMS_ReceiptRequest(rr, &rrder);
  if (rrderlen < 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 177, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!CMS_signed_add1_attr_by_NID(si, 212, 16, rrder, rrderlen)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 183, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    goto err;
  }
  r = 1;
  err:
  CRYPTO_free(rrder, "crypto/cms/cms_ess.c", 190);
  return r;
}

c_fn void CMS_ReceiptRequest_get0_values(CMS_ReceiptRequest * rr, ASN1_STRING * * pcid, int * pallorfirst, struct stack_st_GENERAL_NAMES * * plist, struct stack_st_GENERAL_NAMES * * prto) {
  if (pcid != ((void *)0))
    *pcid = rr->signedContentIdentifier;
  if (rr->receiptsFrom->type == 0) {
    if (pallorfirst != ((void *)0))
      *pallorfirst = (int)rr->receiptsFrom->d.allOrFirstTier;
    if (plist != ((void *)0))
      *plist = ((void *)0);
  } else {
    if (pallorfirst != ((void *)0))
      *pallorfirst = -1;
    if (plist != ((void *)0))
      *plist = rr->receiptsFrom->d.receiptList;
  }
  if (prto != ((void *)0))
    *prto = rr->receiptsTo;
}

c_fn static int cms_msgSigDigest(CMS_SignerInfo * si, unsigned char * dig, unsigned int * diglen) {
  const EVP_MD * md = EVP_get_digestbyname(OBJ_nid2sn(OBJ_obj2nid(si->digestAlgorithm->algorithm)));
  if (md == ((void *)0))
    return 0;
  if (!ossl_asn1_item_digest_ex((CMS_Attributes_Verify_it()), md, si->signedAttrs, dig, diglen, ossl_cms_ctx_get0_libctx(si->cms_ctx), ossl_cms_ctx_get0_propq(si->cms_ctx)))
    return 0;
  return 1;
}

c_fn int ossl_cms_msgSigDigest_add1(CMS_SignerInfo * dest, CMS_SignerInfo * src) {
  unsigned char dig[64];
  unsigned int diglen;
  if (!cms_msgSigDigest(src, dig, &diglen)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 243, __func__), ERR_set_error)((46), (172), ((void *)0));
    return 0;
  }
  if (!CMS_signed_add1_attr_by_NID(dest, 216, 4, dig, diglen)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 248, __func__), ERR_set_error)((46), ((46 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ossl_cms_Receipt_verify(CMS_ContentInfo * cms, CMS_ContentInfo * req_cms) {
  int r = 0;
  int i;
  CMS_ReceiptRequest * rr = ((void *)0);
  CMS_Receipt * rct = ((void *)0);
  struct stack_st_CMS_SignerInfo * sis;
  struct stack_st_CMS_SignerInfo * osis;
  CMS_SignerInfo * si;
  CMS_SignerInfo * osi = ((void *)0);
  const ASN1_OCTET_STRING * msig;
  ASN1_OCTET_STRING * * pcont;
  const ASN1_OBJECT * octype;
  unsigned char dig[64];
  unsigned int diglen;
  osis = CMS_get0_SignerInfos(req_cms);
  sis = CMS_get0_SignerInfos(cms);
  if (!osis || !sis)
    goto err;
  if (OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(sis)) != 1) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 276, __func__), ERR_set_error)((46), (164), ((void *)0));
    goto err;
  }
  if (OBJ_obj2nid(CMS_get0_eContentType(cms)) != 204) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 282, __func__), ERR_set_error)((46), (165), ((void *)0));
    goto err;
  }
  pcont = CMS_get0_content(cms);
  if (pcont == ((void *)0) || *pcont == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 289, __func__), ERR_set_error)((46), (127), ((void *)0));
    goto err;
  }
  rct = ASN1_item_unpack(*pcont, (CMS_Receipt_it()));
  if (!rct) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 296, __func__), ERR_set_error)((46), (169), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(osis)); i++) {
    osi = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(osis), (i)));
    if (!ASN1_STRING_cmp(osi->signature, rct->originatorSignatureValue))
      break;
  }
  if (i == OPENSSL_sk_num(ossl_check_const_CMS_SignerInfo_sk_type(osis))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 309, __func__), ERR_set_error)((46), (166), ((void *)0));
    goto err;
  }
  si = ((CMS_SignerInfo *)OPENSSL_sk_value(ossl_check_const_CMS_SignerInfo_sk_type(sis), (0)));
  msig = CMS_signed_get0_data_by_OBJ(si, OBJ_nid2obj(216), -3, 4);
  if (!msig) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 322, __func__), ERR_set_error)((46), (167), ((void *)0));
    goto err;
  }
  if (!cms_msgSigDigest(osi, dig, &diglen)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 327, __func__), ERR_set_error)((46), (172), ((void *)0));
    goto err;
  }
  if (diglen != (unsigned int)msig->length) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 332, __func__), ERR_set_error)((46), (163), ((void *)0));
    goto err;
  }
  if (memcmp(dig, msig->data, diglen)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 337, __func__), ERR_set_error)((46), (162), ((void *)0));
    goto err;
  }
  octype = CMS_signed_get0_data_by_OBJ(osi, OBJ_nid2obj(50), -3, 6);
  if (!octype) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 347, __func__), ERR_set_error)((46), (173), ((void *)0));
    goto err;
  }
  if (OBJ_cmp(octype, rct->contentType)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 354, __func__), ERR_set_error)((46), (171), ((void *)0));
    goto err;
  }
  if (CMS_get1_ReceiptRequest(osi, &rr) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 361, __func__), ERR_set_error)((46), (168), ((void *)0));
    goto err;
  }
  if (ASN1_STRING_cmp(rr->signedContentIdentifier, rct->signedContentIdentifier)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 367, __func__), ERR_set_error)((46), (170), ((void *)0));
    goto err;
  }
  r = 1;
  err:
  CMS_ReceiptRequest_free(rr);
  ASN1_item_free(((void *)(1 ? rct : (CMS_Receipt *)0)), (CMS_Receipt_it()));
  return r;
}

c_fn ASN1_OCTET_STRING * ossl_cms_encode_Receipt(CMS_SignerInfo * si) {
  CMS_Receipt rct;
  CMS_ReceiptRequest * rr = ((void *)0);
  const ASN1_OBJECT * ctype;
  ASN1_OCTET_STRING * os = ((void *)0);
  if (CMS_get1_ReceiptRequest(si, &rr) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 396, __func__), ERR_set_error)((46), (168), ((void *)0));
    goto err;
  }
  ctype = CMS_signed_get0_data_by_OBJ(si, OBJ_nid2obj(50), -3, 6);
  if (!ctype) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ess.c", 406, __func__), ERR_set_error)((46), (173), ((void *)0));
    goto err;
  }
  rct.version = 1;
  rct.contentType = ctype;
  rct.signedContentIdentifier = rr->signedContentIdentifier;
  rct.originatorSignatureValue = si->signature;
  os = ASN1_item_pack(&rct, (CMS_Receipt_it()), ((void *)0));
  err:
  CMS_ReceiptRequest_free(rr);
  return os;
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsEss
