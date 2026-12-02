import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.OcspLib

open C99

c_tu_begin sourceTU "crypto/ocsp/ocsp_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_fwd struct stack_st_ASN1_OBJECT;

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto int ASN1_STRING_copy(ASN1_STRING * dst, const ASN1_STRING * str);

c_proto int ASN1_INTEGER_cmp(const ASN1_INTEGER * x, const ASN1_INTEGER * y);

c_proto int ASN1_OCTET_STRING_cmp(const ASN1_OCTET_STRING * a, const ASN1_OCTET_STRING * b);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto const EVP_MD * EVP_sha1(void);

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

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto int X509_NAME_digest(const X509_NAME * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto const ASN1_BIT_STRING * X509_get0_pubkey_bitstr(const X509 * x);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_DIST_POINT;

c_struct AUTHORITY_KEYID_st {
  ASN1_OCTET_STRING * keyid;
  GENERAL_NAMES * issuer;
  ASN1_INTEGER * serial;
};

c_fwd struct stack_st_GENERAL_SUBTREE;

c_struct NAME_CONSTRAINTS_st {
  struct stack_st_GENERAL_SUBTREE * permittedSubtrees;
  struct stack_st_GENERAL_SUBTREE * excludedSubtrees;
};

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

c_fwd struct ocsp_cert_id_st;

c_typedef struct ocsp_cert_id_st OCSP_CERTID;

c_proto OCSP_CERTID * OCSP_cert_id_new(const EVP_MD * dgst, const X509_NAME * issuerName, const ASN1_BIT_STRING * issuerKey, const ASN1_INTEGER * serialNumber);

c_proto int OCSP_id_issuer_cmp(const OCSP_CERTID * a, const OCSP_CERTID * b);

c_proto extern OCSP_CERTID * OCSP_CERTID_new(void);

c_proto extern void OCSP_CERTID_free(OCSP_CERTID * a);

c_proto extern const ASN1_ITEM * OCSP_CERTID_it(void);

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

c_struct ocsp_cert_id_st {
  X509_ALGOR hashAlgorithm;
  ASN1_OCTET_STRING issuerNameHash;
  ASN1_OCTET_STRING issuerKeyHash;
  ASN1_INTEGER serialNumber;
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

c_fn OCSP_CERTID * OCSP_cert_to_id(const EVP_MD * dgst, const X509 * subject, const X509 * issuer) {
  const X509_NAME * iname;
  const ASN1_INTEGER * serial;
  const ASN1_BIT_STRING * ikey;
  if (!dgst)
    dgst = EVP_sha1();
  if (subject) {
    iname = X509_get_issuer_name(subject);
    serial = X509_get0_serialNumber(subject);
  } else {
    iname = X509_get_subject_name(issuer);
    serial = ((void *)0);
  }
  ikey = X509_get0_pubkey_bitstr(issuer);
  return OCSP_cert_id_new(dgst, iname, ikey, serial);
}

c_fn OCSP_CERTID * OCSP_cert_id_new(const EVP_MD * dgst, const X509_NAME * issuerName, const ASN1_BIT_STRING * issuerKey, const ASN1_INTEGER * serialNumber) {
  int nid;
  unsigned int i;
  X509_ALGOR * alg;
  OCSP_CERTID * cid = ((void *)0);
  unsigned char md[64];
  if ((cid = OCSP_CERTID_new()) == ((void *)0))
    goto err;
  alg = &cid->hashAlgorithm;
  ASN1_OBJECT_free(alg->algorithm);
  if ((nid = EVP_MD_get_type(dgst)) == 0) {
    (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_lib.c", 59, __func__), ERR_set_error)((39), (120), ((void *)0));
    goto err;
  }
  if ((alg->algorithm = OBJ_nid2obj(nid)) == ((void *)0))
    goto err;
  if ((alg->parameter = ASN1_TYPE_new()) == ((void *)0))
    goto err;
  alg->parameter->type = 5;
  if (!X509_NAME_digest(issuerName, dgst, md, &i))
    goto digerr;
  if (!(ASN1_OCTET_STRING_set(&cid->issuerNameHash, md, i)))
    goto err;
  if (!EVP_Digest(issuerKey->data, issuerKey->length, md, &i, dgst, ((void *)0)))
    goto err;
  if (!(ASN1_OCTET_STRING_set(&cid->issuerKeyHash, md, i)))
    goto err;
  if (serialNumber) {
    if (ASN1_STRING_copy(&cid->serialNumber, serialNumber) == 0)
      goto err;
  }
  return cid;
  digerr:
  (ERR_new(), ERR_set_debug("crypto/ocsp/ocsp_lib.c", 86, __func__), ERR_set_error)((39), (102), ((void *)0));
  err:
  OCSP_CERTID_free(cid);
  return ((void *)0);
}

c_fn int OCSP_id_issuer_cmp(const OCSP_CERTID * a, const OCSP_CERTID * b) {
  int ret;
  ret = OBJ_cmp(a->hashAlgorithm.algorithm, b->hashAlgorithm.algorithm);
  if (ret)
    return ret;
  ret = ASN1_OCTET_STRING_cmp(&a->issuerNameHash, &b->issuerNameHash);
  if (ret)
    return ret;
  return ASN1_OCTET_STRING_cmp(&a->issuerKeyHash, &b->issuerKeyHash);
}

c_fn int OCSP_id_cmp(const OCSP_CERTID * a, const OCSP_CERTID * b) {
  int ret;
  ret = OCSP_id_issuer_cmp(a, b);
  if (ret)
    return ret;
  return ASN1_INTEGER_cmp(&a->serialNumber, &b->serialNumber);
}

c_fn OCSP_CERTID * OCSP_CERTID_dup(const OCSP_CERTID * x) {
  return ASN1_item_dup((OCSP_CERTID_it()), x);
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.OcspLib
