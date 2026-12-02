import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsAtt

open C99

c_tu_begin sourceTU "crypto/cms/cms_att.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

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

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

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

c_fwd struct stack_st_ASN1_OBJECT;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto int X509at_get_attr_count(const struct stack_st_X509_ATTRIBUTE * x);

c_proto int X509at_get_attr_by_NID(const struct stack_st_X509_ATTRIBUTE * x, int nid, int lastpos);

c_proto int X509at_get_attr_by_OBJ(const struct stack_st_X509_ATTRIBUTE * sk, const ASN1_OBJECT * obj, int lastpos);

c_proto X509_ATTRIBUTE * X509at_get_attr(const struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto X509_ATTRIBUTE * X509at_delete_attr(struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto const void * X509at_get0_data_by_OBJ(const struct stack_st_X509_ATTRIBUTE * x, const ASN1_OBJECT * obj, int lastpos, int type);

c_proto int X509_ATTRIBUTE_count(const X509_ATTRIBUTE * attr);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct CMS_SignerInfo_st;

c_typedef struct CMS_SignerInfo_st CMS_SignerInfo;

c_proto int CMS_signed_get_attr_count(const CMS_SignerInfo * si);

c_proto int CMS_unsigned_get_attr_count(const CMS_SignerInfo * si);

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

c_proto struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, const X509_ATTRIBUTE * attr);

c_proto struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr_by_OBJ(struct stack_st_X509_ATTRIBUTE * * x, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr_by_NID(struct stack_st_X509_ATTRIBUTE * * x, int nid, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * ossl_x509at_add1_attr_by_txt(struct stack_st_X509_ATTRIBUTE * * x, const char * attrname, int type, const unsigned char * bytes, int len);

c_fwd struct CMS_IssuerAndSerialNumber_st;

c_typedef struct CMS_IssuerAndSerialNumber_st CMS_IssuerAndSerialNumber;

c_fwd struct CMS_SignerIdentifier_st;

c_typedef struct CMS_SignerIdentifier_st CMS_SignerIdentifier;

c_fwd struct CMS_CTX_st;

c_typedef struct CMS_CTX_st CMS_CTX;

c_struct CMS_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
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

c_struct CMS_IssuerAndSerialNumber_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_struct c2lean_anon_1 {
  int nid;
  int flags;
};

c_global static const struct c2lean_anon_1 cms_attribute_properties[7] = { { 50, 1 | 32 | 64 | 16 }, { 51, 1 | 32 | 64 | 16 }, { 52, 1 | 32 | 64 }, { 53, 2 }, { 223, 1 | 32 | 64 }, { 1086, 1 | 32 | 64 }, { 212, 1 | 32 | 64 } };

c_fn int CMS_signed_get_attr_count(const CMS_SignerInfo * si) {
  return X509at_get_attr_count(si->signedAttrs);
}

c_fn int CMS_signed_get_attr_by_NID(const CMS_SignerInfo * si, int nid, int lastpos) {
  return X509at_get_attr_by_NID(si->signedAttrs, nid, lastpos);
}

c_fn int CMS_signed_get_attr_by_OBJ(const CMS_SignerInfo * si, const ASN1_OBJECT * obj, int lastpos) {
  return X509at_get_attr_by_OBJ(si->signedAttrs, obj, lastpos);
}

c_fn X509_ATTRIBUTE * CMS_signed_get_attr(const CMS_SignerInfo * si, int loc) {
  return X509at_get_attr(si->signedAttrs, loc);
}

c_fn X509_ATTRIBUTE * CMS_signed_delete_attr(CMS_SignerInfo * si, int loc) {
  return X509at_delete_attr(si->signedAttrs, loc);
}

c_fn int CMS_signed_add1_attr(CMS_SignerInfo * si, X509_ATTRIBUTE * attr) {
  if (ossl_x509at_add1_attr(&si->signedAttrs, attr))
    return 1;
  return 0;
}

c_fn int CMS_signed_add1_attr_by_OBJ(CMS_SignerInfo * si, const ASN1_OBJECT * obj, int type, const void * bytes, int len) {
  if (ossl_x509at_add1_attr_by_OBJ(&si->signedAttrs, obj, type, bytes, len))
    return 1;
  return 0;
}

c_fn int CMS_signed_add1_attr_by_NID(CMS_SignerInfo * si, int nid, int type, const void * bytes, int len) {
  if (ossl_x509at_add1_attr_by_NID(&si->signedAttrs, nid, type, bytes, len))
    return 1;
  return 0;
}

c_fn int CMS_signed_add1_attr_by_txt(CMS_SignerInfo * si, const char * attrname, int type, const void * bytes, int len) {
  if (ossl_x509at_add1_attr_by_txt(&si->signedAttrs, attrname, type, bytes, len))
    return 1;
  return 0;
}

c_fn const void * CMS_signed_get0_data_by_OBJ(const CMS_SignerInfo * si, const ASN1_OBJECT * oid, int lastpos, int type) {
  return X509at_get0_data_by_OBJ(si->signedAttrs, oid, lastpos, type);
}

c_fn int CMS_unsigned_get_attr_count(const CMS_SignerInfo * si) {
  return X509at_get_attr_count(si->unsignedAttrs);
}

c_fn int CMS_unsigned_get_attr_by_NID(const CMS_SignerInfo * si, int nid, int lastpos) {
  return X509at_get_attr_by_NID(si->unsignedAttrs, nid, lastpos);
}

c_fn int CMS_unsigned_get_attr_by_OBJ(const CMS_SignerInfo * si, const ASN1_OBJECT * obj, int lastpos) {
  return X509at_get_attr_by_OBJ(si->unsignedAttrs, obj, lastpos);
}

c_fn X509_ATTRIBUTE * CMS_unsigned_get_attr(const CMS_SignerInfo * si, int loc) {
  return X509at_get_attr(si->unsignedAttrs, loc);
}

c_fn X509_ATTRIBUTE * CMS_unsigned_delete_attr(CMS_SignerInfo * si, int loc) {
  return X509at_delete_attr(si->unsignedAttrs, loc);
}

c_fn int CMS_unsigned_add1_attr(CMS_SignerInfo * si, X509_ATTRIBUTE * attr) {
  if (ossl_x509at_add1_attr(&si->unsignedAttrs, attr))
    return 1;
  return 0;
}

c_fn int CMS_unsigned_add1_attr_by_OBJ(CMS_SignerInfo * si, const ASN1_OBJECT * obj, int type, const void * bytes, int len) {
  if (ossl_x509at_add1_attr_by_OBJ(&si->unsignedAttrs, obj, type, bytes, len))
    return 1;
  return 0;
}

c_fn int CMS_unsigned_add1_attr_by_NID(CMS_SignerInfo * si, int nid, int type, const void * bytes, int len) {
  if (ossl_x509at_add1_attr_by_NID(&si->unsignedAttrs, nid, type, bytes, len))
    return 1;
  return 0;
}

c_fn int CMS_unsigned_add1_attr_by_txt(CMS_SignerInfo * si, const char * attrname, int type, const void * bytes, int len) {
  if (ossl_x509at_add1_attr_by_txt(&si->unsignedAttrs, attrname, type, bytes, len))
    return 1;
  return 0;
}

c_fn const void * CMS_unsigned_get0_data_by_OBJ(CMS_SignerInfo * si, ASN1_OBJECT * oid, int lastpos, int type) {
  return X509at_get0_data_by_OBJ(si->unsignedAttrs, oid, lastpos, type);
}

c_fn static X509_ATTRIBUTE * cms_attrib_get(int nid, const struct stack_st_X509_ATTRIBUTE * attrs, int * lastpos) {
  X509_ATTRIBUTE * at;
  int loc;
  loc = X509at_get_attr_by_NID(attrs, nid, *lastpos);
  if (loc < 0)
    return ((void *)0);
  at = X509at_get_attr(attrs, loc);
  *lastpos = loc;
  return at;
}

c_fn static int cms_check_attribute(int nid, int flags, int type, const struct stack_st_X509_ATTRIBUTE * attrs, int have_attrs) {
  int lastpos = -1;
  X509_ATTRIBUTE * at = cms_attrib_get(nid, attrs, &lastpos);
  if (at != ((void *)0)) {
    int count = X509_ATTRIBUTE_count(at);
    if (((flags & type) == 0) || (((flags & 32) != 0) && cms_attrib_get(nid, attrs, &lastpos) != ((void *)0)) || (((flags & 64) != 0) && count != 1) || count == 0)
      return 0;
  } else {
    if (have_attrs && ((flags & 16) != 0) && (flags & type) != 0)
      return 0;
  }
  return 1;
}

c_fn int ossl_cms_si_check_attributes(const CMS_SignerInfo * si) {
  int i;
  int have_signed_attrs = (CMS_signed_get_attr_count(si) > 0);
  int have_unsigned_attrs = (CMS_unsigned_get_attr_count(si) > 0);
  for (i = 0; i < (int)((sizeof((cms_attribute_properties))) / (sizeof(((cms_attribute_properties)[0])))); ++i) {
    int nid = cms_attribute_properties[i].nid;
    int flags = cms_attribute_properties[i].flags;
    if (!cms_check_attribute(nid, flags, 1, si->signedAttrs, have_signed_attrs) || !cms_check_attribute(nid, flags, 2, si->unsignedAttrs, have_unsigned_attrs)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_att.c", 268, __func__), ERR_set_error)((46), (161), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsAtt
