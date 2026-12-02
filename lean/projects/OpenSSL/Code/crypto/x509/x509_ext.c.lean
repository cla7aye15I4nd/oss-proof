import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Ext

open C99

c_tu_begin sourceTU "crypto/x509/x509_ext.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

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

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_crl_method_st;

c_typedef struct x509_crl_method_st X509_CRL_METHOD;

c_fwd struct x509_revoked_st;

c_typedef struct x509_revoked_st X509_REVOKED;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct ISSUING_DIST_POINT_st;

c_typedef struct ISSUING_DIST_POINT_st ISSUING_DIST_POINT;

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

c_fwd struct stack_st_X509_REVOKED;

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

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_proto int X509v3_get_ext_count(const struct stack_st_X509_EXTENSION * x);

c_proto int X509v3_get_ext_by_NID(const struct stack_st_X509_EXTENSION * x, int nid, int lastpos);

c_proto int X509v3_get_ext_by_OBJ(const struct stack_st_X509_EXTENSION * x, const ASN1_OBJECT * obj, int lastpos);

c_proto int X509v3_get_ext_by_critical(const struct stack_st_X509_EXTENSION * x, int crit, int lastpos);

c_proto const X509_EXTENSION * X509v3_get_ext(const struct stack_st_X509_EXTENSION * x, int loc);

c_proto X509_EXTENSION * X509v3_delete_extension(struct stack_st_X509_EXTENSION * * x, int loc);

c_proto struct stack_st_X509_EXTENSION * X509v3_add_ext(struct stack_st_X509_EXTENSION * * x, const X509_EXTENSION * ex, int loc);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_fwd struct stack_st_GENERAL_NAMES;

c_struct DIST_POINT_NAME_st {
  int type;
  union {
    GENERAL_NAMES * fullname;
    struct stack_st_X509_NAME_ENTRY * relativename;
  } name;
  X509_NAME * dpname;
};

c_typedef struct DIST_POINT_NAME_st DIST_POINT_NAME;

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

c_struct ISSUING_DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  int onlyuser;
  int onlyCA;
  ASN1_BIT_STRING * onlysomereasons;
  int indirectCRL;
  int onlyattr;
};

c_proto void * X509V3_get_d2i(const struct stack_st_X509_EXTENSION * x, int nid, int * crit, int * idx);

c_proto int X509V3_add1_i2d(struct stack_st_X509_EXTENSION * * x, int nid, void * value, int crit, unsigned long flags);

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

c_struct X509_crl_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR sig_alg;
  X509_NAME * issuer;
  ASN1_TIME * lastUpdate;
  ASN1_TIME * nextUpdate;
  struct stack_st_X509_REVOKED * revoked;
  struct stack_st_X509_EXTENSION * extensions;
  ASN1_ENCODING enc;
};

c_struct X509_crl_st {
  X509_CRL_INFO crl;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING signature;
  CRYPTO_REF_COUNT references;
  int flags;
  AUTHORITY_KEYID * akid;
  ISSUING_DIST_POINT * idp;
  int idp_flags;
  int idp_reasons;
  ASN1_INTEGER * crl_number;
  ASN1_INTEGER * base_crl_number;
  struct stack_st_GENERAL_NAMES * issuers;
  unsigned char fingerprint[8];
  const X509_CRL_METHOD * meth;
  void * meth_data;
  CRYPTO_RWLOCK * lock;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct x509_revoked_st {
  ASN1_INTEGER serialNumber;
  ASN1_TIME * revocationDate;
  struct stack_st_X509_EXTENSION * extensions;
  struct stack_st_GENERAL_NAME * issuer;
  int reason;
  int sequence;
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

c_fn int X509_CRL_get_ext_count(const X509_CRL * x) {
  return X509v3_get_ext_count(x->crl.extensions);
}

c_fn int X509_CRL_get_ext_by_NID(const X509_CRL * x, int nid, int lastpos) {
  return X509v3_get_ext_by_NID(x->crl.extensions, nid, lastpos);
}

c_fn int X509_CRL_get_ext_by_OBJ(const X509_CRL * x, const ASN1_OBJECT * obj, int lastpos) {
  return X509v3_get_ext_by_OBJ(x->crl.extensions, obj, lastpos);
}

c_fn int X509_CRL_get_ext_by_critical(const X509_CRL * x, int crit, int lastpos) {
  return X509v3_get_ext_by_critical(x->crl.extensions, crit, lastpos);
}

c_fn const X509_EXTENSION * X509_CRL_get_ext(const X509_CRL * x, int loc) {
  return X509v3_get_ext(x->crl.extensions, loc);
}

c_fn X509_EXTENSION * X509_CRL_delete_ext(X509_CRL * x, int loc) {
  X509_EXTENSION * ret = X509v3_delete_extension(&x->crl.extensions, loc);
  if (ret != ((void *)0))
    x->crl.enc.modified = 1;
  return ret;
}

c_fn void * X509_CRL_get_ext_d2i(const X509_CRL * x, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(x->crl.extensions, nid, crit, idx);
}

c_fn int X509_CRL_add1_ext_i2d(X509_CRL * x, int nid, void * value, int crit, unsigned long flags) {
  x->crl.enc.modified = 1;
  return X509V3_add1_i2d(&x->crl.extensions, nid, value, crit, flags);
}

c_fn int X509_CRL_add_ext(X509_CRL * x, const X509_EXTENSION * ex, int loc) {
  if (X509v3_add_ext(&x->crl.extensions, ex, loc) == ((void *)0))
    return 0;
  x->crl.enc.modified = 1;
  return 1;
}

c_fn int X509_get_ext_count(const X509 * x) {
  return X509v3_get_ext_count(x->cert_info.extensions);
}

c_fn int X509_get_ext_by_NID(const X509 * x, int nid, int lastpos) {
  return X509v3_get_ext_by_NID(x->cert_info.extensions, nid, lastpos);
}

c_fn int X509_get_ext_by_OBJ(const X509 * x, const ASN1_OBJECT * obj, int lastpos) {
  return X509v3_get_ext_by_OBJ(x->cert_info.extensions, obj, lastpos);
}

c_fn int X509_get_ext_by_critical(const X509 * x, int crit, int lastpos) {
  return X509v3_get_ext_by_critical(x->cert_info.extensions, crit, lastpos);
}

c_fn const X509_EXTENSION * X509_get_ext(const X509 * x, int loc) {
  return X509v3_get_ext(x->cert_info.extensions, loc);
}

c_fn X509_EXTENSION * X509_delete_ext(X509 * x, int loc) {
  X509_EXTENSION * ret;
  ret = X509v3_delete_extension(&x->cert_info.extensions, loc);
  if (ret != ((void *)0))
    x->cert_info.enc.modified = 1;
  return ret;
}

c_fn int X509_add_ext(X509 * x, const X509_EXTENSION * ex, int loc) {
  struct stack_st_X509_EXTENSION * * exts = &x->cert_info.extensions;
  if (X509v3_add_ext(exts, ex, loc) == ((void *)0))
    return 0;
  if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(*exts)) == 0) {
    OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(*exts));
    *exts = ((void *)0);
  }
  x->cert_info.enc.modified = 1;
  return 1;
}

c_fn void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(x->cert_info.extensions, nid, crit, idx);
}

c_fn int X509_add1_ext_i2d(X509 * x, int nid, void * value, int crit, unsigned long flags) {
  x->cert_info.enc.modified = 1;
  return X509V3_add1_i2d(&x->cert_info.extensions, nid, value, crit, flags);
}

c_fn int X509_REVOKED_get_ext_count(const X509_REVOKED * x) {
  return X509v3_get_ext_count(x->extensions);
}

c_fn int X509_REVOKED_get_ext_by_NID(const X509_REVOKED * x, int nid, int lastpos) {
  return X509v3_get_ext_by_NID(x->extensions, nid, lastpos);
}

c_fn int X509_REVOKED_get_ext_by_OBJ(const X509_REVOKED * x, const ASN1_OBJECT * obj, int lastpos) {
  return X509v3_get_ext_by_OBJ(x->extensions, obj, lastpos);
}

c_fn int X509_REVOKED_get_ext_by_critical(const X509_REVOKED * x, int crit, int lastpos) {
  return X509v3_get_ext_by_critical(x->extensions, crit, lastpos);
}

c_fn const X509_EXTENSION * X509_REVOKED_get_ext(const X509_REVOKED * x, int loc) {
  return X509v3_get_ext(x->extensions, loc);
}

c_fn X509_EXTENSION * X509_REVOKED_delete_ext(X509_REVOKED * x, int loc) {
  return X509v3_delete_extension(&x->extensions, loc);
}

c_fn int X509_REVOKED_add_ext(X509_REVOKED * x, X509_EXTENSION * ex, int loc) {
  return (X509v3_add_ext(&(x->extensions), ex, loc) != ((void *)0));
}

c_fn void * X509_REVOKED_get_ext_d2i(const X509_REVOKED * x, int nid, int * crit, int * idx) {
  return X509V3_get_d2i(x->extensions, nid, crit, idx);
}

c_fn int X509_REVOKED_add1_ext_i2d(X509_REVOKED * x, int nid, void * value, int crit, unsigned long flags) {
  return X509V3_add1_i2d(&x->extensions, nid, value, crit, flags);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Ext
