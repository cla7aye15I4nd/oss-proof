import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoOcsp.V3Ocsp

open C99

c_tu_begin sourceTU "crypto/ocsp/v3_ocsp.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct x509_crl_method_st;

c_typedef struct x509_crl_method_st X509_CRL_METHOD;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct v3_ext_ctx;

c_typedef struct v3_ext_ctx X509V3_CTX;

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

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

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

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto extern ASN1_NULL * ASN1_NULL_new(void);

c_proto extern const ASN1_ITEM * ASN1_NULL_it(void);

c_proto extern const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void);

c_proto int i2a_ASN1_INTEGER(BIO * bp, const ASN1_INTEGER * a);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int i2a_ASN1_STRING(BIO * bp, const ASN1_STRING * a, int type);

c_proto int ASN1_GENERALIZEDTIME_print(BIO * fp, const ASN1_GENERALIZEDTIME * a);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct stack_st_CONF_VALUE;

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

c_fwd struct stack_st_X509_EXTENSION;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_fwd struct X509_req_info_st;

c_typedef struct X509_req_info_st X509_REQ_INFO;

c_fwd struct X509_req_st;

c_typedef struct X509_req_st X509_REQ;

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

c_typedef void * (*X509V3_EXT_V2I)(const struct v3_ext_method *, struct v3_ext_ctx *, struct stack_st_CONF_VALUE *);

c_typedef char * (*X509V3_EXT_I2S)(const struct v3_ext_method *, void *);

c_typedef void * (*X509V3_EXT_S2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_typedef int (*X509V3_EXT_I2R)(const struct v3_ext_method *, void *, BIO *, int);

c_typedef void * (*X509V3_EXT_R2I)(const struct v3_ext_method *, struct v3_ext_ctx *, const char *);

c_struct v3_ext_method {
  int ext_nid;
  int ext_flags;
  ASN1_ITEM_EXP * it;
  X509V3_EXT_NEW ext_new;
  X509V3_EXT_FREE ext_free;
  X509V3_EXT_D2I d2i;
  X509V3_EXT_I2D i2d;
  X509V3_EXT_I2S i2s;
  X509V3_EXT_S2I s2i;
  X509V3_EXT_I2V i2v;
  X509V3_EXT_V2I v2i;
  X509V3_EXT_I2R i2r;
  X509V3_EXT_R2I r2i;
  void * usr_data;
};

c_struct X509V3_CONF_METHOD_st {
  char * (*get_string)(void *, const char *, const char *);
  struct stack_st_CONF_VALUE * (*get_section)(void *, const char *);
  void (*free_string)(void *, char *);
  void (*free_section)(void *, struct stack_st_CONF_VALUE *);
};

c_typedef struct X509V3_CONF_METHOD_st X509V3_CONF_METHOD;

c_struct v3_ext_ctx {
  int flags;
  X509 * issuer_cert;
  X509 * subject_cert;
  X509_REQ * subject_req;
  X509_CRL * crl;
  X509V3_CONF_METHOD * db_meth;
  void * db;
  EVP_PKEY * issuer_pkey;
};

c_typedef struct v3_ext_method X509V3_EXT_METHOD;

c_struct otherName_st {
  ASN1_OBJECT * type_id;
  ASN1_TYPE * value;
};

c_typedef struct otherName_st OTHERNAME;

c_struct EDIPartyName_st {
  ASN1_STRING * nameAssigner;
  ASN1_STRING * partyName;
};

c_typedef struct EDIPartyName_st EDIPARTYNAME;

c_struct GENERAL_NAME_st {
  int type;
  union {
    char * ptr;
    OTHERNAME * otherName;
    ASN1_IA5STRING * rfc822Name;
    ASN1_IA5STRING * dNSName;
    ASN1_STRING * x400Address;
    X509_NAME * directoryName;
    EDIPARTYNAME * ediPartyName;
    ASN1_IA5STRING * uniformResourceIdentifier;
    ASN1_OCTET_STRING * iPAddress;
    ASN1_OBJECT * registeredID;
    ASN1_OCTET_STRING * ip;
    X509_NAME * dirn;
    ASN1_IA5STRING * ia5;
    ASN1_OBJECT * rid;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct GENERAL_NAME_st GENERAL_NAME;

c_struct ACCESS_DESCRIPTION_st {
  ASN1_OBJECT * method;
  GENERAL_NAME * location;
};

c_typedef struct ACCESS_DESCRIPTION_st ACCESS_DESCRIPTION;

c_fwd struct stack_st_ACCESS_DESCRIPTION;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ACCESS_DESCRIPTION_sk_type(const struct stack_st_ACCESS_DESCRIPTION * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_proto int GENERAL_NAME_print(BIO * out, GENERAL_NAME * gen);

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

c_fwd struct ocsp_crl_id_st;

c_typedef struct ocsp_crl_id_st OCSP_CRLID;

c_fwd struct ocsp_service_locator_st;

c_typedef struct ocsp_service_locator_st OCSP_SERVICELOC;

c_proto extern const ASN1_ITEM * OCSP_CRLID_it(void);

c_proto extern const ASN1_ITEM * OCSP_SERVICELOC_it(void);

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

c_struct X509_req_info_st {
  ASN1_ENCODING enc;
  ASN1_INTEGER * version;
  X509_NAME * subject;
  X509_PUBKEY * pubkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
};

c_struct X509_req_st {
  X509_REQ_INFO req_info;
  X509_ALGOR sig_alg;
  ASN1_BIT_STRING * signature;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  ASN1_OCTET_STRING * distinguishing_id;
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

c_struct ocsp_crl_id_st {
  ASN1_IA5STRING * crlUrl;
  ASN1_INTEGER * crlNum;
  ASN1_GENERALIZEDTIME * crlTime;
};

c_struct ocsp_service_locator_st {
  X509_NAME * issuer;
  struct stack_st_ACCESS_DESCRIPTION * locator;
};

c_proto static int i2r_ocsp_crlid(const X509V3_EXT_METHOD * method, void * nonce, BIO * out, int indent);

c_proto static int i2r_ocsp_acutoff(const X509V3_EXT_METHOD * method, void * nonce, BIO * out, int indent);

c_proto static void * ocsp_nonce_new(void);

c_proto static int i2d_ocsp_nonce(const void * a, unsigned char * * pp);

c_proto static void * d2i_ocsp_nonce(void * a, const unsigned char * * pp, long length);

c_proto static void ocsp_nonce_free(void * a);

c_proto static int i2r_ocsp_nonce(const X509V3_EXT_METHOD * method, void * nonce, BIO * out, int indent);

c_proto static int i2r_ocsp_nocheck(const X509V3_EXT_METHOD * method, void * nocheck, BIO * out, int indent);

c_proto static void * s2i_ocsp_nocheck(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, const char * str);

c_proto static int i2r_ocsp_serviceloc(const X509V3_EXT_METHOD * method, void * in, BIO * bp, int ind);

c_global const X509V3_EXT_METHOD ossl_v3_ocsp_crlid = {
  367, 0, (OCSP_CRLID_it), 0, 0, 0, 0, 0,
  0, 0, 0, i2r_ocsp_crlid, 0, ((void *)0)
};

c_global const X509V3_EXT_METHOD ossl_v3_ocsp_acutoff = {
  370, 0, (ASN1_GENERALIZEDTIME_it), 0, 0, 0, 0, 0,
  0, 0, 0, i2r_ocsp_acutoff, 0, ((void *)0)
};

c_global const X509V3_EXT_METHOD ossl_v3_ocsp_nonce = {
  366, 0, ((void *)0), ocsp_nonce_new, ocsp_nonce_free, d2i_ocsp_nonce, i2d_ocsp_nonce, 0,
  0, 0, 0, i2r_ocsp_nonce, 0, ((void *)0)
};

c_global const X509V3_EXT_METHOD ossl_v3_ocsp_nocheck = {
  369, 0, (ASN1_NULL_it), 0, 0, 0, 0, 0,
  s2i_ocsp_nocheck, 0, 0, i2r_ocsp_nocheck, 0, ((void *)0)
};

c_global const X509V3_EXT_METHOD ossl_v3_ocsp_serviceloc = {
  371, 0, (OCSP_SERVICELOC_it), 0, 0, 0, 0, 0,
  0, 0, 0, i2r_ocsp_serviceloc, 0, ((void *)0)
};

c_fn static int i2r_ocsp_crlid(const X509V3_EXT_METHOD * method, void * in, BIO * bp, int ind) {
  OCSP_CRLID * a = in;
  if (a->crlUrl) {
    if (BIO_printf(bp, "%*scrlUrl: ", ind, "") <= 0)
      goto err;
    if (!ASN1_STRING_print(bp, (ASN1_STRING *)a->crlUrl))
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if (a->crlNum) {
    if (BIO_printf(bp, "%*scrlNum: ", ind, "") <= 0)
      goto err;
    if (i2a_ASN1_INTEGER(bp, a->crlNum) <= 0)
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  if (a->crlTime) {
    if (BIO_printf(bp, "%*scrlTime: ", ind, "") <= 0)
      goto err;
    if (!ASN1_GENERALIZEDTIME_print(bp, a->crlTime))
      goto err;
    if (BIO_write(bp, "\x0a", 1) <= 0)
      goto err;
  }
  return 1;
  err:
  return 0;
}

c_fn static int i2r_ocsp_acutoff(const X509V3_EXT_METHOD * method, void * cutoff, BIO * bp, int ind) {
  if (BIO_printf(bp, "%*s", ind, "") <= 0)
    return 0;
  if (!ASN1_GENERALIZEDTIME_print(bp, cutoff))
    return 0;
  return 1;
}

c_fn static void * ocsp_nonce_new(void) {
  return ASN1_OCTET_STRING_new();
}

c_fn static int i2d_ocsp_nonce(const void * a, unsigned char * * pp) {
  const ASN1_OCTET_STRING * os = a;
  if (pp != ((void *)0) && os->length > 0) {
    memcpy(*pp, os->data, os->length);
    *pp += os->length;
  }
  return os->length;
}

c_fn static void * d2i_ocsp_nonce(void * a, const unsigned char * * pp, long length) {
  ASN1_OCTET_STRING * os;
  ASN1_OCTET_STRING * * pos;
  pos = a;
  if (pos == ((void *)0) || *pos == ((void *)0)) {
    os = ASN1_OCTET_STRING_new();
    if (os == ((void *)0))
      goto err;
  } else {
    os = *pos;
  }
  if (!ASN1_OCTET_STRING_set(os, *pp, length))
    goto err;
  if (length > 0)
    *pp += length;
  if (pos)
    *pos = os;
  return os;
  err:
  if ((pos == ((void *)0)) || (*pos != os))
    ASN1_OCTET_STRING_free(os);
  (ERR_new(), ERR_set_debug("crypto/ocsp/v3_ocsp.c", 177, __func__), ERR_set_error)((39), ((13 | (2 << 18L))), ((void *)0));
  return ((void *)0);
}

c_fn static void ocsp_nonce_free(void * a) {
  ASN1_OCTET_STRING_free(a);
}

c_fn static int i2r_ocsp_nonce(const X509V3_EXT_METHOD * method, void * nonce, BIO * out, int indent) {
  if (BIO_printf(out, "%*s", indent, "") <= 0)
    return 0;
  if (i2a_ASN1_STRING(out, nonce, 4) <= 0)
    return 0;
  return 1;
}

c_fn static int i2r_ocsp_nocheck(const X509V3_EXT_METHOD * method, void * nocheck, BIO * out, int indent) {
  return 1;
}

c_fn static void * s2i_ocsp_nocheck(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, const char * str) {
  return ASN1_NULL_new();
}

c_fn static int i2r_ocsp_serviceloc(const X509V3_EXT_METHOD * method, void * in, BIO * bp, int ind) {
  int i;
  OCSP_SERVICELOC * a = in;
  ACCESS_DESCRIPTION * ad;
  if (BIO_printf(bp, "%*sIssuer: ", ind, "") <= 0)
    goto err;
  if (X509_NAME_print_ex(bp, a->issuer, 0, ((1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | (1 << 23) | 0)) <= 0)
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ACCESS_DESCRIPTION_sk_type(a->locator)); i++) {
    ad = ((ACCESS_DESCRIPTION *)OPENSSL_sk_value(ossl_check_const_ACCESS_DESCRIPTION_sk_type(a->locator), (i)));
    if (BIO_printf(bp, "\x0a%*s", (2 * ind), "") <= 0)
      goto err;
    if (i2a_ASN1_OBJECT(bp, ad->method) <= 0)
      goto err;
    if (BIO_puts(bp, " - ") <= 0)
      goto err;
    if (GENERAL_NAME_print(bp, ad->location) <= 0)
      goto err;
  }
  return 1;
  err:
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoOcsp.V3Ocsp
