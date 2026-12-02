import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Tlsf

open C99

c_tu_begin sourceTU "crypto/x509/v3_tlsf.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct x509_revoked_st;

c_typedef struct x509_revoked_st X509_REVOKED;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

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

c_fwd struct stack_st_ASN1_OBJECT;

c_fwd struct stack_st_ASN1_INTEGER;

c_typedef void (*sk_ASN1_INTEGER_freefunc)(ASN1_INTEGER *);

c_typedef ASN1_INTEGER * (*sk_ASN1_INTEGER_copyfunc)(const ASN1_INTEGER *);

c_fn static inline void sk_ASN1_INTEGER_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASN1_INTEGER_freefunc freefunc = (sk_ASN1_INTEGER_freefunc)freefunc_arg;
  freefunc((ASN1_INTEGER *)ptr);
}

c_fn static inline void * sk_ASN1_INTEGER_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASN1_INTEGER_copyfunc copyfunc = (sk_ASN1_INTEGER_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASN1_INTEGER *)ptr);
}

c_fn static inline int sk_ASN1_INTEGER_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASN1_INTEGER *const *, const ASN1_INTEGER *const *) = (int (*)(const ASN1_INTEGER *const *, const ASN1_INTEGER *const *))(cmp);
  const ASN1_INTEGER *const * at = (const ASN1_INTEGER *const *)a;
  const ASN1_INTEGER *const * bt = (const ASN1_INTEGER *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ASN1_INTEGER * ossl_check_ASN1_INTEGER_type(ASN1_INTEGER * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_INTEGER_sk_type(const struct stack_st_ASN1_INTEGER * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_INTEGER_sk_type(struct stack_st_ASN1_INTEGER * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_INTEGER_freefunc_type(sk_ASN1_INTEGER_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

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

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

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

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_ASN1_INTEGER TLS_FEATURE;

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

c_proto int X509V3_add_value(const char * name, const char * value, struct stack_st_CONF_VALUE * * extlist);

c_proto int X509V3_add_value_int(const char * name, const ASN1_INTEGER * aint, struct stack_st_CONF_VALUE * * extlist);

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

c_struct x509_crl_method_st {
  int flags;
  int (*crl_init)(X509_CRL *);
  int (*crl_free)(X509_CRL *);
  int (*crl_lookup)(X509_CRL *, X509_REVOKED * *, const ASN1_INTEGER *, const X509_NAME *);
  int (*crl_verify)(X509_CRL *, EVP_PKEY *);
};

c_proto static struct stack_st_CONF_VALUE * i2v_TLS_FEATURE(const X509V3_EXT_METHOD * method, TLS_FEATURE * tls_feature, struct stack_st_CONF_VALUE * ext_list);

c_proto static TLS_FEATURE * v2i_TLS_FEATURE(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_global static const ASN1_TEMPLATE TLS_FEATURE_item_tt = { ((2 << 1)), (0), 0, "TLS_FEATURE", (ASN1_INTEGER_it) };

c_fn static const ASN1_ITEM * TLS_FEATURE_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &TLS_FEATURE_item_tt, 0, ((void *)0), 0, "TLS_FEATURE" };
  return &local_it;
}

c_fn TLS_FEATURE * TLS_FEATURE_new(void) {
  return (TLS_FEATURE *)ASN1_item_new((TLS_FEATURE_it()));
}

c_fn void TLS_FEATURE_free(TLS_FEATURE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (TLS_FEATURE_it()));
}

c_global const X509V3_EXT_METHOD ossl_v3_tls_feature = {
  1020, 0, (TLS_FEATURE_it), 0, 0, 0, 0, 0,
  0, (X509V3_EXT_I2V)i2v_TLS_FEATURE, (X509V3_EXT_V2I)v2i_TLS_FEATURE, 0, 0, ((void *)0)
};

c_typedef struct {
  long num;
  const char * name;
} TLS_FEATURE_NAME;

c_global static TLS_FEATURE_NAME tls_feature_tbl[2] = { { 5, "status_request" }, { 17, "status_request_v2" } };

c_fn static struct stack_st_CONF_VALUE * i2v_TLS_FEATURE(const X509V3_EXT_METHOD * method, TLS_FEATURE * tls_feature, struct stack_st_CONF_VALUE * ext_list) {
  int i;
  size_t j;
  ASN1_INTEGER * ai;
  long tlsextid;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_INTEGER_sk_type(tls_feature)); i++) {
    ai = ((ASN1_INTEGER *)OPENSSL_sk_value(ossl_check_const_ASN1_INTEGER_sk_type(tls_feature), (i)));
    tlsextid = ASN1_INTEGER_get(ai);
    for (j = 0; j < ((sizeof((tls_feature_tbl))) / (sizeof(((tls_feature_tbl)[0])))); j++)
      if (tlsextid == tls_feature_tbl[j].num)
        break;
    if (j < ((sizeof((tls_feature_tbl))) / (sizeof(((tls_feature_tbl)[0])))))
      X509V3_add_value(((void *)0), tls_feature_tbl[j].name, &ext_list);
    else
      X509V3_add_value_int(((void *)0), ai, &ext_list);
  }
  return ext_list;
}

c_fn static TLS_FEATURE * v2i_TLS_FEATURE(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  TLS_FEATURE * tlsf;
  char * extval;
  char * endptr;
  ASN1_INTEGER * ai = ((void *)0);
  CONF_VALUE * val;
  int i;
  size_t j;
  long tlsextid;
  if ((tlsf = ((struct stack_st_ASN1_INTEGER *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_ASN1_INTEGER_cmpfunc_thunk), sk_ASN1_INTEGER_copyfunc_thunk), sk_ASN1_INTEGER_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_tlsf.c", 97, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); i++) {
    val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if (val->value)
      extval = val->value;
    else
      extval = val->name;
    for (j = 0; j < ((sizeof((tls_feature_tbl))) / (sizeof(((tls_feature_tbl)[0])))); j++)
      if (OPENSSL_strcasecmp(extval, tls_feature_tbl[j].name) == 0)
        break;
    if (j < ((sizeof((tls_feature_tbl))) / (sizeof(((tls_feature_tbl)[0])))))
      tlsextid = tls_feature_tbl[j].num;
    else {
      tlsextid = strtol(extval, &endptr, 10);
      if (((*endptr) != '\x00') || (extval == endptr) || (tlsextid < 0) || (tlsextid > 65535)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_tlsf.c", 116, __func__), ERR_set_error)((34), (143), ((void *)0));
        ERR_add_error_data(4, "name=", (val)->name, ", value=", (val)->value);
        goto err;
      }
    }
    if ((ai = ASN1_INTEGER_new()) == ((void *)0) || !ASN1_INTEGER_set(ai, tlsextid) || OPENSSL_sk_push(ossl_check_ASN1_INTEGER_sk_type(tlsf), ossl_check_ASN1_INTEGER_type(ai)) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_tlsf.c", 125, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    ai = ((void *)0);
  }
  return tlsf;
  err:
  OPENSSL_sk_pop_free(ossl_check_ASN1_INTEGER_sk_type(tlsf), ossl_check_ASN1_INTEGER_freefunc_type(ASN1_INTEGER_free));
  ASN1_INTEGER_free(ai);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Tlsf
