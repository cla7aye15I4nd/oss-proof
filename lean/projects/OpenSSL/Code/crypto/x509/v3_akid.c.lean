import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Akid

open C99

c_tu_begin sourceTU "crypto/x509/v3_akid.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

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

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_dup(const ASN1_INTEGER * a);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void (*sk_CONF_VALUE_freefunc)(CONF_VALUE *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CONF_VALUE_sk_type(struct stack_st_CONF_VALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_CONF_VALUE_freefunc_type(sk_CONF_VALUE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern void X509_PUBKEY_free(X509_PUBKEY * a);

c_proto int X509_PUBKEY_set(X509_PUBKEY * * x, EVP_PKEY * pkey);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto const ASN1_INTEGER * X509_get0_serialNumber(const X509 * x);

c_proto const X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto int X509_check_private_key(const X509 * cert, const EVP_PKEY * pkey);

c_proto int X509_get_ext_by_NID(const X509 * x, int nid, int lastpos);

c_proto const X509_EXTENSION * X509_get_ext(const X509 * x, int loc);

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

c_fwd struct stack_st_GENERAL_NAME;

c_typedef void (*sk_GENERAL_NAME_freefunc)(GENERAL_NAME *);

c_typedef GENERAL_NAME * (*sk_GENERAL_NAME_copyfunc)(const GENERAL_NAME *);

c_fn static inline void sk_GENERAL_NAME_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_GENERAL_NAME_freefunc freefunc = (sk_GENERAL_NAME_freefunc)freefunc_arg;
  freefunc((GENERAL_NAME *)ptr);
}

c_fn static inline void * sk_GENERAL_NAME_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_GENERAL_NAME_copyfunc copyfunc = (sk_GENERAL_NAME_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const GENERAL_NAME *)ptr);
}

c_fn static inline int sk_GENERAL_NAME_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const GENERAL_NAME *const *, const GENERAL_NAME *const *) = (int (*)(const GENERAL_NAME *const *, const GENERAL_NAME *const *))(cmp);
  const GENERAL_NAME *const * at = (const GENERAL_NAME *const *)a;
  const GENERAL_NAME *const * bt = (const GENERAL_NAME *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline GENERAL_NAME * ossl_check_GENERAL_NAME_type(GENERAL_NAME * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAME_sk_type(struct stack_st_GENERAL_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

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

c_proto extern AUTHORITY_KEYID * AUTHORITY_KEYID_new(void);

c_proto extern void AUTHORITY_KEYID_free(AUTHORITY_KEYID * a);

c_proto extern const ASN1_ITEM * AUTHORITY_KEYID_it(void);

c_proto extern GENERAL_NAME * GENERAL_NAME_new(void);

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto struct stack_st_CONF_VALUE * i2v_GENERAL_NAMES(X509V3_EXT_METHOD * method, GENERAL_NAMES * gen, struct stack_st_CONF_VALUE * extlist);

c_proto char * i2s_ASN1_OCTET_STRING(X509V3_EXT_METHOD * method, const ASN1_OCTET_STRING * ia5);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto int X509V3_add_value(const char * name, const char * value, struct stack_st_CONF_VALUE * * extlist);

c_proto char * i2s_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const ASN1_INTEGER * aint);

c_proto void * X509V3_EXT_d2i(const X509_EXTENSION * ext);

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

c_proto ASN1_OCTET_STRING * ossl_x509_pubkey_hash(X509_PUBKEY * pubkey);

c_proto static struct stack_st_CONF_VALUE * i2v_AUTHORITY_KEYID(X509V3_EXT_METHOD * method, AUTHORITY_KEYID * akeyid, struct stack_st_CONF_VALUE * extlist);

c_proto static AUTHORITY_KEYID * v2i_AUTHORITY_KEYID(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * values);

c_global const X509V3_EXT_METHOD ossl_v3_akey_id = {
  90, 4, (AUTHORITY_KEYID_it), 0, 0, 0, 0, 0,
  0, (X509V3_EXT_I2V)i2v_AUTHORITY_KEYID, (X509V3_EXT_V2I)v2i_AUTHORITY_KEYID, 0, 0, ((void *)0)
};

c_fn static struct stack_st_CONF_VALUE * i2v_AUTHORITY_KEYID(X509V3_EXT_METHOD * method, AUTHORITY_KEYID * akeyid, struct stack_st_CONF_VALUE * extlist) {
  char * tmp = ((void *)0);
  struct stack_st_CONF_VALUE * origextlist = extlist;
  struct stack_st_CONF_VALUE * tmpextlist;
  if (akeyid->keyid) {
    tmp = i2s_ASN1_OCTET_STRING(((void *)0), akeyid->keyid);
    if (tmp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 49, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
    if (!X509V3_add_value((akeyid->issuer || akeyid->serial) ? "keyid" : ((void *)0), tmp, &extlist)) {
      CRYPTO_free(tmp, "crypto/x509/v3_akid.c", 54);
      (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 55, __func__), ERR_set_error)((34), ((11 | (2 << 18L))), ((void *)0));
      goto err;
    }
    CRYPTO_free(tmp, "crypto/x509/v3_akid.c", 58);
  }
  if (akeyid->issuer) {
    tmpextlist = i2v_GENERAL_NAMES(((void *)0), akeyid->issuer, extlist);
    if (tmpextlist == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 63, __func__), ERR_set_error)((34), ((11 | (2 << 18L))), ((void *)0));
      goto err;
    }
    extlist = tmpextlist;
  }
  if (akeyid->serial) {
    tmp = i2s_ASN1_INTEGER(((void *)0), akeyid->serial);
    if (tmp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 72, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!X509V3_add_value("serial", tmp, &extlist)) {
      CRYPTO_free(tmp, "crypto/x509/v3_akid.c", 76);
      goto err;
    }
    CRYPTO_free(tmp, "crypto/x509/v3_akid.c", 79);
  }
  return extlist;
  err:
  if (origextlist == ((void *)0))
    OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(extlist), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return ((void *)0);
}

c_enum qualifier { NEVER, NONSS, MAYBE, GOTTO };

c_fn static AUTHORITY_KEYID * v2i_AUTHORITY_KEYID(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * values) {
  int i;
  int n = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(values));
  CONF_VALUE * cnf;
  ASN1_OCTET_STRING * ikeyid = ((void *)0);
  X509_NAME * isname = ((void *)0);
  GENERAL_NAMES * gens = ((void *)0);
  GENERAL_NAME * gen = ((void *)0);
  ASN1_INTEGER * serial = ((void *)0);
  const X509_EXTENSION * ext;
  X509 * issuer_cert;
  int same_issuer;
  int ss;
  AUTHORITY_KEYID * akeyid = AUTHORITY_KEYID_new();
  enum qualifier keyid = NEVER;
  enum qualifier issuer = NEVER;
  if (akeyid == ((void *)0))
    goto err;
  if (n == 1 && strcmp(((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(values), (0)))->name, "none") == 0)
    return akeyid;
  for (i = 0; i < n; i++) {
    enum qualifier q = MAYBE;
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(values), (i)));
    if (cnf->value != ((void *)0) && *cnf->value != '\x00') {
      if (strcmp(cnf->value, "always") == 0) {
        q = GOTTO;
      } else
        if (strcmp(cnf->value, "nonss") == 0) {
          q = NONSS;
        } else {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 137, __func__), ERR_set_error)(34, 120, "name=%s option=%s", cnf->name, cnf->value);
          goto err;
        }
    }
    if (strcmp(cnf->name, "keyid") == 0 && keyid == NEVER) {
      keyid = q;
    } else
      if (strcmp(cnf->name, "issuer") == 0 && issuer == 0) {
        issuer = q;
      } else
        if (strcmp(cnf->name, "none") == 0 || strcmp(cnf->name, "keyid") == 0 || strcmp(cnf->name, "issuer") == 0) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 149, __func__), ERR_set_error)(34, 171, "name=%s", cnf->name);
          goto err;
        } else {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 153, __func__), ERR_set_error)(34, 172, "name=%s", cnf->name);
          goto err;
        }
  }
  if (ctx != ((void *)0) && (ctx->flags & 1) != 0)
    return akeyid;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 163, __func__), ERR_set_error)((34), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if ((issuer_cert = ctx->issuer_cert) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 167, __func__), ERR_set_error)((34), (121), ((void *)0));
    goto err;
  }
  same_issuer = ctx->subject_cert == ctx->issuer_cert;
  ERR_set_mark();
  if (ctx->issuer_pkey != ((void *)0))
    ss = X509_check_private_key(ctx->subject_cert, ctx->issuer_pkey);
  else
    ss = same_issuer;
  ERR_pop_to_mark();
  if (keyid > NONSS || (keyid == NONSS && !ss)) {
    i = X509_get_ext_by_NID(issuer_cert, 82, -1);
    if (i >= 0 && (ext = X509_get_ext(issuer_cert, i)) != ((void *)0) && !(same_issuer && !ss)) {
      if ((ikeyid = X509V3_EXT_d2i(ext)) == ((void *)0))
        goto err;
      if (ASN1_STRING_get_length(ikeyid) == 0) {
        ASN1_OCTET_STRING_free(ikeyid);
        ikeyid = ((void *)0);
      }
    }
    if (ikeyid == ((void *)0) && same_issuer && !ss && ctx->issuer_pkey != ((void *)0)) {
      X509_PUBKEY * pubkey = ((void *)0);
      if (X509_PUBKEY_set(&pubkey, ctx->issuer_pkey))
        ikeyid = ossl_x509_pubkey_hash(pubkey);
      X509_PUBKEY_free(pubkey);
    }
    if (keyid == GOTTO && ikeyid == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 216, __func__), ERR_set_error)((34), (123), ((void *)0));
      goto err;
    }
  }
  if (!same_issuer || ss) {
    if (issuer == GOTTO || (ikeyid == ((void *)0) && (issuer == MAYBE || (issuer == NONSS && !ss)))) {
      isname = X509_NAME_dup(X509_get_issuer_name(issuer_cert));
      serial = ASN1_INTEGER_dup(X509_get0_serialNumber(issuer_cert));
    }
  }
  if (issuer == GOTTO && (isname == ((void *)0) || serial == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 238, __func__), ERR_set_error)((34), (122), ((void *)0));
    goto err;
  }
  if (isname != ((void *)0)) {
    if ((gens = ((struct stack_st_GENERAL_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_GENERAL_NAME_cmpfunc_thunk), sk_GENERAL_NAME_copyfunc_thunk), sk_GENERAL_NAME_freefunc_thunk))) == ((void *)0) || (gen = GENERAL_NAME_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 245, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_type(gen))) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_akid.c", 249, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    gen->type = 4;
    gen->d.dirn = isname;
  }
  akeyid->issuer = gens;
  gen = ((void *)0);
  gens = ((void *)0);
  akeyid->serial = serial;
  akeyid->keyid = ikeyid;
  return akeyid;
  err:
  OPENSSL_sk_free(ossl_check_GENERAL_NAME_sk_type(gens));
  GENERAL_NAME_free(gen);
  X509_NAME_free(isname);
  ASN1_INTEGER_free(serial);
  ASN1_OCTET_STRING_free(ikeyid);
  AUTHORITY_KEYID_free(akeyid);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Akid
