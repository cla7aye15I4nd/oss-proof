import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Cpols

open C99

c_tu_begin sourceTU "crypto/x509/v3_cpols.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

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

c_fwd struct X509_POLICY_NODE_st;

c_typedef struct X509_POLICY_NODE_st X509_POLICY_NODE;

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

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto extern const ASN1_ITEM * ASN1_ANY_it(void);

c_fwd struct stack_st_ASN1_OBJECT;

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto ASN1_STRING * ASN1_STRING_type_new(int type);

c_fwd struct stack_st_ASN1_INTEGER;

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

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern const ASN1_ITEM * ASN1_INTEGER_it(void);

c_proto extern const ASN1_ITEM * DISPLAYTEXT_it(void);

c_proto extern ASN1_IA5STRING * ASN1_IA5STRING_new(void);

c_proto extern const ASN1_ITEM * ASN1_IA5STRING_it(void);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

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

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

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

c_fwd struct stack_st_POLICYQUALINFO;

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

c_struct NOTICEREF_st {
  ASN1_STRING * organization;
  struct stack_st_ASN1_INTEGER * noticenos;
};

c_typedef struct NOTICEREF_st NOTICEREF;

c_struct USERNOTICE_st {
  NOTICEREF * noticeref;
  ASN1_STRING * exptext;
};

c_typedef struct USERNOTICE_st USERNOTICE;

c_struct POLICYQUALINFO_st {
  ASN1_OBJECT * pqualid;
  union {
    ASN1_IA5STRING * cpsuri;
    USERNOTICE * usernotice;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct POLICYQUALINFO_st POLICYQUALINFO;

c_typedef void (*sk_POLICYQUALINFO_freefunc)(POLICYQUALINFO *);

c_typedef POLICYQUALINFO * (*sk_POLICYQUALINFO_copyfunc)(const POLICYQUALINFO *);

c_fn static inline void sk_POLICYQUALINFO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_POLICYQUALINFO_freefunc freefunc = (sk_POLICYQUALINFO_freefunc)freefunc_arg;
  freefunc((POLICYQUALINFO *)ptr);
}

c_fn static inline void * sk_POLICYQUALINFO_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_POLICYQUALINFO_copyfunc copyfunc = (sk_POLICYQUALINFO_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const POLICYQUALINFO *)ptr);
}

c_fn static inline int sk_POLICYQUALINFO_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const POLICYQUALINFO *const *, const POLICYQUALINFO *const *) = (int (*)(const POLICYQUALINFO *const *, const POLICYQUALINFO *const *))(cmp);
  const POLICYQUALINFO *const * at = (const POLICYQUALINFO *const *)a;
  const POLICYQUALINFO *const * bt = (const POLICYQUALINFO *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline POLICYQUALINFO * ossl_check_POLICYQUALINFO_type(POLICYQUALINFO * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_POLICYQUALINFO_sk_type(const struct stack_st_POLICYQUALINFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_POLICYQUALINFO_sk_type(struct stack_st_POLICYQUALINFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_struct POLICYINFO_st {
  ASN1_OBJECT * policyid;
  struct stack_st_POLICYQUALINFO * qualifiers;
};

c_typedef struct POLICYINFO_st POLICYINFO;

c_fwd struct stack_st_POLICYINFO;

c_typedef int (*sk_POLICYINFO_compfunc)(const POLICYINFO *const *, const POLICYINFO *const *);

c_typedef void (*sk_POLICYINFO_freefunc)(POLICYINFO *);

c_typedef POLICYINFO * (*sk_POLICYINFO_copyfunc)(const POLICYINFO *);

c_fn static inline void sk_POLICYINFO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_POLICYINFO_freefunc freefunc = (sk_POLICYINFO_freefunc)freefunc_arg;
  freefunc((POLICYINFO *)ptr);
}

c_fn static inline void * sk_POLICYINFO_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_POLICYINFO_copyfunc copyfunc = (sk_POLICYINFO_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const POLICYINFO *)ptr);
}

c_fn static inline int sk_POLICYINFO_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const POLICYINFO *const *, const POLICYINFO *const *) = (int (*)(const POLICYINFO *const *, const POLICYINFO *const *))(cmp);
  const POLICYINFO *const * at = (const POLICYINFO *const *)a;
  const POLICYINFO *const * bt = (const POLICYINFO *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline POLICYINFO * ossl_check_POLICYINFO_type(POLICYINFO * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_POLICYINFO_sk_type(const struct stack_st_POLICYINFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_POLICYINFO_sk_type(struct stack_st_POLICYINFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_POLICYINFO_compfunc_type(sk_POLICYINFO_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_POLICYINFO_freefunc_type(sk_POLICYINFO_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_POLICYINFO CERTIFICATEPOLICIES;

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

c_proto extern const ASN1_ITEM * CERTIFICATEPOLICIES_it(void);

c_proto extern POLICYINFO * POLICYINFO_new(void);

c_proto extern void POLICYINFO_free(POLICYINFO * a);

c_proto extern const ASN1_ITEM * POLICYINFO_it(void);

c_proto extern POLICYQUALINFO * POLICYQUALINFO_new(void);

c_proto extern void POLICYQUALINFO_free(POLICYQUALINFO * a);

c_proto extern const ASN1_ITEM * POLICYQUALINFO_it(void);

c_proto extern USERNOTICE * USERNOTICE_new(void);

c_proto extern const ASN1_ITEM * USERNOTICE_it(void);

c_proto extern NOTICEREF * NOTICEREF_new(void);

c_proto extern const ASN1_ITEM * NOTICEREF_it(void);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto struct stack_st_CONF_VALUE * X509V3_get_section(X509V3_CTX * ctx, const char * section);

c_proto void X509V3_section_free(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * section);

c_proto char * i2s_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const ASN1_INTEGER * aint);

c_proto ASN1_INTEGER * s2i_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const char * value);

c_proto struct stack_st_CONF_VALUE * X509V3_parse_list(const char * line);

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

c_proto int ossl_asn1_string_set1_data(ASN1_STRING * str, const uint8_t * data, size_t len);

c_proto int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string);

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

c_fwd struct X509_POLICY_DATA_st;

c_typedef struct X509_POLICY_DATA_st X509_POLICY_DATA;

c_fwd struct stack_st_X509_POLICY_DATA;

c_struct X509_POLICY_DATA_st {
  unsigned int flags;
  ASN1_OBJECT * valid_policy;
  struct stack_st_POLICYQUALINFO * qualifier_set;
  struct stack_st_ASN1_OBJECT * expected_policy_set;
};

c_struct X509_POLICY_CACHE_st {
  X509_POLICY_DATA * anyPolicy;
  struct stack_st_X509_POLICY_DATA * data;
  long any_skip;
  long explicit_skip;
  long map_skip;
};

c_struct X509_POLICY_NODE_st {
  const X509_POLICY_DATA * data;
  X509_POLICY_NODE * parent;
  int nchild;
};

c_proto int ossl_v3_name_cmp(const char * name, const char * cmp);

c_proto static int i2r_certpol(X509V3_EXT_METHOD * method, struct stack_st_POLICYINFO * pol, BIO * out, int indent);

c_proto static struct stack_st_POLICYINFO * r2i_certpol(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, const char * value);

c_proto static void print_qualifiers(BIO * out, struct stack_st_POLICYQUALINFO * quals, int indent);

c_proto static void print_notice(BIO * out, USERNOTICE * notice, int indent);

c_proto static POLICYINFO * policy_section(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * polstrs, int ia5org);

c_proto static POLICYQUALINFO * notice_section(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * unot, int ia5org);

c_proto static int nref_nos(struct stack_st_ASN1_INTEGER * nnums, struct stack_st_CONF_VALUE * nos);

c_proto static int displaytext_str2tag(const char * tagstr, unsigned int * tag_len);

c_proto static int displaytext_get_tag_len(const char * tagstr);

c_global const X509V3_EXT_METHOD ossl_v3_cpols = {
  89, 0, (CERTIFICATEPOLICIES_it), 0, 0, 0, 0, 0,
  0, 0, 0, (X509V3_EXT_I2R)i2r_certpol, (X509V3_EXT_R2I)r2i_certpol, ((void *)0)
};

c_global static const ASN1_TEMPLATE CERTIFICATEPOLICIES_item_tt = { ((2 << 1)), (0), 0, "CERTIFICATEPOLICIES", (POLICYINFO_it) };

c_fn const ASN1_ITEM * CERTIFICATEPOLICIES_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &CERTIFICATEPOLICIES_item_tt, 0, ((void *)0), 0, "CERTIFICATEPOLICIES" };
  return &local_it;
}

c_fn CERTIFICATEPOLICIES * d2i_CERTIFICATEPOLICIES(CERTIFICATEPOLICIES * * a, const unsigned char * * in, long len) {
  return (CERTIFICATEPOLICIES *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (CERTIFICATEPOLICIES_it()));
}

c_fn int i2d_CERTIFICATEPOLICIES(const CERTIFICATEPOLICIES * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (CERTIFICATEPOLICIES_it()));
}

c_fn CERTIFICATEPOLICIES * CERTIFICATEPOLICIES_new(void) {
  return (CERTIFICATEPOLICIES *)ASN1_item_new((CERTIFICATEPOLICIES_it()));
}

c_fn void CERTIFICATEPOLICIES_free(CERTIFICATEPOLICIES * a) {
  ASN1_item_free((ASN1_VALUE *)a, (CERTIFICATEPOLICIES_it()));
}

c_global static const ASN1_TEMPLATE POLICYINFO_seq_tt[2] = { { (0), (0), __builtin_offsetof(POLICYINFO, policyid), "policyid", (ASN1_OBJECT_it) }, { ((2 << 1) | (1)), (0), __builtin_offsetof(POLICYINFO, qualifiers), "qualifiers", (POLICYQUALINFO_it) } };

c_fn const ASN1_ITEM * POLICYINFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, POLICYINFO_seq_tt, (sizeof((POLICYINFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(POLICYINFO)), "POLICYINFO" };
  return &local_it;
}

c_fn POLICYINFO * d2i_POLICYINFO(POLICYINFO * * a, const unsigned char * * in, long len) {
  return (POLICYINFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (POLICYINFO_it()));
}

c_fn int i2d_POLICYINFO(const POLICYINFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (POLICYINFO_it()));
}

c_fn POLICYINFO * POLICYINFO_new(void) {
  return (POLICYINFO *)ASN1_item_new((POLICYINFO_it()));
}

c_fn void POLICYINFO_free(POLICYINFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (POLICYINFO_it()));
}

c_global static const ASN1_TEMPLATE policydefault_tt = { (0), (0), __builtin_offsetof(POLICYQUALINFO, d.other), "d.other", (ASN1_ANY_it) };

c_global static const ASN1_ADB_TABLE POLICYQUALINFO_adbtbl[2] = { { 164, { (0), (0), __builtin_offsetof(POLICYQUALINFO, d.cpsuri), "d.cpsuri", (ASN1_IA5STRING_it) } }, { 165, { (0), (0), __builtin_offsetof(POLICYQUALINFO, d.usernotice), "d.usernotice", (USERNOTICE_it) } } };

c_fn static const ASN1_ITEM * POLICYQUALINFO_adb(void) {
  static const ASN1_ADB internal_adb = { 0, __builtin_offsetof(POLICYQUALINFO, pqualid), 0, POLICYQUALINFO_adbtbl, (sizeof((POLICYQUALINFO_adbtbl))) / (sizeof(ASN1_ADB_TABLE)), &policydefault_tt, ((void *)0) };
  return (const ASN1_ITEM *)&internal_adb;
}

c_proto void dummy_function(void);

c_global static const ASN1_TEMPLATE POLICYQUALINFO_seq_tt[2] = { { (0), (0), __builtin_offsetof(POLICYQUALINFO, pqualid), "pqualid", (ASN1_OBJECT_it) }, { (1 << 8), -1, 0, "POLICYQUALINFO", POLICYQUALINFO_adb } };

c_fn const ASN1_ITEM * POLICYQUALINFO_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, POLICYQUALINFO_seq_tt, (sizeof((POLICYQUALINFO_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(POLICYQUALINFO)), "POLICYQUALINFO" };
  return &local_it;
}

c_fn POLICYQUALINFO * d2i_POLICYQUALINFO(POLICYQUALINFO * * a, const unsigned char * * in, long len) {
  return (POLICYQUALINFO *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (POLICYQUALINFO_it()));
}

c_fn int i2d_POLICYQUALINFO(const POLICYQUALINFO * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (POLICYQUALINFO_it()));
}

c_fn POLICYQUALINFO * POLICYQUALINFO_new(void) {
  return (POLICYQUALINFO *)ASN1_item_new((POLICYQUALINFO_it()));
}

c_fn void POLICYQUALINFO_free(POLICYQUALINFO * a) {
  ASN1_item_free((ASN1_VALUE *)a, (POLICYQUALINFO_it()));
}

c_global static const ASN1_TEMPLATE USERNOTICE_seq_tt[2] = { { ((1)), (0), __builtin_offsetof(USERNOTICE, noticeref), "noticeref", (NOTICEREF_it) }, { ((1)), (0), __builtin_offsetof(USERNOTICE, exptext), "exptext", (DISPLAYTEXT_it) } };

c_fn const ASN1_ITEM * USERNOTICE_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, USERNOTICE_seq_tt, (sizeof((USERNOTICE_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(USERNOTICE)), "USERNOTICE" };
  return &local_it;
}

c_fn USERNOTICE * d2i_USERNOTICE(USERNOTICE * * a, const unsigned char * * in, long len) {
  return (USERNOTICE *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (USERNOTICE_it()));
}

c_fn int i2d_USERNOTICE(const USERNOTICE * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (USERNOTICE_it()));
}

c_fn USERNOTICE * USERNOTICE_new(void) {
  return (USERNOTICE *)ASN1_item_new((USERNOTICE_it()));
}

c_fn void USERNOTICE_free(USERNOTICE * a) {
  ASN1_item_free((ASN1_VALUE *)a, (USERNOTICE_it()));
}

c_global static const ASN1_TEMPLATE NOTICEREF_seq_tt[2] = { { (0), (0), __builtin_offsetof(NOTICEREF, organization), "organization", (DISPLAYTEXT_it) }, { ((2 << 1)), (0), __builtin_offsetof(NOTICEREF, noticenos), "noticenos", (ASN1_INTEGER_it) } };

c_fn const ASN1_ITEM * NOTICEREF_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, NOTICEREF_seq_tt, (sizeof((NOTICEREF_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(NOTICEREF)), "NOTICEREF" };
  return &local_it;
}

c_fn NOTICEREF * d2i_NOTICEREF(NOTICEREF * * a, const unsigned char * * in, long len) {
  return (NOTICEREF *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (NOTICEREF_it()));
}

c_fn int i2d_NOTICEREF(const NOTICEREF * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (NOTICEREF_it()));
}

c_fn NOTICEREF * NOTICEREF_new(void) {
  return (NOTICEREF *)ASN1_item_new((NOTICEREF_it()));
}

c_fn void NOTICEREF_free(NOTICEREF * a) {
  ASN1_item_free((ASN1_VALUE *)a, (NOTICEREF_it()));
}

c_fn static struct stack_st_POLICYINFO * r2i_certpol(X509V3_EXT_METHOD * method, X509V3_CTX * ctx, const char * value) {
  struct stack_st_POLICYINFO * pols;
  char * pstr;
  POLICYINFO * pol;
  ASN1_OBJECT * pobj;
  struct stack_st_CONF_VALUE * vals = X509V3_parse_list(value);
  CONF_VALUE * cnf;
  const int num = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(vals));
  int i;
  int ia5org;
  if (vals == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 103, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  pols = ((struct stack_st_POLICYINFO *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_POLICYINFO_compfunc_type(((void *)0)), (num)), sk_POLICYINFO_cmpfunc_thunk), sk_POLICYINFO_copyfunc_thunk), sk_POLICYINFO_freefunc_thunk));
  if (pols == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 109, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ia5org = 0;
  for (i = 0; i < num; i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(vals), (i)));
    if (cnf->value != ((void *)0) || cnf->name == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 117, __func__), ERR_set_error)((34), (134), ((void *)0));
      ERR_add_error_data(4, "name=", (cnf)->name, ", value=", (cnf)->value);
      goto err;
    }
    pstr = cnf->name;
    if (strcmp(pstr, "ia5org") == 0) {
      ia5org = 1;
      continue;
    } else
      if (*pstr == '@') {
        struct stack_st_CONF_VALUE * polsect;
        polsect = X509V3_get_section(ctx, pstr + 1);
        if (polsect == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 130, __func__), ERR_set_error)(34, 135, "%s", cnf->name);
          goto err;
        }
        pol = policy_section(ctx, polsect, ia5org);
        X509V3_section_free(ctx, polsect);
        if (pol == ((void *)0))
          goto err;
      } else {
        if ((pobj = OBJ_txt2obj(cnf->name, 0)) == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 140, __func__), ERR_set_error)(34, 110, "%s", cnf->name);
          goto err;
        }
        pol = POLICYINFO_new();
        if (pol == ((void *)0)) {
          ASN1_OBJECT_free(pobj);
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 148, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
        pol->policyid = pobj;
      }
    if (!OPENSSL_sk_push(ossl_check_POLICYINFO_sk_type(pols), ossl_check_POLICYINFO_type(pol))) {
      POLICYINFO_free(pol);
      (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 155, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(vals), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return pols;
  err:
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(vals), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  OPENSSL_sk_pop_free(ossl_check_POLICYINFO_sk_type(pols), ossl_check_POLICYINFO_freefunc_type(POLICYINFO_free));
  return ((void *)0);
}

c_fn static POLICYINFO * policy_section(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * polstrs, int ia5org) {
  int i;
  int policyid_seen = 0;
  CONF_VALUE * cnf;
  POLICYINFO * pol;
  POLICYQUALINFO * qual;
  if ((pol = POLICYINFO_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 177, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(polstrs)); i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(polstrs), (i)));
    if (strcmp(cnf->name, "policyIdentifier") == 0) {
      ASN1_OBJECT * pobj;
      if (policyid_seen) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 186, __func__), ERR_set_error)(34, 174, "field=%s", cnf->name);
        goto err;
      }
      if ((pobj = OBJ_txt2obj(cnf->value, 0)) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 191, __func__), ERR_set_error)((34), (110), ((void *)0));
        ERR_add_error_data(6, "section:", (cnf)->section, ",name:", (cnf)->name, ",value:", (cnf)->value);
        goto err;
      }
      pol->policyid = pobj;
      policyid_seen = 1;
    } else
      if (!ossl_v3_name_cmp(cnf->name, "CPS")) {
        if (pol->qualifiers == ((void *)0))
          pol->qualifiers = ((struct stack_st_POLICYQUALINFO *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_POLICYQUALINFO_cmpfunc_thunk), sk_POLICYQUALINFO_copyfunc_thunk), sk_POLICYQUALINFO_freefunc_thunk));
        if ((qual = POLICYQUALINFO_new()) == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 202, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
        if (!OPENSSL_sk_push(ossl_check_POLICYQUALINFO_sk_type(pol->qualifiers), ossl_check_POLICYQUALINFO_type(qual))) {
          POLICYQUALINFO_free(qual);
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 207, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
          goto err;
        }
        if ((qual->pqualid = OBJ_nid2obj(164)) == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 211, __func__), ERR_set_error)((34), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        if ((qual->d.cpsuri = ASN1_IA5STRING_new()) == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 215, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
        if (!ossl_asn1_string_set1_string(qual->d.cpsuri, cnf->value)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 219, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
      } else
        if (!ossl_v3_name_cmp(cnf->name, "userNotice")) {
          struct stack_st_CONF_VALUE * unot;
          if (*cnf->value != '@') {
            (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 225, __func__), ERR_set_error)((34), (137), ((void *)0));
            ERR_add_error_data(6, "section:", (cnf)->section, ",name:", (cnf)->name, ",value:", (cnf)->value);
            goto err;
          }
          unot = X509V3_get_section(ctx, cnf->value + 1);
          if (!unot) {
            (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 231, __func__), ERR_set_error)((34), (135), ((void *)0));
            ERR_add_error_data(6, "section:", (cnf)->section, ",name:", (cnf)->name, ",value:", (cnf)->value);
            goto err;
          }
          qual = notice_section(ctx, unot, ia5org);
          X509V3_section_free(ctx, unot);
          if (!qual)
            goto err;
          if (pol->qualifiers == ((void *)0))
            pol->qualifiers = ((struct stack_st_POLICYQUALINFO *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_POLICYQUALINFO_cmpfunc_thunk), sk_POLICYQUALINFO_copyfunc_thunk), sk_POLICYQUALINFO_freefunc_thunk));
          if (!OPENSSL_sk_push(ossl_check_POLICYQUALINFO_sk_type(pol->qualifiers), ossl_check_POLICYQUALINFO_type(qual))) {
            POLICYQUALINFO_free(qual);
            (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 244, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
            goto err;
          }
        } else {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 248, __func__), ERR_set_error)((34), (138), ((void *)0));
          ERR_add_error_data(6, "section:", (cnf)->section, ",name:", (cnf)->name, ",value:", (cnf)->value);
          goto err;
        }
  }
  if (!policyid_seen) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 254, __func__), ERR_set_error)((34), (139), ((void *)0));
    goto err;
  }
  return pol;
  err:
  POLICYINFO_free(pol);
  return ((void *)0);
}

c_fn static int displaytext_get_tag_len(const char * tagstr) {
  const char * colon = strchr(tagstr, ':');
  return (colon == ((void *)0)) ? -1 : (int)(colon - tagstr);
}

c_fn static int displaytext_str2tag(const char * tagstr, unsigned int * tag_len) {
  int len;
  *tag_len = 0;
  len = displaytext_get_tag_len(tagstr);
  if (len == -1)
    return 26;
  *tag_len = len;
  if (len == (sizeof(("UTF8"))) - 1 && (strncmp(tagstr, "UTF8", (sizeof(("UTF8"))) - 1) == 0))
    return 12;
  if (len == (sizeof(("UTF8String"))) - 1 && (strncmp(tagstr, "UTF8String", (sizeof(("UTF8String"))) - 1) == 0))
    return 12;
  if (len == (sizeof(("BMP"))) - 1 && (strncmp(tagstr, "BMP", (sizeof(("BMP"))) - 1) == 0))
    return 30;
  if (len == (sizeof(("BMPSTRING"))) - 1 && (strncmp(tagstr, "BMPSTRING", (sizeof(("BMPSTRING"))) - 1) == 0))
    return 30;
  if (len == (sizeof(("VISIBLE"))) - 1 && (strncmp(tagstr, "VISIBLE", (sizeof(("VISIBLE"))) - 1) == 0))
    return 26;
  if (len == (sizeof(("VISIBLESTRING"))) - 1 && (strncmp(tagstr, "VISIBLESTRING", (sizeof(("VISIBLESTRING"))) - 1) == 0))
    return 26;
  *tag_len = 0;
  return 26;
}

c_fn static POLICYQUALINFO * notice_section(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * unot, int ia5org) {
  int i;
  int ret;
  int len;
  int tag;
  unsigned int tag_len;
  CONF_VALUE * cnf;
  USERNOTICE * not;
  POLICYQUALINFO * qual;
  char * value = ((void *)0);
  if ((qual = POLICYQUALINFO_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 309, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((qual->pqualid = OBJ_nid2obj(165)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 313, __func__), ERR_set_error)((34), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if ((not = USERNOTICE_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 317, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  qual->d.usernotice = not;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(unot)); i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(unot), (i)));
    value = cnf->value;
    if (strcmp(cnf->name, "explicitText") == 0) {
      if (not->exptext != ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 327, __func__), ERR_set_error)(34, 174, "field=%s", cnf->name);
        goto err;
      }
      tag = displaytext_str2tag(value, &tag_len);
      if ((not->exptext = ASN1_STRING_type_new(tag)) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 333, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (tag_len != 0)
        value += tag_len + 1;
      len = (int)strlen(value);
      if (!ossl_asn1_string_set1_data(not->exptext, (uint8_t *)value, len)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 340, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
    } else
      if (strcmp(cnf->name, "organization") == 0) {
        NOTICEREF * nref;
        if (!not->noticeref) {
          if ((nref = NOTICEREF_new()) == ((void *)0)) {
            (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 348, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
            goto err;
          }
          not->noticeref = nref;
        } else
          nref = not->noticeref;
        if (ia5org)
          nref->organization->type = 22;
        else
          nref->organization->type = 26;
        if (!ossl_asn1_string_set1_string(nref->organization, cnf->value)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 359, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
          goto err;
        }
      } else
        if (strcmp(cnf->name, "noticeNumbers") == 0) {
          NOTICEREF * nref;
          struct stack_st_CONF_VALUE * nos;
          if (!not->noticeref) {
            if ((nref = NOTICEREF_new()) == ((void *)0)) {
              (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 368, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
              goto err;
            }
            not->noticeref = nref;
          } else
            nref = not->noticeref;
          nos = X509V3_parse_list(cnf->value);
          if (!nos || !OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nos))) {
            (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 376, __func__), ERR_set_error)((34), (141), ((void *)0));
            ERR_add_error_data(4, "name=", (cnf)->name, ", value=", (cnf)->value);
            OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(nos), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
            goto err;
          }
          ret = nref_nos(nref->noticenos, nos);
          OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(nos), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
          if (!ret)
            goto err;
        } else {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 386, __func__), ERR_set_error)((34), (138), ((void *)0));
          ERR_add_error_data(4, "name=", (cnf)->name, ", value=", (cnf)->value);
          goto err;
        }
  }
  if (not->noticeref && (!not->noticeref->noticenos || !not->noticeref->organization)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 393, __func__), ERR_set_error)((34), (142), ((void *)0));
    goto err;
  }
  return qual;
  err:
  POLICYQUALINFO_free(qual);
  return ((void *)0);
}

c_fn static int nref_nos(struct stack_st_ASN1_INTEGER * nnums, struct stack_st_CONF_VALUE * nos) {
  CONF_VALUE * cnf;
  ASN1_INTEGER * aint;
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nos)); i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nos), (i)));
    if ((aint = s2i_ASN1_INTEGER(((void *)0), cnf->name)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 414, __func__), ERR_set_error)((34), (140), ((void *)0));
      return 0;
    }
    if (!OPENSSL_sk_push(ossl_check_ASN1_INTEGER_sk_type(nnums), ossl_check_ASN1_INTEGER_type(aint))) {
      ASN1_INTEGER_free(aint);
      (ERR_new(), ERR_set_debug("crypto/x509/v3_cpols.c", 419, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static int i2r_certpol(X509V3_EXT_METHOD * method, struct stack_st_POLICYINFO * pol, BIO * out, int indent) {
  int i;
  POLICYINFO * pinfo;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_POLICYINFO_sk_type(pol)); i++) {
    if (i > 0)
      BIO_puts(out, "\x0a");
    pinfo = ((POLICYINFO *)OPENSSL_sk_value(ossl_check_const_POLICYINFO_sk_type(pol), (i)));
    BIO_printf(out, "%*sPolicy: ", indent, "");
    i2a_ASN1_OBJECT(out, pinfo->policyid);
    if (pinfo->qualifiers) {
      BIO_puts(out, "\x0a");
      print_qualifiers(out, pinfo->qualifiers, indent + 2);
    }
  }
  return 1;
}

c_fn static void print_qualifiers(BIO * out, struct stack_st_POLICYQUALINFO * quals, int indent) {
  POLICYQUALINFO * qualinfo;
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_POLICYQUALINFO_sk_type(quals)); i++) {
    if (i > 0)
      BIO_puts(out, "\x0a");
    qualinfo = ((POLICYQUALINFO *)OPENSSL_sk_value(ossl_check_const_POLICYQUALINFO_sk_type(quals), (i)));
    switch (OBJ_obj2nid(qualinfo->pqualid)) {
    case 164:
      BIO_printf(out, "%*sCPS: %.*s", indent, "", qualinfo->d.cpsuri->length, qualinfo->d.cpsuri->length ? qualinfo->d.cpsuri->data : (const unsigned char *)"");
    break;
    case 165:
      BIO_printf(out, "%*sUser Notice:\x0a", indent, "");
    print_notice(out, qualinfo->d.usernotice, indent + 2);
    break;
    default:
      BIO_printf(out, "%*sUnknown Qualifier: ", indent + 2, "");
    i2a_ASN1_OBJECT(out, qualinfo->pqualid);
    break;
    }
  }
}

c_fn static void print_notice(BIO * out, USERNOTICE * notice, int indent) {
  int i;
  if (notice->noticeref) {
    NOTICEREF * ref;
    ref = notice->noticeref;
    BIO_printf(out, "%*sOrganization: %.*s\x0a", indent, "", ref->organization->length, ref->organization->length ? ref->organization->data : (const unsigned char *)"");
    BIO_printf(out, "%*sNumber%s: ", indent, "", OPENSSL_sk_num(ossl_check_const_ASN1_INTEGER_sk_type(ref->noticenos)) > 1 ? "s" : "");
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ASN1_INTEGER_sk_type(ref->noticenos)); i++) {
      ASN1_INTEGER * num;
      char * tmp;
      num = ((ASN1_INTEGER *)OPENSSL_sk_value(ossl_check_const_ASN1_INTEGER_sk_type(ref->noticenos), (i)));
      if (i)
        BIO_puts(out, ", ");
      if (num == ((void *)0))
        BIO_puts(out, "(null)");
      else {
        tmp = i2s_ASN1_INTEGER(((void *)0), num);
        if (tmp == ((void *)0))
          return;
        BIO_puts(out, tmp);
        CRYPTO_free(tmp, "crypto/x509/v3_cpols.c", 504);
      }
    }
    if (notice->exptext)
      BIO_puts(out, "\x0a");
  }
  if (notice->exptext)
    BIO_printf(out, "%*sExplicit Text: %.*s", indent, "", notice->exptext->length, notice->exptext->length ? notice->exptext->data : (const unsigned char *)"");
}

c_fn void X509_POLICY_NODE_print(BIO * out, X509_POLICY_NODE * node, int indent) {
  const X509_POLICY_DATA * dat = node->data;
  BIO_printf(out, "%*sPolicy: ", indent, "");
  i2a_ASN1_OBJECT(out, dat->valid_policy);
  BIO_puts(out, "\x0a");
  BIO_printf(out, "%*s%s\x0a", indent + 2, "", (dat->flags & 16) ? "Critical" : "Non Critical");
  if (dat->qualifier_set) {
    print_qualifiers(out, dat->qualifier_set, indent + 2);
    BIO_puts(out, "\x0a");
  } else
    BIO_printf(out, "%*sNo Qualifiers\x0a", indent + 2, "");
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Cpols
