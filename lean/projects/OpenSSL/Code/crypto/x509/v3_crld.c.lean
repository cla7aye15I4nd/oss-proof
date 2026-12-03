import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Crld

open C99

c_tu_begin sourceTU "crypto/x509/v3_crld.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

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

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct DIST_POINT_st;

c_typedef struct DIST_POINT_st DIST_POINT;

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

c_struct BIT_STRING_BITNAME_st {
  int bitnum;
  const char * lname;
  const char * sname;
};

c_typedef struct BIT_STRING_BITNAME_st BIT_STRING_BITNAME;

c_fwd struct stack_st_ASN1_OBJECT;

c_proto extern const ASN1_ITEM * ASN1_OBJECT_it(void);

c_proto extern ASN1_BIT_STRING * ASN1_BIT_STRING_new(void);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto int ASN1_BIT_STRING_set_bit(ASN1_BIT_STRING * a, int n, int value);

c_proto int ASN1_BIT_STRING_get_bit(const ASN1_BIT_STRING * a, int n);

c_proto extern const ASN1_ITEM * ASN1_GENERALIZEDTIME_it(void);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto void * ASN1_item_dup(const ASN1_ITEM * it, const void * x);

c_proto int ASN1_GENERALIZEDTIME_print(BIO * fp, const ASN1_GENERALIZEDTIME * a);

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

c_proto extern const ASN1_ITEM * ASN1_TBOOLEAN_it(void);

c_proto extern const ASN1_ITEM * ASN1_FBOOLEAN_it(void);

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

c_fwd struct X509_name_entry_st;

c_typedef struct X509_name_entry_st X509_NAME_ENTRY;

c_fwd struct stack_st_X509_NAME_ENTRY;

c_typedef void (*sk_X509_NAME_ENTRY_freefunc)(X509_NAME_ENTRY *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_NAME_ENTRY_sk_type(const struct stack_st_X509_NAME_ENTRY * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_NAME_ENTRY_sk_type(struct stack_st_X509_NAME_ENTRY * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_NAME_ENTRY_freefunc_type(sk_X509_NAME_ENTRY_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto extern void X509_NAME_ENTRY_free(X509_NAME_ENTRY * a);

c_proto extern const ASN1_ITEM * X509_NAME_ENTRY_it(void);

c_proto extern X509_NAME * X509_NAME_new(void);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto extern int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto int X509_NAME_add_entry(X509_NAME * name, const X509_NAME_ENTRY * ne, int loc, int set);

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

c_pp "__attribute__((unused))"
c_fn static inline GENERAL_NAME * ossl_check_GENERAL_NAME_type(GENERAL_NAME * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAME_sk_type(struct stack_st_GENERAL_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_GENERAL_NAME_freefunc_type(sk_GENERAL_NAME_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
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

c_struct DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  ASN1_BIT_STRING * reasons;
  GENERAL_NAMES * CRLissuer;
  int dp_reasons;
};

c_fwd struct stack_st_DIST_POINT;

c_typedef int (*sk_DIST_POINT_compfunc)(const DIST_POINT *const *, const DIST_POINT *const *);

c_typedef void (*sk_DIST_POINT_freefunc)(DIST_POINT *);

c_typedef DIST_POINT * (*sk_DIST_POINT_copyfunc)(const DIST_POINT *);

c_fn static inline void sk_DIST_POINT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_DIST_POINT_freefunc freefunc = (sk_DIST_POINT_freefunc)freefunc_arg;
  freefunc((DIST_POINT *)ptr);
}

c_fn static inline void * sk_DIST_POINT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_DIST_POINT_copyfunc copyfunc = (sk_DIST_POINT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const DIST_POINT *)ptr);
}

c_fn static inline int sk_DIST_POINT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const DIST_POINT *const *, const DIST_POINT *const *) = (int (*)(const DIST_POINT *const *, const DIST_POINT *const *))(cmp);
  const DIST_POINT *const * at = (const DIST_POINT *const *)a;
  const DIST_POINT *const * bt = (const DIST_POINT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline DIST_POINT * ossl_check_DIST_POINT_type(DIST_POINT * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_DIST_POINT_sk_type(const struct stack_st_DIST_POINT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_DIST_POINT_sk_type(struct stack_st_DIST_POINT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_DIST_POINT_compfunc_type(sk_DIST_POINT_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_DIST_POINT_freefunc_type(sk_DIST_POINT_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_DIST_POINT CRL_DIST_POINTS;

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

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto extern const ASN1_ITEM * GENERAL_NAME_it(void);

c_proto extern GENERAL_NAMES * GENERAL_NAMES_new(void);

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_proto GENERAL_NAMES * v2i_GENERAL_NAMES(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_proto extern const ASN1_ITEM * CRL_DIST_POINTS_it(void);

c_proto extern DIST_POINT * DIST_POINT_new(void);

c_proto extern void DIST_POINT_free(DIST_POINT * a);

c_proto extern const ASN1_ITEM * DIST_POINT_it(void);

c_proto extern DIST_POINT_NAME * DIST_POINT_NAME_new(void);

c_proto extern const ASN1_ITEM * DIST_POINT_NAME_it(void);

c_proto extern ISSUING_DIST_POINT * ISSUING_DIST_POINT_new(void);

c_proto extern void ISSUING_DIST_POINT_free(ISSUING_DIST_POINT * a);

c_proto extern const ASN1_ITEM * ISSUING_DIST_POINT_it(void);

c_proto GENERAL_NAME * v2i_GENERAL_NAME(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, CONF_VALUE * cnf);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto int X509V3_get_value_bool(const CONF_VALUE * value, int * asn1_bool);

c_proto struct stack_st_CONF_VALUE * X509V3_get_section(X509V3_CTX * ctx, const char * section);

c_proto void X509V3_section_free(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * section);

c_proto struct stack_st_CONF_VALUE * X509V3_parse_list(const char * line);

c_proto int X509V3_NAME_from_section(X509_NAME * nm, struct stack_st_CONF_VALUE * dn_sk, unsigned long chtype);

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

c_proto int OSSL_GENERAL_NAMES_print(BIO * out, GENERAL_NAMES * gens, int indent);

c_struct AA_DIST_POINT_st {
  DIST_POINT_NAME * distpoint;
  ASN1_BIT_STRING * reasons;
  int dp_reasons;
  ASN1_BOOLEAN indirectCRL;
  ASN1_BOOLEAN containsUserAttributeCerts;
  ASN1_BOOLEAN containsAACerts;
  ASN1_BOOLEAN containsSOAPublicKeyCerts;
};

c_typedef struct AA_DIST_POINT_st OSSL_AA_DIST_POINT;

c_proto extern OSSL_AA_DIST_POINT * OSSL_AA_DIST_POINT_new(void);

c_proto extern void OSSL_AA_DIST_POINT_free(OSSL_AA_DIST_POINT * a);

c_proto extern const ASN1_ITEM * OSSL_AA_DIST_POINT_it(void);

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

c_struct X509_name_entry_st {
  ASN1_OBJECT * object;
  ASN1_STRING * value;
  int set;
  int size;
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

c_proto X509_NAME * ossl_dist_point_name_full(const struct DIST_POINT_NAME_st * dpn, const X509_NAME * iname);

c_struct x509_crl_method_st {
  int flags;
  int (*crl_init)(X509_CRL *);
  int (*crl_free)(X509_CRL *);
  int (*crl_lookup)(X509_CRL *, X509_REVOKED * *, const ASN1_INTEGER *, const X509_NAME *);
  int (*crl_verify)(X509_CRL *, EVP_PKEY *);
};

c_proto static void * v2i_crld(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_proto static int i2r_crldp(const X509V3_EXT_METHOD * method, void * pcrldp, BIO * out, int indent);

c_global const X509V3_EXT_METHOD ossl_v3_crld = {
  103, 0, (CRL_DIST_POINTS_it), 0, 0, 0, 0, 0,
  0, 0, v2i_crld, i2r_crldp, 0, ((void *)0)
};

c_global const X509V3_EXT_METHOD ossl_v3_freshest_crl = {
  857, 0, (CRL_DIST_POINTS_it), 0, 0, 0, 0, 0,
  0, 0, v2i_crld, i2r_crldp, 0, ((void *)0)
};

c_fn static struct stack_st_GENERAL_NAME * gnames_from_sectname(X509V3_CTX * ctx, char * sect) {
  struct stack_st_CONF_VALUE * gnsect;
  struct stack_st_GENERAL_NAME * gens;
  if (*sect == '@')
    gnsect = X509V3_get_section(ctx, sect + 1);
  else
    gnsect = X509V3_parse_list(sect);
  if (!gnsect) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 56, __func__), ERR_set_error)((34), (150), ((void *)0));
    return ((void *)0);
  }
  gens = v2i_GENERAL_NAMES(((void *)0), ctx, gnsect);
  if (*sect == '@')
    X509V3_section_free(ctx, gnsect);
  else
    OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(gnsect), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return gens;
}

c_fn static int set_dist_point_name(DIST_POINT_NAME * * pdp, X509V3_CTX * ctx, CONF_VALUE * cnf) {
  struct stack_st_GENERAL_NAME * fnm = ((void *)0);
  struct stack_st_X509_NAME_ENTRY * rnm = ((void *)0);
  if (cnf->value == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 74, __func__), ERR_set_error)((34), (124), ((void *)0));
    goto err;
  }
  if (strncmp(cnf->name, "fullname", (sizeof(("fullname"))) - 1) == 0) {
    fnm = gnames_from_sectname(ctx, cnf->value);
    if (!fnm)
      goto err;
  } else
    if (strcmp(cnf->name, "relativename") == 0) {
      int ret;
      struct stack_st_CONF_VALUE * dnsect;
      X509_NAME * nm;
      nm = X509_NAME_new();
      if (nm == ((void *)0))
        return -1;
      dnsect = X509V3_get_section(ctx, cnf->value);
      if (!dnsect) {
        X509_NAME_free(nm);
        (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 92, __func__), ERR_set_error)((34), (150), ((void *)0));
        return -1;
      }
      ret = X509V3_NAME_from_section(nm, dnsect, (4096 | 1));
      X509V3_section_free(ctx, dnsect);
      rnm = nm->entries;
      nm->entries = ((void *)0);
      X509_NAME_free(nm);
      if (!ret || OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(rnm)) <= 0)
        goto err;
      if (((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(rnm), (OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(rnm)) - 1)))->set) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 108, __func__), ERR_set_error)((34), (161), ((void *)0));
        goto err;
      }
    } else
      return 0;
  if (*pdp) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 115, __func__), ERR_set_error)((34), (160), ((void *)0));
    goto err;
  }
  *pdp = DIST_POINT_NAME_new();
  if (*pdp == ((void *)0))
    goto err;
  if (fnm) {
    (*pdp)->type = 0;
    (*pdp)->name.fullname = fnm;
  } else {
    (*pdp)->type = 1;
    (*pdp)->name.relativename = rnm;
  }
  return 1;
  err:
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(fnm), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  OPENSSL_sk_pop_free(ossl_check_X509_NAME_ENTRY_sk_type(rnm), ossl_check_X509_NAME_ENTRY_freefunc_type(X509_NAME_ENTRY_free));
  return -1;
}

c_global static const BIT_STRING_BITNAME reason_flags[10] = {
  { 0, "Unused", "unused" }, { 1, "Key Compromise", "keyCompromise" }, { 2, "CA Compromise", "CACompromise" }, { 3, "Affiliation Changed", "affiliationChanged" }, { 4, "Superseded", "superseded" }, { 5, "Cessation Of Operation", "cessationOfOperation" }, { 6, "Certificate Hold", "certificateHold" }, { 7, "Privilege Withdrawn", "privilegeWithdrawn" },
  { 8, "AA Compromise", "AACompromise" }, { -1, ((void *)0), ((void *)0) }
};

c_fn static int set_reasons(ASN1_BIT_STRING * * preas, char * value) {
  struct stack_st_CONF_VALUE * rsk = ((void *)0);
  const BIT_STRING_BITNAME * pbn;
  const char * bnam;
  int i;
  int ret = 0;
  rsk = X509V3_parse_list(value);
  if (rsk == ((void *)0))
    return 0;
  if (*preas != ((void *)0))
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(rsk)); i++) {
    bnam = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(rsk), (i)))->name;
    if (*preas == ((void *)0)) {
      *preas = ASN1_BIT_STRING_new();
      if (*preas == ((void *)0))
        goto err;
    }
    for (pbn = reason_flags; pbn->lname; pbn++) {
      if (strcmp(pbn->sname, bnam) == 0) {
        if (!ASN1_BIT_STRING_set_bit(*preas, pbn->bitnum, 1))
          goto err;
        break;
      }
    }
    if (pbn->lname == ((void *)0))
      goto err;
  }
  ret = 1;
  err:
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(rsk), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return ret;
}

c_fn static int print_reasons(BIO * out, const char * rname, ASN1_BIT_STRING * rflags, int indent) {
  int first = 1;
  const BIT_STRING_BITNAME * pbn;
  BIO_printf(out, "%*s%s:\x0a%*s", indent, "", rname, indent + 2, "");
  for (pbn = reason_flags; pbn->lname; pbn++) {
    if (ASN1_BIT_STRING_get_bit(rflags, pbn->bitnum)) {
      if (first)
        first = 0;
      else
        BIO_puts(out, ", ");
      BIO_puts(out, pbn->lname);
    }
  }
  if (first)
    BIO_puts(out, "<EMPTY>\x0a");
  else
    BIO_puts(out, "\x0a");
  return 1;
}

c_fn static DIST_POINT * crldp_from_section(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  int i;
  CONF_VALUE * cnf;
  DIST_POINT * point = DIST_POINT_new();
  if (point == ((void *)0))
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); i++) {
    int ret;
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    ret = set_dist_point_name(&point->distpoint, ctx, cnf);
    if (ret > 0)
      continue;
    if (ret < 0)
      goto err;
    if (strcmp(cnf->name, "reasons") == 0) {
      if (!set_reasons(&point->reasons, cnf->value))
        goto err;
    } else
      if (strcmp(cnf->name, "CRLissuer") == 0) {
        if (point->CRLissuer != ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 230, __func__), ERR_set_error)(34, 174, "field=%s", cnf->name);
          goto err;
        }
        point->CRLissuer = gnames_from_sectname(ctx, cnf->value);
        if (point->CRLissuer == ((void *)0))
          goto err;
      }
  }
  return point;
  err:
  DIST_POINT_free(point);
  return ((void *)0);
}

c_fn static void * v2i_crld(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  struct stack_st_DIST_POINT * crld;
  GENERAL_NAMES * gens = ((void *)0);
  GENERAL_NAME * gen = ((void *)0);
  CONF_VALUE * cnf;
  const int num = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval));
  int i;
  crld = ((struct stack_st_DIST_POINT *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_DIST_POINT_compfunc_type(((void *)0)), (num)), sk_DIST_POINT_cmpfunc_thunk), sk_DIST_POINT_copyfunc_thunk), sk_DIST_POINT_freefunc_thunk));
  if (crld == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 259, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; i < num; i++) {
    DIST_POINT * point;
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if (cnf->value == ((void *)0)) {
      struct stack_st_CONF_VALUE * dpsect;
      dpsect = X509V3_get_section(ctx, cnf->name);
      if (!dpsect)
        goto err;
      point = crldp_from_section(ctx, dpsect);
      X509V3_section_free(ctx, dpsect);
      if (point == ((void *)0))
        goto err;
      OPENSSL_sk_push(ossl_check_DIST_POINT_sk_type(crld), ossl_check_DIST_POINT_type(point));
    } else {
      if ((gen = v2i_GENERAL_NAME(method, ctx, cnf)) == ((void *)0))
        goto err;
      if ((gens = GENERAL_NAMES_new()) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 280, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (!OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_type(gen))) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 284, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
        goto err;
      }
      gen = ((void *)0);
      if ((point = DIST_POINT_new()) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 289, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      OPENSSL_sk_push(ossl_check_DIST_POINT_sk_type(crld), ossl_check_DIST_POINT_type(point));
      if ((point->distpoint = DIST_POINT_NAME_new()) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 294, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
        goto err;
      }
      point->distpoint->name.fullname = gens;
      point->distpoint->type = 0;
      gens = ((void *)0);
    }
  }
  return crld;
  err:
  GENERAL_NAME_free(gen);
  GENERAL_NAMES_free(gens);
  OPENSSL_sk_pop_free(ossl_check_DIST_POINT_sk_type(crld), ossl_check_DIST_POINT_freefunc_type(DIST_POINT_free));
  return ((void *)0);
}

c_fn static int dpn_cb(int operation, ASN1_VALUE * * pval, const ASN1_ITEM * it, void * exarg) {
  DIST_POINT_NAME * dpn = (DIST_POINT_NAME *)*pval;
  switch (operation) {
  case 1:
    dpn->dpname = ((void *)0);
  break;
  case 3:
    X509_NAME_free(dpn->dpname);
  break;
  }
  return 1;
}

c_global static const ASN1_AUX DIST_POINT_NAME_aux = { ((void *)0), 0, 0, 0, dpn_cb, 0, ((void *)0) };

c_global static const ASN1_TEMPLATE DIST_POINT_NAME_ch_tt[2] = { { (((1 << 3) | (2 << 6)) | ((2 << 1))), (0), __builtin_offsetof(DIST_POINT_NAME, name.fullname), "name.fullname", (GENERAL_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1 << 1))), (1), __builtin_offsetof(DIST_POINT_NAME, name.relativename), "name.relativename", (X509_NAME_ENTRY_it) } };

c_fn const ASN1_ITEM * DIST_POINT_NAME_it(void) {
  static const ASN1_ITEM local_it = { 2, __builtin_offsetof(DIST_POINT_NAME, type), DIST_POINT_NAME_ch_tt, (sizeof((DIST_POINT_NAME_ch_tt))) / (sizeof(ASN1_TEMPLATE)), &DIST_POINT_NAME_aux, (sizeof(DIST_POINT_NAME)), "DIST_POINT_NAME" };
  return &local_it;
}

c_fn DIST_POINT_NAME * d2i_DIST_POINT_NAME(DIST_POINT_NAME * * a, const unsigned char * * in, long len) {
  return (DIST_POINT_NAME *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (DIST_POINT_NAME_it()));
}

c_fn int i2d_DIST_POINT_NAME(const DIST_POINT_NAME * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (DIST_POINT_NAME_it()));
}

c_fn DIST_POINT_NAME * DIST_POINT_NAME_new(void) {
  return (DIST_POINT_NAME *)ASN1_item_new((DIST_POINT_NAME_it()));
}

c_fn void DIST_POINT_NAME_free(DIST_POINT_NAME * a) {
  ASN1_item_free((ASN1_VALUE *)a, (DIST_POINT_NAME_it()));
}

c_fn DIST_POINT_NAME * DIST_POINT_NAME_dup(const DIST_POINT_NAME * x) {
  return ASN1_item_dup((DIST_POINT_NAME_it()), x);
}

c_global static const ASN1_TEMPLATE DIST_POINT_seq_tt[3] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(DIST_POINT, distpoint), "distpoint", (DIST_POINT_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(DIST_POINT, reasons), "reasons", (ASN1_BIT_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((2 << 1) | (1))), (2), __builtin_offsetof(DIST_POINT, CRLissuer), "CRLissuer", (GENERAL_NAME_it) } };

c_fn const ASN1_ITEM * DIST_POINT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, DIST_POINT_seq_tt, (sizeof((DIST_POINT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(DIST_POINT)), "DIST_POINT" };
  return &local_it;
}

c_fn DIST_POINT * d2i_DIST_POINT(DIST_POINT * * a, const unsigned char * * in, long len) {
  return (DIST_POINT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (DIST_POINT_it()));
}

c_fn int i2d_DIST_POINT(const DIST_POINT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (DIST_POINT_it()));
}

c_fn DIST_POINT * DIST_POINT_new(void) {
  return (DIST_POINT *)ASN1_item_new((DIST_POINT_it()));
}

c_fn void DIST_POINT_free(DIST_POINT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (DIST_POINT_it()));
}

c_global static const ASN1_TEMPLATE CRL_DIST_POINTS_item_tt = { ((2 << 1)), (0), 0, "CRLDistributionPoints", (DIST_POINT_it) };

c_fn const ASN1_ITEM * CRL_DIST_POINTS_it(void) {
  static const ASN1_ITEM local_it = { 0, -1, &CRL_DIST_POINTS_item_tt, 0, ((void *)0), 0, "CRL_DIST_POINTS" };
  return &local_it;
}

c_fn CRL_DIST_POINTS * d2i_CRL_DIST_POINTS(CRL_DIST_POINTS * * a, const unsigned char * * in, long len) {
  return (CRL_DIST_POINTS *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (CRL_DIST_POINTS_it()));
}

c_fn int i2d_CRL_DIST_POINTS(const CRL_DIST_POINTS * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (CRL_DIST_POINTS_it()));
}

c_fn CRL_DIST_POINTS * CRL_DIST_POINTS_new(void) {
  return (CRL_DIST_POINTS *)ASN1_item_new((CRL_DIST_POINTS_it()));
}

c_fn void CRL_DIST_POINTS_free(CRL_DIST_POINTS * a) {
  ASN1_item_free((ASN1_VALUE *)a, (CRL_DIST_POINTS_it()));
}

c_global static const ASN1_TEMPLATE ISSUING_DIST_POINT_seq_tt[6] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(ISSUING_DIST_POINT, distpoint), "distpoint", (DIST_POINT_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(ISSUING_DIST_POINT, onlyuser), "onlyuser", (ASN1_FBOOLEAN_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(ISSUING_DIST_POINT, onlyCA), "onlyCA", (ASN1_FBOOLEAN_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (3), __builtin_offsetof(ISSUING_DIST_POINT, onlysomereasons), "onlysomereasons", (ASN1_BIT_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (4), __builtin_offsetof(ISSUING_DIST_POINT, indirectCRL), "indirectCRL", (ASN1_FBOOLEAN_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (5), __builtin_offsetof(ISSUING_DIST_POINT, onlyattr), "onlyattr", (ASN1_FBOOLEAN_it) } };

c_fn const ASN1_ITEM * ISSUING_DIST_POINT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, ISSUING_DIST_POINT_seq_tt, (sizeof((ISSUING_DIST_POINT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(ISSUING_DIST_POINT)), "ISSUING_DIST_POINT" };
  return &local_it;
}

c_fn ISSUING_DIST_POINT * d2i_ISSUING_DIST_POINT(ISSUING_DIST_POINT * * a, const unsigned char * * in, long len) {
  return (ISSUING_DIST_POINT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (ISSUING_DIST_POINT_it()));
}

c_fn int i2d_ISSUING_DIST_POINT(const ISSUING_DIST_POINT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (ISSUING_DIST_POINT_it()));
}

c_fn ISSUING_DIST_POINT * ISSUING_DIST_POINT_new(void) {
  return (ISSUING_DIST_POINT *)ASN1_item_new((ISSUING_DIST_POINT_it()));
}

c_fn void ISSUING_DIST_POINT_free(ISSUING_DIST_POINT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (ISSUING_DIST_POINT_it()));
}

c_proto static int i2r_idp(const X509V3_EXT_METHOD * method, void * pidp, BIO * out, int indent);

c_proto static void * v2i_idp(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_global const X509V3_EXT_METHOD ossl_v3_idp = {
  770, 4, (ISSUING_DIST_POINT_it), 0, 0, 0, 0, 0,
  0, 0, v2i_idp, i2r_idp, 0, ((void *)0)
};

c_fn static void * v2i_idp(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  ISSUING_DIST_POINT * idp = ((void *)0);
  CONF_VALUE * cnf;
  char * name;
  char * val;
  int i;
  int ret;
  idp = ISSUING_DIST_POINT_new();
  if (idp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 385, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    name = cnf->name;
    val = cnf->value;
    ret = set_dist_point_name(&idp->distpoint, ctx, cnf);
    if (ret > 0)
      continue;
    if (ret < 0)
      goto err;
    if (strcmp(name, "onlyuser") == 0) {
      if (!X509V3_get_value_bool(cnf, &idp->onlyuser))
        goto err;
    } else
      if (strcmp(name, "onlyCA") == 0) {
        if (!X509V3_get_value_bool(cnf, &idp->onlyCA))
          goto err;
      } else
        if (strcmp(name, "onlyAA") == 0) {
          if (!X509V3_get_value_bool(cnf, &idp->onlyattr))
            goto err;
        } else
          if (strcmp(name, "indirectCRL") == 0) {
            if (!X509V3_get_value_bool(cnf, &idp->indirectCRL))
              goto err;
          } else
            if (strcmp(name, "onlysomereasons") == 0) {
              if (!set_reasons(&idp->onlysomereasons, val))
                goto err;
            } else {
              (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 413, __func__), ERR_set_error)((34), (106), ((void *)0));
              ERR_add_error_data(4, "name=", (cnf)->name, ", value=", (cnf)->value);
              goto err;
            }
  }
  return idp;
  err:
  ISSUING_DIST_POINT_free(idp);
  return ((void *)0);
}

c_fn static int print_distpoint(BIO * out, DIST_POINT_NAME * dpn, int indent) {
  if (dpn->type == 0) {
    BIO_printf(out, "%*sFull Name:\x0a", indent, "");
    OSSL_GENERAL_NAMES_print(out, dpn->name.fullname, indent);
    BIO_puts(out, "\x0a");
  } else {
    X509_NAME ntmp;
    ntmp.entries = dpn->name.relativename;
    BIO_printf(out, "%*sRelative Name:\x0a%*s", indent, "", indent + 2, "");
    X509_NAME_print_ex(out, &ntmp, 0, ((1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | (1 << 23) | 0));
    BIO_puts(out, "\x0a");
  }
  return 1;
}

c_fn static int i2r_idp(const X509V3_EXT_METHOD * method, void * pidp, BIO * out, int indent) {
  ISSUING_DIST_POINT * idp = pidp;
  if (idp->distpoint)
    print_distpoint(out, idp->distpoint, indent);
  if (idp->onlyuser > 0)
    BIO_printf(out, "%*sOnly User Certificates\x0a", indent, "");
  if (idp->onlyCA > 0)
    BIO_printf(out, "%*sOnly CA Certificates\x0a", indent, "");
  if (idp->indirectCRL > 0)
    BIO_printf(out, "%*sIndirect CRL\x0a", indent, "");
  if (idp->onlysomereasons)
    print_reasons(out, "Only Some Reasons", idp->onlysomereasons, indent);
  if (idp->onlyattr > 0)
    BIO_printf(out, "%*sOnly Attribute Certificates\x0a", indent, "");
  if (!idp->distpoint && (idp->onlyuser <= 0) && (idp->onlyCA <= 0) && (idp->indirectCRL <= 0) && !idp->onlysomereasons && (idp->onlyattr <= 0))
    BIO_printf(out, "%*s<EMPTY>\x0a", indent, "");
  return 1;
}

c_fn static int i2r_crldp(const X509V3_EXT_METHOD * method, void * pcrldp, BIO * out, int indent) {
  struct stack_st_DIST_POINT * crld = pcrldp;
  DIST_POINT * point;
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_DIST_POINT_sk_type(crld)); i++) {
    if (i > 0)
      BIO_puts(out, "\x0a");
    point = ((DIST_POINT *)OPENSSL_sk_value(ossl_check_const_DIST_POINT_sk_type(crld), (i)));
    if (point->distpoint)
      print_distpoint(out, point->distpoint, indent);
    if (point->reasons)
      print_reasons(out, "Reasons", point->reasons, indent);
    if (point->CRLissuer) {
      BIO_printf(out, "%*sCRL Issuer:\x0a", indent, "");
      OSSL_GENERAL_NAMES_print(out, point->CRLissuer, indent);
    }
  }
  return 1;
}

c_proto static int i2r_crl_invdate(const X509V3_EXT_METHOD * method, void * date, BIO * out, int indent);

c_proto static int i2r_object(const X509V3_EXT_METHOD * method, void * obj, BIO * out, int indent);

c_global const X509V3_EXT_METHOD ossl_v3_crl_invdate = {
  142, 0, (ASN1_GENERALIZEDTIME_it), 0, 0, 0, 0, 0,
  0, 0, 0, i2r_crl_invdate, 0, ((void *)0)
};

c_global const X509V3_EXT_METHOD ossl_v3_crl_hold = {
  430, 0, (ASN1_OBJECT_it), 0, 0, 0, 0, 0,
  0, 0, 0, i2r_object, 0, ((void *)0)
};

c_fn static int i2r_crl_invdate(const X509V3_EXT_METHOD * method, void * date, BIO * bp, int ind) {
  if (BIO_printf(bp, "%*s", ind, "") <= 0)
    return 0;
  if (!ASN1_GENERALIZEDTIME_print(bp, date))
    return 0;
  return 1;
}

c_fn static int i2r_object(const X509V3_EXT_METHOD * method, void * oid, BIO * bp, int ind) {
  if (BIO_printf(bp, "%*s", ind, "") <= 0)
    return 0;
  if (i2a_ASN1_OBJECT(bp, oid) <= 0)
    return 0;
  return 1;
}

c_fn X509_NAME * ossl_dist_point_name_full(const DIST_POINT_NAME * dpn, const X509_NAME * iname) {
  int i;
  struct stack_st_X509_NAME_ENTRY * frag = dpn->name.relativename;
  X509_NAME_ENTRY * ne;
  X509_NAME * dpname = X509_NAME_dup(iname);
  if (dpname == ((void *)0))
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_NAME_ENTRY_sk_type(frag)); i++) {
    ne = ((X509_NAME_ENTRY *)OPENSSL_sk_value(ossl_check_const_X509_NAME_ENTRY_sk_type(frag), (i)));
    if (!X509_NAME_add_entry(dpname, ne, -1, i ? 0 : 1))
      goto err;
  }
  if (i2d_X509_NAME(dpname, ((void *)0)) >= 0)
    return dpname;
  err:
  X509_NAME_free(dpname);
  return ((void *)0);
}

c_fn int DIST_POINT_set_dpname(DIST_POINT_NAME * dpn, const X509_NAME * iname) {
  X509_NAME * dpname;
  if (dpn == ((void *)0) || dpn->type != 1)
    return 1;
  dpname = ossl_dist_point_name_full(dpn, iname);
  X509_NAME_free(dpn->dpname);
  dpn->dpname = dpname;
  return dpn->dpname != ((void *)0);
}

c_global static const ASN1_TEMPLATE OSSL_AA_DIST_POINT_seq_tt[6] = { { (((2 << 3) | (2 << 6)) | ((1))), (0), __builtin_offsetof(OSSL_AA_DIST_POINT, distpoint), "distpoint", (DIST_POINT_NAME_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (1), __builtin_offsetof(OSSL_AA_DIST_POINT, reasons), "reasons", (ASN1_BIT_STRING_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (2), __builtin_offsetof(OSSL_AA_DIST_POINT, indirectCRL), "indirectCRL", (ASN1_FBOOLEAN_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (3), __builtin_offsetof(OSSL_AA_DIST_POINT, containsUserAttributeCerts), "containsUserAttributeCerts", (ASN1_TBOOLEAN_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (4), __builtin_offsetof(OSSL_AA_DIST_POINT, containsAACerts), "containsAACerts", (ASN1_TBOOLEAN_it) }, { (((1 << 3) | (2 << 6)) | ((1))), (5), __builtin_offsetof(OSSL_AA_DIST_POINT, containsSOAPublicKeyCerts), "containsSOAPublicKeyCerts", (ASN1_TBOOLEAN_it) } };

c_fn const ASN1_ITEM * OSSL_AA_DIST_POINT_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, OSSL_AA_DIST_POINT_seq_tt, (sizeof((OSSL_AA_DIST_POINT_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(OSSL_AA_DIST_POINT)), "OSSL_AA_DIST_POINT" };
  return &local_it;
}

c_fn OSSL_AA_DIST_POINT * d2i_OSSL_AA_DIST_POINT(OSSL_AA_DIST_POINT * * a, const unsigned char * * in, long len) {
  return (OSSL_AA_DIST_POINT *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (OSSL_AA_DIST_POINT_it()));
}

c_fn int i2d_OSSL_AA_DIST_POINT(const OSSL_AA_DIST_POINT * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (OSSL_AA_DIST_POINT_it()));
}

c_fn OSSL_AA_DIST_POINT * OSSL_AA_DIST_POINT_new(void) {
  return (OSSL_AA_DIST_POINT *)ASN1_item_new((OSSL_AA_DIST_POINT_it()));
}

c_fn void OSSL_AA_DIST_POINT_free(OSSL_AA_DIST_POINT * a) {
  ASN1_item_free((ASN1_VALUE *)a, (OSSL_AA_DIST_POINT_it()));
}

c_fn static int print_boolean(BIO * out, ASN1_BOOLEAN b) {
  return BIO_puts(out, b ? "TRUE" : "FALSE");
}

c_fn static OSSL_AA_DIST_POINT * aaidp_from_section(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  int i;
  int ret;
  CONF_VALUE * cnf;
  OSSL_AA_DIST_POINT * point = OSSL_AA_DIST_POINT_new();
  if (point == ((void *)0))
    goto err;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    ret = set_dist_point_name(&point->distpoint, ctx, cnf);
    if (ret > 0)
      continue;
    if (ret < 0)
      goto err;
    if (strcmp(cnf->name, "reasons") == 0) {
      if (!set_reasons(&point->reasons, cnf->value))
        goto err;
    } else
      if (strcmp(cnf->name, "indirectCRL") == 0) {
        if (!X509V3_get_value_bool(cnf, &point->indirectCRL))
          goto err;
      } else
        if (strcmp(cnf->name, "containsUserAttributeCerts") == 0) {
          if (!X509V3_get_value_bool(cnf, &point->containsUserAttributeCerts))
            goto err;
        } else
          if (strcmp(cnf->name, "containsAACerts") == 0) {
            if (!X509V3_get_value_bool(cnf, &point->containsAACerts))
              goto err;
          } else
            if (strcmp(cnf->name, "containsSOAPublicKeyCerts") == 0) {
              if (!X509V3_get_value_bool(cnf, &point->containsSOAPublicKeyCerts))
                goto err;
            }
  }
  return point;
  err:
  OSSL_AA_DIST_POINT_free(point);
  return ((void *)0);
}

c_fn static void * v2i_aaidp(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  GENERAL_NAMES * gens = ((void *)0);
  GENERAL_NAME * gen = ((void *)0);
  CONF_VALUE * cnf;
  OSSL_AA_DIST_POINT * point = ((void *)0);
  struct stack_st_CONF_VALUE * dpsect;
  cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (0)));
  if (cnf == ((void *)0))
    return ((void *)0);
  if (cnf->value == ((void *)0)) {
    dpsect = X509V3_get_section(ctx, cnf->name);
    if (dpsect == ((void *)0))
      goto err;
    point = aaidp_from_section(ctx, dpsect);
    X509V3_section_free(ctx, dpsect);
    if (point == ((void *)0))
      goto err;
  } else {
    if ((gen = v2i_GENERAL_NAME(method, ctx, cnf)) == ((void *)0))
      goto err;
    if ((gens = GENERAL_NAMES_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 653, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (!OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_type(gen))) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 657, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    gen = ((void *)0);
    if ((point = OSSL_AA_DIST_POINT_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 662, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if ((point->distpoint = DIST_POINT_NAME_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_crld.c", 666, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    point->distpoint->name.fullname = gens;
    point->distpoint->type = 0;
    gens = ((void *)0);
  }
  return point;
  err:
  OSSL_AA_DIST_POINT_free(point);
  GENERAL_NAME_free(gen);
  GENERAL_NAMES_free(gens);
  return ((void *)0);
}

c_fn static int i2r_aaidp(const X509V3_EXT_METHOD * method, void * dp, BIO * out, int indent) {
  OSSL_AA_DIST_POINT * pdp = dp;
  if (pdp->distpoint)
    if (print_distpoint(out, pdp->distpoint, indent) <= 0)
      return 0;
  if (pdp->reasons)
    if (print_reasons(out, "Reasons", pdp->reasons, indent) <= 0)
      return 0;
  if (pdp->indirectCRL) {
    if (BIO_printf(out, "%*sIndirect CRL: ", indent, "") <= 0)
      return 0;
    if (print_boolean(out, pdp->indirectCRL) <= 0)
      return 0;
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
  }
  if (pdp->containsUserAttributeCerts) {
    if (BIO_printf(out, "%*sContains User Attribute Certificates: ", indent, "") <= 0)
      return 0;
    if (print_boolean(out, pdp->containsUserAttributeCerts) <= 0)
      return 0;
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
  }
  if (pdp->containsAACerts) {
    if (BIO_printf(out, "%*sContains Attribute Authority (AA) Certificates: ", indent, "") <= 0)
      return 0;
    if (print_boolean(out, pdp->containsAACerts) <= 0)
      return 0;
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
  }
  if (pdp->containsSOAPublicKeyCerts) {
    if (BIO_printf(out, "%*sContains Source Of Authority (SOA) Public Key Certificates: ", indent, "") <= 0)
      return 0;
    if (print_boolean(out, pdp->containsSOAPublicKeyCerts) <= 0)
      return 0;
    if (BIO_puts(out, "\x0a") <= 0)
      return 0;
  }
  return 1;
}

c_global const X509V3_EXT_METHOD ossl_v3_aa_issuing_dist_point = {
  1307, 0, (OSSL_AA_DIST_POINT_it), 0, 0, 0, 0, 0,
  0, 0, v2i_aaidp, i2r_aaidp, 0, ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Crld
