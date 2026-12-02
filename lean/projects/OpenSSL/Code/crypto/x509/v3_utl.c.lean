import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Utl

open C99

c_tu_begin sourceTU "crypto/x509/v3_utl.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_typedef char * OPENSSL_STRING;

c_fwd struct stack_st_OPENSSL_STRING;

c_typedef int (*sk_OPENSSL_STRING_compfunc)(const char *const *, const char *const *);

c_typedef void (*sk_OPENSSL_STRING_freefunc)(char *);

c_typedef char * (*sk_OPENSSL_STRING_copyfunc)(const char *);

c_fn static inline void sk_OPENSSL_STRING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OPENSSL_STRING_freefunc freefunc = (sk_OPENSSL_STRING_freefunc)freefunc_arg;
  freefunc((char *)ptr);
}

c_fn static inline void * sk_OPENSSL_STRING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OPENSSL_STRING_copyfunc copyfunc = (sk_OPENSSL_STRING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const char *)ptr);
}

c_fn static inline int sk_OPENSSL_STRING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const char *const *, const char *const *) = (int (*)(const char *const *, const char *const *))(cmp);
  const char *const * at = (const char *const *)a;
  const char *const * bt = (const char *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline char * ossl_check_OPENSSL_STRING_type(char * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OPENSSL_STRING_sk_type(struct stack_st_OPENSSL_STRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_OPENSSL_STRING_compfunc_type(sk_OPENSSL_STRING_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_OPENSSL_STRING_freefunc_type(sk_OPENSSL_STRING_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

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

c_proto char * OPENSSL_buf2hexstr(const unsigned char * buf, long buflen);

c_proto int OPENSSL_hexchar2int(unsigned char c);

c_proto int OPENSSL_strncasecmp(const char * s1, const char * s2, size_t n);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto int ossl_isdigit(int c);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_free(BIGNUM * a);

c_proto char * BN_bn2hex(const BIGNUM * a);

c_proto char * BN_bn2dec(const BIGNUM * a);

c_proto int BN_hex2bn(BIGNUM * * a, const char * str);

c_proto int BN_dec2bn(BIGNUM * * a, const char * str);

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

c_proto ASN1_INTEGER * BN_to_ASN1_INTEGER(const BIGNUM * bn, ASN1_INTEGER * ai);

c_proto BIGNUM * ASN1_INTEGER_to_BN(const ASN1_INTEGER * ai, BIGNUM * bn);

c_proto BIGNUM * ASN1_ENUMERATED_to_BN(const ASN1_ENUMERATED * ai, BIGNUM * bn);

c_proto int ASN1_STRING_to_UTF8(unsigned char * * out, const ASN1_STRING * in);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void (*sk_CONF_VALUE_freefunc)(CONF_VALUE *);

c_typedef CONF_VALUE * (*sk_CONF_VALUE_copyfunc)(const CONF_VALUE *);

c_fn static inline void sk_CONF_VALUE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CONF_VALUE_freefunc freefunc = (sk_CONF_VALUE_freefunc)freefunc_arg;
  freefunc((CONF_VALUE *)ptr);
}

c_fn static inline void * sk_CONF_VALUE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CONF_VALUE_copyfunc copyfunc = (sk_CONF_VALUE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CONF_VALUE *)ptr);
}

c_fn static inline int sk_CONF_VALUE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CONF_VALUE *const *, const CONF_VALUE *const *) = (int (*)(const CONF_VALUE *const *, const CONF_VALUE *const *))(cmp);
  const CONF_VALUE *const * at = (const CONF_VALUE *const *)a;
  const CONF_VALUE *const * bt = (const CONF_VALUE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_VALUE * ossl_check_CONF_VALUE_type(CONF_VALUE * ptr) {
  return ptr;
}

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

c_proto int CONF_parse_list(const char * list, int sep, int nospc, int (*list_cb)(const char *, int, void *), void * arg);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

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

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_fwd struct stack_st_X509_EXTENSION;

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_EXTENSION_freefunc_type(sk_X509_EXTENSION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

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

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto const X509_NAME * X509_REQ_get_subject_name(const X509_REQ * req);

c_proto struct stack_st_X509_EXTENSION * X509_REQ_get_extensions(const X509_REQ * req);

c_proto int X509_NAME_get_index_by_NID(const X509_NAME * name, int nid, int lastpos);

c_proto const X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc);

c_proto int X509_NAME_add_entry_by_txt(X509_NAME * name, const char * field, int type, const unsigned char * bytes, int len, int loc, int set);

c_proto const ASN1_STRING * X509_NAME_ENTRY_get_data(const X509_NAME_ENTRY * ne);

c_proto void * X509_get_ext_d2i(const X509 * x, int nid, int * crit, int * idx);

c_typedef void * (*X509V3_EXT_NEW)(void);

c_typedef void (*X509V3_EXT_FREE)(void *);

c_typedef void * (*X509V3_EXT_D2I)(void *, const unsigned char * *, long);

c_typedef int (*X509V3_EXT_I2D)(const void *, unsigned char * *);

c_fwd struct v3_ext_method;

c_typedef struct stack_st_CONF_VALUE * (*X509V3_EXT_I2V)(const struct v3_ext_method *, void *, struct stack_st_CONF_VALUE *);

c_fwd struct v3_ext_ctx;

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

c_typedef void (*sk_GENERAL_NAME_freefunc)(GENERAL_NAME *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAME_sk_type(struct stack_st_GENERAL_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_GENERAL_NAME_freefunc_type(sk_GENERAL_NAME_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_typedef struct stack_st_ACCESS_DESCRIPTION AUTHORITY_INFO_ACCESS;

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

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto int GENERAL_NAME_print(BIO * out, GENERAL_NAME * gen);

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_proto extern void AUTHORITY_INFO_ACCESS_free(AUTHORITY_INFO_ACCESS * a);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto int X509V3_add_value(const char * name, const char * value, struct stack_st_CONF_VALUE * * extlist);

c_proto char * i2s_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const ASN1_INTEGER * aint);

c_proto ASN1_INTEGER * s2i_ASN1_INTEGER(X509V3_EXT_METHOD * meth, const char * value);

c_proto void * X509V3_get_d2i(const struct stack_st_X509_EXTENSION * x, int nid, int * crit, int * idx);

c_proto void X509_email_free(struct stack_st_OPENSSL_STRING * sk);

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

c_proto int ossl_a2i_ipadd(unsigned char * ipout, const char * ipasc);

c_proto int ossl_x509_check_host(const X509 * x, const char * chk, size_t chklen, unsigned int flags, char * * peername);

c_proto int ossl_x509_check_ip(const X509 * x, const unsigned char * chk, size_t chklen, unsigned int flags);

c_struct X509_extension_st {
  ASN1_OBJECT * object;
  ASN1_BOOLEAN critical;
  ASN1_OCTET_STRING value;
};

c_struct x509_crl_method_st {
  int flags;
  int (*crl_init)(X509_CRL *);
  int (*crl_free)(X509_CRL *);
  int (*crl_lookup)(X509_CRL *, X509_REVOKED * *, const ASN1_INTEGER *, const X509_NAME *);
  int (*crl_verify)(X509_CRL *, EVP_PKEY *);
};

c_proto static char * strip_spaces(char * name);

c_proto static int sk_strcmp(const char *const * a, const char *const * b);

c_proto static struct stack_st_OPENSSL_STRING * get_email(const X509_NAME * name, GENERAL_NAMES * gens);

c_proto static void str_free(OPENSSL_STRING str);

c_proto static int append_ia5(struct stack_st_OPENSSL_STRING * * sk, const ASN1_IA5STRING * email);

c_proto static int ipv4_from_asc(unsigned char * v4, const char * in);

c_proto static int ipv6_from_asc(unsigned char * v6, const char * in);

c_proto static int ipv6_cb(const char * elem, int len, void * usr);

c_proto static int ipv6_hex(unsigned char * out, const char * in, int inlen);

c_fn static int x509v3_add_len_value(const char * name, const char * value, size_t vallen, struct stack_st_CONF_VALUE * * extlist) {
  CONF_VALUE * vtmp = ((void *)0);
  char * tname = ((void *)0);
  char * tvalue = ((void *)0);
  int sk_allocated = (*extlist == ((void *)0));
  if (name != ((void *)0) && (tname = CRYPTO_strdup(name, "crypto/x509/v3_utl.c", 47)) == ((void *)0))
    goto err;
  if (value != ((void *)0)) {
    if (memchr(value, 0, vallen) != ((void *)0))
      goto err;
    tvalue = CRYPTO_strndup(value, vallen, "crypto/x509/v3_utl.c", 53);
    if (tvalue == ((void *)0))
      goto err;
  }
  if ((vtmp = CRYPTO_malloc((sizeof((*vtmp))), "crypto/x509/v3_utl.c", 57)) == ((void *)0))
    goto err;
  if (sk_allocated && (*extlist = ((struct stack_st_CONF_VALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_CONF_VALUE_cmpfunc_thunk), sk_CONF_VALUE_copyfunc_thunk), sk_CONF_VALUE_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 60, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  vtmp->section = ((void *)0);
  vtmp->name = tname;
  vtmp->value = tvalue;
  if (!OPENSSL_sk_push(ossl_check_CONF_VALUE_sk_type(*extlist), ossl_check_CONF_VALUE_type(vtmp)))
    goto err;
  return 1;
  err:
  if (sk_allocated) {
    OPENSSL_sk_free(ossl_check_CONF_VALUE_sk_type(*extlist));
    *extlist = ((void *)0);
  }
  CRYPTO_free(vtmp, "crypto/x509/v3_utl.c", 74);
  CRYPTO_free(tname, "crypto/x509/v3_utl.c", 75);
  CRYPTO_free(tvalue, "crypto/x509/v3_utl.c", 76);
  return 0;
}

c_fn int X509V3_add_value(const char * name, const char * value, struct stack_st_CONF_VALUE * * extlist) {
  return x509v3_add_len_value(name, value, value != ((void *)0) ? strlen((const char *)value) : 0, extlist);
}

c_fn int X509V3_add_value_uchar(const char * name, const unsigned char * value, struct stack_st_CONF_VALUE * * extlist) {
  return x509v3_add_len_value(name, (const char *)value, value != ((void *)0) ? strlen((const char *)value) : 0, extlist);
}

c_fn int x509v3_add_len_value_uchar(const char * name, const unsigned char * value, size_t vallen, struct stack_st_CONF_VALUE * * extlist) {
  return x509v3_add_len_value(name, (const char *)value, vallen, extlist);
}

c_fn void X509V3_conf_free(CONF_VALUE * conf) {
  if (!conf)
    return;
  CRYPTO_free(conf->name, "crypto/x509/v3_utl.c", 108);
  CRYPTO_free(conf->value, "crypto/x509/v3_utl.c", 109);
  CRYPTO_free(conf->section, "crypto/x509/v3_utl.c", 110);
  CRYPTO_free(conf, "crypto/x509/v3_utl.c", 111);
}

c_fn int X509V3_add_value_bool(const char * name, int asn1_bool, struct stack_st_CONF_VALUE * * extlist) {
  if (asn1_bool)
    return X509V3_add_value(name, "TRUE", extlist);
  return X509V3_add_value(name, "FALSE", extlist);
}

c_fn int X509V3_add_value_bool_nf(const char * name, int asn1_bool, struct stack_st_CONF_VALUE * * extlist) {
  if (asn1_bool)
    return X509V3_add_value(name, "TRUE", extlist);
  return 1;
}

c_fn static char * bignum_to_string(const BIGNUM * bn) {
  char * tmp;
  char * ret = ((void *)0);
  if (BN_num_bits(bn) < 128)
    return BN_bn2dec(bn);
  tmp = BN_bn2hex(bn);
  if (tmp == ((void *)0))
    return ((void *)0);
  if (tmp[0] == '-')
    (void)ossl_asprintf(&ret, "-0x%s", tmp + 1);
  else
    (void)ossl_asprintf(&ret, "0x%s", tmp);
  CRYPTO_free(tmp, "crypto/x509/v3_utl.c", 151);
  return ret;
}

c_fn char * i2s_ASN1_ENUMERATED(X509V3_EXT_METHOD * method, const ASN1_ENUMERATED * a) {
  BIGNUM * bntmp = ((void *)0);
  char * strtmp = ((void *)0);
  if (!a)
    return ((void *)0);
  if ((bntmp = ASN1_ENUMERATED_to_BN(a, ((void *)0))) == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 163, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
  else
    if ((strtmp = bignum_to_string(bntmp)) == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 165, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
  BN_free(bntmp);
  return strtmp;
}

c_fn char * i2s_ASN1_INTEGER(X509V3_EXT_METHOD * method, const ASN1_INTEGER * a) {
  BIGNUM * bntmp = ((void *)0);
  char * strtmp = ((void *)0);
  if (!a)
    return ((void *)0);
  if ((bntmp = ASN1_INTEGER_to_BN(a, ((void *)0))) == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 178, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
  else
    if ((strtmp = bignum_to_string(bntmp)) == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 180, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
  BN_free(bntmp);
  return strtmp;
}

c_fn ASN1_INTEGER * s2i_ASN1_INTEGER(X509V3_EXT_METHOD * method, const char * value) {
  BIGNUM * bn = ((void *)0);
  ASN1_INTEGER * aint;
  int isneg;
  int ishex;
  int ret;
  if (value == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 193, __func__), ERR_set_error)((34), (109), ((void *)0));
    return ((void *)0);
  }
  bn = BN_new();
  if (bn == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 198, __func__), ERR_set_error)((34), ((3 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (value[0] == '-') {
    value++;
    isneg = 1;
  } else {
    isneg = 0;
  }
  if (value[0] == '0' && ((value[1] == 'x') || (value[1] == 'X'))) {
    value += 2;
    ishex = 1;
  } else {
    ishex = 0;
  }
  if (ishex)
    ret = BN_hex2bn(&bn, value);
  else
    ret = BN_dec2bn(&bn, value);
  if (!ret || value[ret]) {
    BN_free(bn);
    (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 222, __func__), ERR_set_error)((34), (100), ((void *)0));
    return ((void *)0);
  }
  if (isneg && BN_is_zero(bn))
    isneg = 0;
  aint = BN_to_ASN1_INTEGER(bn, ((void *)0));
  BN_free(bn);
  if (!aint) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 232, __func__), ERR_set_error)((34), (101), ((void *)0));
    return ((void *)0);
  }
  if (isneg)
    aint->type |= 256;
  return aint;
}

c_fn int X509V3_add_value_int(const char * name, const ASN1_INTEGER * aint, struct stack_st_CONF_VALUE * * extlist) {
  char * strtmp;
  int ret;
  if (!aint)
    return 1;
  if ((strtmp = i2s_ASN1_INTEGER(((void *)0), aint)) == ((void *)0))
    return 0;
  ret = X509V3_add_value(name, strtmp, extlist);
  CRYPTO_free(strtmp, "crypto/x509/v3_utl.c", 251);
  return ret;
}

c_fn int X509V3_get_value_bool(const CONF_VALUE * value, int * asn1_bool) {
  const char * btmp;
  if ((btmp = value->value) == ((void *)0))
    goto err;
  if (strcmp(btmp, "TRUE") == 0 || strcmp(btmp, "true") == 0 || strcmp(btmp, "Y") == 0 || strcmp(btmp, "y") == 0 || strcmp(btmp, "YES") == 0 || strcmp(btmp, "yes") == 0) {
    *asn1_bool = 255;
    return 1;
  }
  if (strcmp(btmp, "FALSE") == 0 || strcmp(btmp, "false") == 0 || strcmp(btmp, "N") == 0 || strcmp(btmp, "n") == 0 || strcmp(btmp, "NO") == 0 || strcmp(btmp, "no") == 0) {
    *asn1_bool = 0;
    return 1;
  }
  err:
  (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 280, __func__), ERR_set_error)((34), (104), ((void *)0));
  ERR_add_error_data(4, "name=", (value)->name, ", value=", (value)->value);
  return 0;
}

c_fn int X509V3_get_value_int(const CONF_VALUE * value, ASN1_INTEGER * * aint) {
  ASN1_INTEGER * itmp;
  if ((itmp = s2i_ASN1_INTEGER(((void *)0), value->value)) == ((void *)0)) {
    ERR_add_error_data(4, "name=", (value)->name, ", value=", (value)->value);
    return 0;
  }
  *aint = itmp;
  return 1;
}

c_fn struct stack_st_CONF_VALUE * X509V3_parse_list(const char * line) {
  char * p;
  char * q;
  char c;
  char * ntmp;
  char * vtmp;
  struct stack_st_CONF_VALUE * values = ((void *)0);
  char * linebuf;
  int state;
  linebuf = CRYPTO_strdup(line, "crypto/x509/v3_utl.c", 313);
  if (linebuf == ((void *)0))
    goto err;
  state = 1;
  ntmp = ((void *)0);
  for (p = linebuf, q = linebuf; (c = *p) && (c != '\x0d') && (c != '\x0a'); p++) {
    switch (state) {
    case 1:
      if (c == ':') {
        state = 2;
        *p = 0;
        ntmp = strip_spaces(q);
        if (!ntmp) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 329, __func__), ERR_set_error)((34), (108), ((void *)0));
          goto err;
        }
        q = p + 1;
      } else
        if (c == ',') {
          *p = 0;
          ntmp = strip_spaces(q);
          q = p + 1;
          if (!ntmp) {
            (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 338, __func__), ERR_set_error)((34), (108), ((void *)0));
            goto err;
          }
          if (!X509V3_add_value(ntmp, ((void *)0), &values)) {
            goto err;
          }
        }
    break;
    case 2:
      if (c == ',') {
        state = 1;
        *p = 0;
        vtmp = strip_spaces(q);
        if (!vtmp) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 353, __func__), ERR_set_error)((34), (109), ((void *)0));
          goto err;
        }
        if (!X509V3_add_value(ntmp, vtmp, &values)) {
          goto err;
        }
        ntmp = ((void *)0);
        q = p + 1;
      }
    }
  }
  if (state == 2) {
    vtmp = strip_spaces(q);
    if (!vtmp) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 368, __func__), ERR_set_error)((34), (109), ((void *)0));
      goto err;
    }
    if (!X509V3_add_value(ntmp, vtmp, &values)) {
      goto err;
    }
  } else {
    ntmp = strip_spaces(q);
    if (!ntmp) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_utl.c", 377, __func__), ERR_set_error)((34), (108), ((void *)0));
      goto err;
    }
    if (!X509V3_add_value(ntmp, ((void *)0), &values)) {
      goto err;
    }
  }
  CRYPTO_free(linebuf, "crypto/x509/v3_utl.c", 384);
  return values;
  err:
  CRYPTO_free(linebuf, "crypto/x509/v3_utl.c", 388);
  OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(values), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
  return ((void *)0);
}

c_fn static char * strip_spaces(char * name) {
  char * p;
  char * q;
  p = name;
  while (*p && (ossl_ctype_check((*p), 8)))
    p++;
  if (*p == '\x00')
    return ((void *)0);
  q = p + strlen(p) - 1;
  while ((q != p) && (ossl_ctype_check((*q), 8)))
    q.-;
  if (p != q)
    q[1] = 0;
  if (*p == '\x00')
    return ((void *)0);
  return p;
}

c_fn int ossl_v3_name_cmp(const char * name, const char * cmp) {
  size_t len;
  int ret;
  char c;
  len = strlen(cmp);
  if ((ret = strncmp(name, cmp, len)))
    return ret;
  c = name[len];
  if (!c || (c == '.'))
    return 0;
  return 1;
}

c_fn static int sk_strcmp(const char *const * a, const char *const * b) {
  return strcmp(*a, *b);
}

c_fn struct stack_st_OPENSSL_STRING * X509_get1_email(const X509 * x) {
  GENERAL_NAMES * gens;
  struct stack_st_OPENSSL_STRING * ret;
  gens = X509_get_ext_d2i(x, 85, ((void *)0), ((void *)0));
  ret = get_email(X509_get_subject_name(x), gens);
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  return ret;
}

c_fn struct stack_st_OPENSSL_STRING * X509_get1_ocsp(const X509 * x) {
  AUTHORITY_INFO_ACCESS * info;
  struct stack_st_OPENSSL_STRING * ret = ((void *)0);
  int i;
  info = X509_get_ext_d2i(x, 177, ((void *)0), ((void *)0));
  if (!info)
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_ACCESS_DESCRIPTION_sk_type(info)); i++) {
    ACCESS_DESCRIPTION * ad = ((ACCESS_DESCRIPTION *)OPENSSL_sk_value(ossl_check_const_ACCESS_DESCRIPTION_sk_type(info), (i)));
    if (OBJ_obj2nid(ad->method) == 178) {
      if (ad->location->type == 6) {
        if (!append_ia5(&ret, ad->location->d.uniformResourceIdentifier))
          break;
      }
    }
  }
  AUTHORITY_INFO_ACCESS_free(info);
  return ret;
}

c_fn struct stack_st_OPENSSL_STRING * X509_REQ_get1_email(const X509_REQ * x) {
  GENERAL_NAMES * gens;
  struct stack_st_X509_EXTENSION * exts;
  struct stack_st_OPENSSL_STRING * ret;
  exts = X509_REQ_get_extensions(x);
  gens = X509V3_get_d2i(exts, 85, ((void *)0), ((void *)0));
  ret = get_email(X509_REQ_get_subject_name(x), gens);
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  return ret;
}

c_fn static struct stack_st_OPENSSL_STRING * get_email(const X509_NAME * name, GENERAL_NAMES * gens) {
  struct stack_st_OPENSSL_STRING * ret = ((void *)0);
  const X509_NAME_ENTRY * ne;
  const ASN1_IA5STRING * email;
  GENERAL_NAME * gen;
  int i = -1;
  while ((i = X509_NAME_get_index_by_NID(name, 48, i)) >= 0) {
    ne = X509_NAME_get_entry(name, i);
    email = X509_NAME_ENTRY_get_data(ne);
    if (!append_ia5(&ret, email))
      return ((void *)0);
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(gens)); i++) {
    gen = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(gens), (i)));
    if (gen->type != 1)
      continue;
    if (!append_ia5(&ret, gen->d.ia5))
      return ((void *)0);
  }
  return ret;
}

c_fn static void str_free(OPENSSL_STRING str) {
  CRYPTO_free(str, "crypto/x509/v3_utl.c", 516);
}

c_fn static int append_ia5(struct stack_st_OPENSSL_STRING * * sk, const ASN1_IA5STRING * email) {
  char * emtmp;
  if (email->type != 22)
    return 1;
  if (email->data == ((void *)0) || email->length == 0)
    return 1;
  if (memchr(email->data, 0, email->length) != ((void *)0))
    return 1;
  if (*sk == ((void *)0))
    *sk = ((struct stack_st_OPENSSL_STRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_OPENSSL_STRING_compfunc_type(sk_strcmp)), sk_OPENSSL_STRING_cmpfunc_thunk), sk_OPENSSL_STRING_copyfunc_thunk), sk_OPENSSL_STRING_freefunc_thunk));
  if (*sk == ((void *)0))
    return 0;
  emtmp = CRYPTO_strndup((char *)email->data, email->length, "crypto/x509/v3_utl.c", 536);
  if (emtmp == ((void *)0)) {
    X509_email_free(*sk);
    *sk = ((void *)0);
    return 0;
  }
  if (OPENSSL_sk_find(ossl_check_OPENSSL_STRING_sk_type(*sk), ossl_check_OPENSSL_STRING_type(emtmp)) != -1) {
    CRYPTO_free(emtmp, "crypto/x509/v3_utl.c", 545);
    return 1;
  }
  if (!OPENSSL_sk_push(ossl_check_OPENSSL_STRING_sk_type(*sk), ossl_check_OPENSSL_STRING_type(emtmp))) {
    CRYPTO_free(emtmp, "crypto/x509/v3_utl.c", 549);
    X509_email_free(*sk);
    *sk = ((void *)0);
    return 0;
  }
  return 1;
}

c_fn void X509_email_free(struct stack_st_OPENSSL_STRING * sk) {
  OPENSSL_sk_pop_free(ossl_check_OPENSSL_STRING_sk_type(sk), ossl_check_OPENSSL_STRING_freefunc_type(str_free));
}

c_typedef int (*equal_fn)(const unsigned char *, size_t, const unsigned char *, size_t, unsigned int);

c_fn static void skip_prefix(const unsigned char * * p, size_t * plen, size_t subject_len, unsigned int flags) {
  const unsigned char * pattern = *p;
  size_t pattern_len = *plen;
  if ((flags & 32768) == 0)
    return;
  while (pattern_len > subject_len && *pattern) {
    if ((flags & 16) && *pattern == '.')
      break;
    ++pattern;
    .-pattern_len;
  }
  if (pattern_len == subject_len) {
    *p = pattern;
    *plen = pattern_len;
  }
}

c_fn static int equal_nocase(const unsigned char * pattern, size_t pattern_len, const unsigned char * subject, size_t subject_len, unsigned int flags) {
  skip_prefix(&pattern, &pattern_len, subject_len, flags);
  if (pattern_len != subject_len)
    return 0;
  while (pattern_len != 0) {
    unsigned char l = *pattern;
    unsigned char r = *subject;
    if (l == 0)
      return 0;
    if (l != r) {
      if ('A' <= l && l <= 'Z')
        l = (l - 'A') + 'a';
      if ('A' <= r && r <= 'Z')
        r = (r - 'A') + 'a';
      if (l != r)
        return 0;
    }
    ++pattern;
    ++subject;
    .-pattern_len;
  }
  return 1;
}

c_fn static int equal_case(const unsigned char * pattern, size_t pattern_len, const unsigned char * subject, size_t subject_len, unsigned int flags) {
  skip_prefix(&pattern, &pattern_len, subject_len, flags);
  if (pattern_len != subject_len)
    return 0;
  return !memcmp(pattern, subject, pattern_len);
}

c_fn static int equal_email(const unsigned char * a, size_t a_len, const unsigned char * b, size_t b_len, unsigned int unused_flags) {
  size_t i = a_len;
  if (a_len != b_len)
    return 0;
  while (i > 0) {
    .-i;
    if (a[i] == '@' || b[i] == '@') {
      if (!equal_nocase(a + i, a_len - i, b + i, a_len - i, 0))
        return 0;
      break;
    }
  }
  if (i == 0)
    i = a_len;
  return equal_case(a, i, b, i, 0);
}

c_fn static int wildcard_match(const unsigned char * prefix, size_t prefix_len, const unsigned char * suffix, size_t suffix_len, const unsigned char * subject, size_t subject_len, unsigned int flags) {
  const unsigned char * wildcard_start;
  const unsigned char * wildcard_end;
  const unsigned char * p;
  int allow_multi = 0;
  int allow_idna = 0;
  if (subject_len < prefix_len + suffix_len)
    return 0;
  if (!equal_nocase(prefix, prefix_len, subject, prefix_len, flags))
    return 0;
  wildcard_start = subject + prefix_len;
  wildcard_end = subject + (subject_len - suffix_len);
  if (!equal_nocase(wildcard_end, suffix_len, suffix, suffix_len, flags))
    return 0;
  if (prefix_len == 0 && *suffix == '.') {
    if (wildcard_start == wildcard_end)
      return 0;
    allow_idna = 1;
    if (flags & 8)
      allow_multi = 1;
  }
  if (!allow_idna && subject_len >= 4 && (OPENSSL_strncasecmp((const char *)subject, "xn--", (sizeof(("xn--"))) - 1) == 0))
    return 0;
  if (wildcard_end == wildcard_start + 1 && *wildcard_start == '*')
    return 1;
  for (p = wildcard_start; p != wildcard_end; ++p)
    if (!(('0' <= *p && *p <= '9') || ('A' <= *p && *p <= 'Z') || ('a' <= *p && *p <= 'z') || *p == '-' || (allow_multi && *p == '.')))
      return 0;
  return 1;
}

c_fn static const unsigned char * valid_star(const unsigned char * p, size_t len, unsigned int flags) {
  const unsigned char * star = 0;
  size_t i;
  int state = (1 << 0);
  int dots = 0;
  for (i = 0; i < len; ++i) {
    if (p[i] == '*') {
      int atstart = (state & (1 << 0));
      int atend = (i == len - 1 || p[i + 1] == '.');
      if (star != ((void *)0) || (state & (1 << 3)) != 0 || dots)
        return ((void *)0);
      if ((flags & 4) && (!atstart || !atend))
        return ((void *)0);
      if (!atstart && !atend)
        return ((void *)0);
      star = &p[i];
      state &= ~(1 << 0);
    } else
      if (('a' <= p[i] && p[i] <= 'z') || ('A' <= p[i] && p[i] <= 'Z') || ('0' <= p[i] && p[i] <= '9')) {
        if ((state & (1 << 0)) != 0 && len - i >= 4 && (OPENSSL_strncasecmp((const char *)&p[i], "xn--", (sizeof(("xn--"))) - 1) == 0))
          state |= (1 << 3);
        state &= ~((1 << 2) | (1 << 0));
      } else
        if (p[i] == '.') {
          if ((state & ((1 << 2) | (1 << 0))) != 0)
            return ((void *)0);
          state = (1 << 0);
          ++dots;
        } else
          if (p[i] == '-') {
            if ((state & (1 << 0)) != 0)
              return ((void *)0);
            state |= (1 << 2);
          } else {
            return ((void *)0);
          }
  }
  if ((state & ((1 << 0) | (1 << 2))) != 0 || dots < 2)
    return ((void *)0);
  return star;
}

c_fn static int equal_wildcard(const unsigned char * pattern, size_t pattern_len, const unsigned char * subject, size_t subject_len, unsigned int flags) {
  const unsigned char * star = ((void *)0);
  if (!(subject_len > 1 && subject[0] == '.'))
    star = valid_star(pattern, pattern_len, flags);
  if (star == ((void *)0))
    return equal_nocase(pattern, pattern_len, subject, subject_len, flags);
  return wildcard_match(pattern, star - pattern, star + 1, (pattern + pattern_len) - star - 1, subject, subject_len, flags);
}

c_fn static int do_check_string(const ASN1_STRING * a, int cmp_type, equal_fn equal, unsigned int flags, const char * b, size_t blen, char * * peername) {
  int rv = 0;
  if (!a->data || !a->length)
    return 0;
  if (cmp_type > 0) {
    if (cmp_type != a->type)
      return 0;
    if (cmp_type == 22)
      rv = equal(a->data, a->length, (unsigned char *)b, blen, flags);
    else
      if (a->length == (int)blen && !memcmp(a->data, b, blen))
        rv = 1;
    if (rv > 0 && peername != ((void *)0)) {
      *peername = CRYPTO_strndup((char *)a->data, a->length, "crypto/x509/v3_utl.c", 830);
      if (*peername == ((void *)0))
        return -1;
    }
  } else {
    int astrlen;
    unsigned char * astr;
    astrlen = ASN1_STRING_to_UTF8(&astr, a);
    if (astrlen < 0) {
      return -1;
    }
    rv = equal(astr, astrlen, (unsigned char *)b, blen, flags);
    if (rv > 0 && peername != ((void *)0)) {
      *peername = CRYPTO_strndup((char *)astr, astrlen, "crypto/x509/v3_utl.c", 847);
      if (*peername == ((void *)0)) {
        CRYPTO_free(astr, "crypto/x509/v3_utl.c", 849);
        return -1;
      }
    }
    CRYPTO_free(astr, "crypto/x509/v3_utl.c", 853);
  }
  return rv;
}

c_fn static int do_x509_check(const X509 * x, const char * chk, size_t chklen, unsigned int flags, int check_type, int othername_nid, char * * peername) {
  GENERAL_NAMES * gens = ((void *)0);
  const X509_NAME * name = ((void *)0);
  int i;
  int cnid = 0;
  int alt_type;
  int rv = 0;
  equal_fn equal;
  flags &= ~32768;
  if (check_type == 1) {
    cnid = 48;
    alt_type = 22;
    equal = equal_email;
  } else
    if (check_type == 2) {
      cnid = 13;
      if (chklen > 1 && chk[0] == '.')
        flags |= 32768;
      alt_type = 22;
      if (flags & 2)
        equal = equal_nocase;
      else
        equal = equal_wildcard;
    } else {
      alt_type = 4;
      equal = equal_case;
    }
  if (chklen == 0)
    chklen = strlen(chk);
  gens = X509_get_ext_d2i(x, 85, ((void *)0), ((void *)0));
  if (gens) {
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(gens)); i++) {
      GENERAL_NAME * gen;
      ASN1_STRING * cstr;
      gen = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(gens), (i)));
      switch (gen->type) {
      default:
        continue;
      case 0:
        if (check_type != 0)
          continue;
      switch (OBJ_obj2nid(gen->d.otherName->type_id)) {
      default:
        continue;
      case 1208:
        if (othername_nid != 1208 || gen->d.otherName->value->type != 12)
          continue;
      alt_type = 0;
      cstr = gen->d.otherName->value->value.utf8string;
      break;
      }
      break;
      case 1:
        if (check_type != 1)
          continue;
      cstr = gen->d.rfc822Name;
      break;
      case 2:
        if (check_type != 2)
          continue;
      cstr = gen->d.dNSName;
      break;
      case 7:
        if (check_type != 7)
          continue;
      cstr = gen->d.iPAddress;
      break;
      }
      if ((rv = do_check_string(cstr, alt_type, equal, flags, chk, chklen, peername)) != 0)
        break;
    }
    GENERAL_NAMES_free(gens);
    if (rv != 0)
      return rv;
  }
  if (cnid == 0 || (flags & 32) != 0 || (flags & 1) == 0)
    return 0;
  i = -1;
  name = X509_get_subject_name(x);
  while ((i = X509_NAME_get_index_by_NID(name, cnid, i)) >= 0) {
    const X509_NAME_ENTRY * ne = X509_NAME_get_entry(name, i);
    const ASN1_STRING * str = X509_NAME_ENTRY_get_data(ne);
    if ((rv = do_check_string(str, -1, equal, flags, chk, chklen, peername)) != 0)
      return rv;
  }
  return 0;
}

c_fn int ossl_x509_check_host(const X509 * x, const char * chk, size_t chklen, unsigned int flags, char * * peername) {
  if (chk == ((void *)0))
    return -2;
  if (chklen == 0)
    chklen = strlen(chk);
  else
    if (memchr(chk, '\x00', chklen > 1 ? chklen - 1 : chklen))
      return -2;
  if (chklen > 1 && chk[chklen - 1] == '\x00')
    .-chklen;
  return do_x509_check(x, chk, chklen, flags, 2, 0, peername);
}

c_fn int X509_check_host(const X509 * x, const char * chk, size_t chklen, unsigned int flags, char * * peername) {
  return ossl_x509_check_host(x, chk, chklen, flags, peername);
}

c_fn int ossl_x509_check_rfc822(X509 * x, const char * chk, size_t chklen, unsigned int flags) {
  return do_x509_check(x, chk, chklen, flags, 1, 0, ((void *)0)) == 1;
}

c_fn int ossl_x509_check_smtputf8(X509 * x, const char * chk, size_t chklen, unsigned int flags) {
  return do_x509_check(x, chk, chklen, flags, 0, 1208, ((void *)0)) == 1;
}

c_fn int ossl_x509_check_ip(const X509 * x, const unsigned char * chk, size_t chklen, unsigned int flags) {
  if (chk == ((void *)0))
    return -2;
  return do_x509_check(x, (char *)chk, chklen, flags, 7, 0, ((void *)0));
}

c_fn int X509_check_email(const X509 * x, const char * chk, size_t chklen, unsigned int flags) {
  if (chk == ((void *)0))
    return -2;
  if (chklen == 0)
    chklen = strlen((char *)chk);
  else
    if (memchr(chk, '\x00', chklen > 1 ? chklen - 1 : chklen))
      return -2;
  if (chklen > 1 && chk[chklen - 1] == '\x00')
    .-chklen;
  if (do_x509_check(x, chk, chklen, flags, 1, 0, ((void *)0)) == 1)
    return 1;
  return do_x509_check(x, chk, chklen, flags, 0, 1208, ((void *)0));
}

c_fn int X509_check_ip(const X509 * x, const unsigned char * chk, size_t chklen, unsigned int flags) {
  return ossl_x509_check_ip(x, chk, chklen, flags);
}

c_fn int X509_check_ip_asc(const X509 * x, const char * ipasc, unsigned int flags) {
  unsigned char ipout[16];
  size_t iplen;
  if (ipasc == ((void *)0))
    return -2;
  iplen = (size_t)ossl_a2i_ipadd(ipout, ipasc);
  if (iplen == 0)
    return -2;
  return do_x509_check(x, (char *)ipout, iplen, flags, 7, 0, ((void *)0));
}

c_fn char * ossl_ipaddr_to_asc(const unsigned char * p, int len) {
  char buf[40];
  char * out;
  int i = 0;
  int remain = 0;
  int bytes = 0;
  switch (len) {
  case 4:
    snprintf(buf, (sizeof((buf))), "%d.%d.%d.%d", p[0], p[1], p[2], p[3]);
  break;
  case 16:
    for (out = buf, i = 8, remain = (sizeof((buf))); i.- > 0 && bytes >= 0 && remain > 0; remain -= bytes, out += bytes) {
      const char * template = (i > 0 ? "%X:" : "%X");
      bytes = snprintf(out, remain, template, p[0] << 8 | p[1]);
      p += 2;
    }
  break;
  default:
    snprintf(buf, (sizeof((buf))), "<invalid length=%d>", len);
  break;
  }
  return CRYPTO_strdup(buf, "crypto/x509/v3_utl.c", 1112);
}

c_fn ASN1_OCTET_STRING * a2i_IPADDRESS(const char * ipasc) {
  unsigned char ipout[16];
  ASN1_OCTET_STRING * ret;
  int iplen;
  iplen = ossl_a2i_ipadd(ipout, ipasc);
  if (!iplen)
    return ((void *)0);
  ret = ASN1_OCTET_STRING_new();
  if (ret == ((void *)0))
    return ((void *)0);
  if (!ASN1_OCTET_STRING_set(ret, ipout, iplen)) {
    ASN1_OCTET_STRING_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn ASN1_OCTET_STRING * a2i_IPADDRESS_NC(const char * ipasc) {
  ASN1_OCTET_STRING * ret = ((void *)0);
  unsigned char ipout[32];
  char * iptmp = ((void *)0);
  char * p;
  const char * slash;
  int iplen1;
  int iplen2;
  slash = strchr(ipasc, '/');
  if (slash == ((void *)0))
    return ((void *)0);
  iptmp = CRYPTO_strdup(ipasc, "crypto/x509/v3_utl.c", 1154);
  if (iptmp == ((void *)0))
    return ((void *)0);
  p = iptmp + (slash - ipasc);
  *p++ = 0;
  iplen1 = ossl_a2i_ipadd(ipout, iptmp);
  if (!iplen1)
    goto err;
  iplen2 = ossl_a2i_ipadd(ipout + iplen1, p);
  CRYPTO_free(iptmp, "crypto/x509/v3_utl.c", 1167);
  iptmp = ((void *)0);
  if (!iplen2 || (iplen1 != iplen2))
    goto err;
  ret = ASN1_OCTET_STRING_new();
  if (ret == ((void *)0))
    goto err;
  if (!ASN1_OCTET_STRING_set(ret, ipout, iplen1 + iplen2))
    goto err;
  return ret;
  err:
  CRYPTO_free(iptmp, "crypto/x509/v3_utl.c", 1182);
  ASN1_OCTET_STRING_free(ret);
  return ((void *)0);
}

c_fn int ossl_a2i_ipadd(unsigned char * ipout, const char * ipasc) {
  if (strchr(ipasc, ':')) {
    if (!ipv6_from_asc(ipout, ipasc))
      return 0;
    return 16;
  } else {
    if (!ipv4_from_asc(ipout, ipasc))
      return 0;
    return 4;
  }
}

c_fn static int get_ipv4_component(uint8_t * out_byte, const char * * str) {
  uint32_t out = 0;
  for (; ; ) {
    if (!ossl_isdigit(**str)) {
      return 0;
    }
    out = (out * 10) + (**str - '0');
    if (out > 255) {
      return 0;
    }
    (*str)++;
    if ((**str) == '.' || (**str) == '\x00') {
      *out_byte = (uint8_t)out;
      return 1;
    }
    if (out == 0) {
      return 0;
    }
  }
}

c_fn static int get_ipv4_dot(const char * * str) {
  if (**str != '.') {
    return 0;
  }
  (*str)++;
  return 1;
}

c_fn static int ipv4_from_asc(unsigned char * v4, const char * in) {
  if (!get_ipv4_component(&v4[0], &in) || !get_ipv4_dot(&in) || !get_ipv4_component(&v4[1], &in) || !get_ipv4_dot(&in) || !get_ipv4_component(&v4[2], &in) || !get_ipv4_dot(&in) || !get_ipv4_component(&v4[3], &in) || *in != '\x00') {
    return 0;
  }
  return 1;
}

c_typedef struct {
  unsigned char tmp[16];
  int total;
  int zero_pos;
  int zero_cnt;
} IPV6_STAT;

c_fn static int ipv6_from_asc(unsigned char * v6, const char * in) {
  IPV6_STAT v6stat;
  v6stat.total = 0;
  v6stat.zero_pos = -1;
  v6stat.zero_cnt = 0;
  if (!CONF_parse_list(in, ':', 0, ipv6_cb, &v6stat))
    return 0;
  if (v6stat.zero_pos == -1) {
    if (v6stat.total != 16)
      return 0;
  } else {
    if (v6stat.total == 16)
      return 0;
    if (v6stat.zero_cnt > 3) {
      return 0;
    } else
      if (v6stat.zero_cnt == 3) {
        if (v6stat.total > 0)
          return 0;
      } else
        if (v6stat.zero_cnt == 2) {
          if ((v6stat.zero_pos != 0) && (v6stat.zero_pos != v6stat.total))
            return 0;
        } else {
          if ((v6stat.zero_pos == 0) || (v6stat.zero_pos == v6stat.total))
            return 0;
        }
  }
  if (v6stat.zero_pos >= 0) {
    memcpy(v6, v6stat.tmp, v6stat.zero_pos);
    memset(v6 + v6stat.zero_pos, 0, 16 - v6stat.total);
    if (v6stat.total != v6stat.zero_pos)
      memcpy(v6 + v6stat.zero_pos + 16 - v6stat.total, v6stat.tmp + v6stat.zero_pos, v6stat.total - v6stat.zero_pos);
  } else {
    memcpy(v6, v6stat.tmp, 16);
  }
  return 1;
}

c_fn static int ipv6_cb(const char * elem, int len, void * usr) {
  IPV6_STAT * s = usr;
  if (s->total == 16)
    return 0;
  if (len == 0) {
    if (s->zero_pos == -1)
      s->zero_pos = s->total;
    else
      if (s->zero_pos != s->total)
        return 0;
    s->zero_cnt++;
  } else {
    if (len > 4) {
      if (s->total > 12)
        return 0;
      if (elem[len])
        return 0;
      if (!ipv4_from_asc(s->tmp + s->total, elem))
        return 0;
      s->total += 4;
    } else {
      if (!ipv6_hex(s->tmp + s->total, elem, len))
        return 0;
      s->total += 2;
    }
  }
  return 1;
}

c_fn static int ipv6_hex(unsigned char * out, const char * in, int inlen) {
  unsigned char c;
  unsigned int num = 0;
  int x;
  if (inlen > 4)
    return 0;
  while (inlen.-) {
    c = *in++;
    num <<= 4;
    x = OPENSSL_hexchar2int(c);
    if (x < 0)
      return 0;
    num |= (char)x;
  }
  out[0] = num >> 8;
  out[1] = num & 255;
  return 1;
}

c_fn int X509V3_NAME_from_section(X509_NAME * nm, struct stack_st_CONF_VALUE * dn_sk, unsigned long chtype) {
  CONF_VALUE * v;
  int i;
  int mval;
  int spec_char;
  int plus_char;
  char * p;
  char * type;
  if (!nm)
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(dn_sk)); i++) {
    v = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(dn_sk), (i)));
    type = v->name;
    for (p = type; *p; p++) {
      spec_char = ((*p == ':') || (*p == ',') || (*p == '.'));
      if (spec_char) {
        p++;
        if (*p)
          type = p;
        break;
      }
    }
    plus_char = (*type == '+');
    if (plus_char) {
      mval = -1;
      type++;
    } else {
      mval = 0;
    }
    if (!X509_NAME_add_entry_by_txt(nm, type, chtype, (unsigned char *)v->value, -1, -1, mval))
      return 0;
  }
  return 1;
}

c_fn int OSSL_GENERAL_NAMES_print(BIO * out, GENERAL_NAMES * gens, int indent) {
  int i;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(gens)); i++) {
    if (i > 0)
      BIO_puts(out, "\x0a");
    BIO_printf(out, "%*s", indent + 2, "");
    GENERAL_NAME_print(out, ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(gens), (i))));
  }
  return 1;
}

c_fn int ossl_bio_print_hex(BIO * out, unsigned char * buf, int len) {
  int result;
  char * hexbuf;
  if (len == 0)
    return 1;
  hexbuf = OPENSSL_buf2hexstr(buf, len);
  if (hexbuf == ((void *)0))
    return 0;
  result = BIO_puts(out, hexbuf) > 0;
  CRYPTO_free(hexbuf, "crypto/x509/v3_utl.c", 1471);
  return result;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Utl
