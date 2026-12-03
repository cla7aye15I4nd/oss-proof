import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3San

open C99

c_tu_begin sourceTU "crypto/x509/v3_san.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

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

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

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

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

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

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_fwd struct stack_st_ASN1_OBJECT;

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto extern ASN1_IA5STRING * ASN1_IA5STRING_new(void);

c_proto extern void ASN1_IA5STRING_free(ASN1_IA5STRING * a);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

c_proto int ASN1_STRING_print(BIO * bp, const ASN1_STRING * v);

c_proto ASN1_TYPE * ASN1_generate_v3(const char * str, X509V3_CTX * cnf);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_ipaddr_to_asc(const unsigned char * p, int len);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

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

c_proto extern X509_NAME * X509_NAME_new(void);

c_proto extern void X509_NAME_free(X509_NAME * a);

c_proto char * X509_NAME_oneline(const X509_NAME * a, char * buf, int size);

c_proto const X509_NAME * X509_get_subject_name(const X509 * a);

c_proto const X509_NAME * X509_REQ_get_subject_name(const X509_REQ * req);

c_proto int X509_NAME_print_ex(BIO * out, const X509_NAME * nm, int indent, unsigned long flags);

c_proto int X509_NAME_get_index_by_NID(const X509_NAME * name, int nid, int lastpos);

c_proto const X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc);

c_proto const ASN1_STRING * X509_NAME_ENTRY_get_data(const X509_NAME_ENTRY * ne);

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

c_typedef int (*sk_GENERAL_NAME_compfunc)(const GENERAL_NAME *const *, const GENERAL_NAME *const *);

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
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_GENERAL_NAME_sk_type(struct stack_st_GENERAL_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_GENERAL_NAME_compfunc_type(sk_GENERAL_NAME_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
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

c_proto extern GENERAL_NAME * GENERAL_NAME_new(void);

c_proto extern void GENERAL_NAME_free(GENERAL_NAME * a);

c_proto struct stack_st_CONF_VALUE * i2v_GENERAL_NAME(X509V3_EXT_METHOD * method, GENERAL_NAME * gen, struct stack_st_CONF_VALUE * ret);

c_proto extern const ASN1_ITEM * GENERAL_NAMES_it(void);

c_proto struct stack_st_CONF_VALUE * i2v_GENERAL_NAMES(X509V3_EXT_METHOD * method, GENERAL_NAMES * gen, struct stack_st_CONF_VALUE * extlist);

c_proto extern OTHERNAME * OTHERNAME_new(void);

c_proto extern void OTHERNAME_free(OTHERNAME * a);

c_proto GENERAL_NAME * a2i_GENERAL_NAME(GENERAL_NAME * out, const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, int gen_type, const char * value, int is_nc);

c_proto GENERAL_NAME * v2i_GENERAL_NAME(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, CONF_VALUE * cnf);

c_proto GENERAL_NAME * v2i_GENERAL_NAME_ex(GENERAL_NAME * out, const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, CONF_VALUE * cnf, int is_nc);

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto struct stack_st_CONF_VALUE * X509V3_get_section(X509V3_CTX * ctx, const char * section);

c_proto void X509V3_section_free(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * section);

c_proto int X509V3_add_value(const char * name, const char * value, struct stack_st_CONF_VALUE * * extlist);

c_proto void * X509V3_EXT_d2i(const X509_EXTENSION * ext);

c_proto ASN1_OCTET_STRING * a2i_IPADDRESS(const char * ipasc);

c_proto ASN1_OCTET_STRING * a2i_IPADDRESS_NC(const char * ipasc);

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

c_proto int ossl_asn1_string_set1_string(ASN1_STRING * str, const char * c_string);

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

c_proto int x509v3_add_len_value_uchar(const char * name, const unsigned char * value, size_t vallen, struct stack_st_CONF_VALUE * * extlist);

c_proto int ossl_v3_name_cmp(const char * name, const char * cmp);

c_proto static struct stack_st_CONF_VALUE * i2v_general_names_ext(const X509V3_EXT_METHOD * method, void * gens, struct stack_st_CONF_VALUE * ret);

c_proto static void * v2i_subject_alt(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_proto static void * v2i_issuer_alt(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval);

c_proto static int copy_email(X509V3_CTX * ctx, GENERAL_NAMES * gens, int move_p);

c_proto static int copy_issuer(X509V3_CTX * ctx, GENERAL_NAMES * gens);

c_proto static int do_othername(GENERAL_NAME * gen, const char * value, X509V3_CTX * ctx);

c_proto static int do_dirname(GENERAL_NAME * gen, const char * value, X509V3_CTX * ctx);

c_global const X509V3_EXT_METHOD ossl_v3_alt[3] = { {
    85, 0, (GENERAL_NAMES_it), 0, 0, 0, 0, 0,
    0, i2v_general_names_ext, v2i_subject_alt, ((void *)0), ((void *)0), ((void *)0)
  }, {
    86, 0, (GENERAL_NAMES_it), 0, 0, 0, 0, 0,
    0, i2v_general_names_ext, v2i_issuer_alt, ((void *)0), ((void *)0), ((void *)0)
  }, {
    771, 0, (GENERAL_NAMES_it), 0, 0, 0, 0, 0,
    0, i2v_general_names_ext, ((void *)0), ((void *)0), ((void *)0), ((void *)0)
  } };

c_fn static struct stack_st_CONF_VALUE * i2v_general_names_ext(const X509V3_EXT_METHOD * method, void * gens, struct stack_st_CONF_VALUE * ret) {
  return i2v_GENERAL_NAMES((X509V3_EXT_METHOD *)method, gens, ret);
}

c_fn struct stack_st_CONF_VALUE * i2v_GENERAL_NAMES(X509V3_EXT_METHOD * method, GENERAL_NAMES * gens, struct stack_st_CONF_VALUE * ret) {
  int i;
  GENERAL_NAME * gen;
  struct stack_st_CONF_VALUE * tmpret = ((void *)0);
  struct stack_st_CONF_VALUE * origret = ret;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(gens)); i++) {
    gen = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(gens), (i)));
    tmpret = i2v_GENERAL_NAME(method, gen, ret);
    if (tmpret == ((void *)0)) {
      if (origret == ((void *)0))
        OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(ret), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
      return ((void *)0);
    }
    ret = tmpret;
  }
  if (ret == ((void *)0))
    return ((struct stack_st_CONF_VALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_CONF_VALUE_cmpfunc_thunk), sk_CONF_VALUE_copyfunc_thunk), sk_CONF_VALUE_freefunc_thunk));
  return ret;
}

c_fn struct stack_st_CONF_VALUE * i2v_GENERAL_NAME(X509V3_EXT_METHOD * method, GENERAL_NAME * gen, struct stack_st_CONF_VALUE * ret) {
  char othername[300];
  char oline[256];
  char * tmp;
  switch (gen->type) {
  case 0:
    switch (OBJ_obj2nid(gen->d.otherName->type_id)) {
    case 1208:
      if (gen->d.otherName->value->type != 12 || !x509v3_add_len_value_uchar("othername: SmtpUTF8Mailbox", gen->d.otherName->value->value.utf8string->data, gen->d.otherName->value->value.utf8string->length, &ret))
        return ((void *)0);
    break;
    case 1209:
      if (gen->d.otherName->value->type != 12 || !x509v3_add_len_value_uchar("othername: XmppAddr", gen->d.otherName->value->value.utf8string->data, gen->d.otherName->value->value.utf8string->length, &ret))
        return ((void *)0);
    break;
    case 1210:
      if (gen->d.otherName->value->type != 22 || !x509v3_add_len_value_uchar("othername: SRVName", gen->d.otherName->value->value.ia5string->data, gen->d.otherName->value->value.ia5string->length, &ret))
        return ((void *)0);
    break;
    case 649:
      if (gen->d.otherName->value->type != 12 || !x509v3_add_len_value_uchar("othername: UPN", gen->d.otherName->value->value.utf8string->data, gen->d.otherName->value->value.utf8string->length, &ret))
        return ((void *)0);
    break;
    case 1211:
      if (gen->d.otherName->value->type != 12 || !x509v3_add_len_value_uchar("othername: NAIRealm", gen->d.otherName->value->value.utf8string->data, gen->d.otherName->value->value.utf8string->length, &ret))
        return ((void *)0);
    break;
    default:
      if (OBJ_obj2txt(oline, (sizeof((oline))), gen->d.otherName->type_id, 0) > 0)
        snprintf(othername, (sizeof((othername))), "othername: %s", oline);
      else
        OPENSSL_strlcpy(othername, "othername", (sizeof((othername))));
    if (gen->d.otherName->value->type == 22) {
      if (x509v3_add_len_value_uchar(othername, gen->d.otherName->value->value.ia5string->data, gen->d.otherName->value->value.ia5string->length, &ret))
        return ret;
    }
    if (gen->d.otherName->value->type == 12) {
      if (x509v3_add_len_value_uchar(othername, gen->d.otherName->value->value.utf8string->data, gen->d.otherName->value->value.utf8string->length, &ret))
        return ret;
    }
    if (!X509V3_add_value(othername, "<unsupported>", &ret))
      return ((void *)0);
    break;
    }
  break;
  case 3:
    if (!X509V3_add_value("X400Name", "<unsupported>", &ret))
      return ((void *)0);
  break;
  case 5:
    if (!X509V3_add_value("EdiPartyName", "<unsupported>", &ret))
      return ((void *)0);
  break;
  case 1:
    if (!x509v3_add_len_value_uchar("email", gen->d.ia5->data, gen->d.ia5->length, &ret))
      return ((void *)0);
  break;
  case 2:
    if (!x509v3_add_len_value_uchar("DNS", gen->d.ia5->data, gen->d.ia5->length, &ret))
      return ((void *)0);
  break;
  case 6:
    if (!x509v3_add_len_value_uchar("URI", gen->d.ia5->data, gen->d.ia5->length, &ret))
      return ((void *)0);
  break;
  case 4:
    if (X509_NAME_oneline(gen->d.dirn, oline, (sizeof((oline)))) == ((void *)0) || !X509V3_add_value("DirName", oline, &ret))
      return ((void *)0);
  break;
  case 7:
    tmp = ossl_ipaddr_to_asc(gen->d.ip->data, gen->d.ip->length);
  if (tmp == ((void *)0) || !X509V3_add_value("IP Address", tmp, &ret))
    ret = ((void *)0);
  CRYPTO_free(tmp, "crypto/x509/v3_san.c", 203);
  break;
  case 8:
    i2t_ASN1_OBJECT(oline, 256, gen->d.rid);
  if (!X509V3_add_value("Registered ID", oline, &ret))
    return ((void *)0);
  break;
  }
  return ret;
}

c_fn int GENERAL_NAME_print(BIO * out, GENERAL_NAME * gen) {
  char * tmp;
  int nid;
  switch (gen->type) {
  case 0:
    nid = OBJ_obj2nid(gen->d.otherName->type_id);
  if ((nid == 1210 && gen->d.otherName->value->type != 22) || (nid != 1210 && gen->d.otherName->value->type != 12)) {
    BIO_printf(out, "othername:<unsupported>");
    break;
  }
  switch (nid) {
  case 1208:
    BIO_printf(out, "othername:SmtpUTF8Mailbox:%.*s", gen->d.otherName->value->value.utf8string->length, gen->d.otherName->value->value.utf8string->length ? gen->d.otherName->value->value.utf8string->data : (const unsigned char *)"");
  break;
  case 1209:
    BIO_printf(out, "othername:XmppAddr:%.*s", gen->d.otherName->value->value.utf8string->length, gen->d.otherName->value->value.utf8string->length ? gen->d.otherName->value->value.utf8string->data : (const unsigned char *)"");
  break;
  case 1210:
    BIO_printf(out, "othername:SRVName:%.*s", gen->d.otherName->value->value.ia5string->length, gen->d.otherName->value->value.ia5string->length ? gen->d.otherName->value->value.ia5string->data : (const unsigned char *)"");
  break;
  case 649:
    BIO_printf(out, "othername:UPN:%.*s", gen->d.otherName->value->value.utf8string->length, gen->d.otherName->value->value.utf8string->length ? gen->d.otherName->value->value.utf8string->data : (const unsigned char *)"");
  break;
  case 1211:
    BIO_printf(out, "othername:NAIRealm:%.*s", gen->d.otherName->value->value.utf8string->length, gen->d.otherName->value->value.utf8string->length ? gen->d.otherName->value->value.utf8string->data : (const unsigned char *)"");
  break;
  default:
    BIO_printf(out, "othername:<unsupported>");
  break;
  }
  break;
  case 3:
    BIO_printf(out, "X400Name:<unsupported>");
  break;
  case 5:
    BIO_printf(out, "EdiPartyName:<unsupported>");
  break;
  case 1:
    BIO_printf(out, "email:");
  ASN1_STRING_print(out, gen->d.ia5);
  break;
  case 2:
    BIO_printf(out, "DNS:");
  ASN1_STRING_print(out, gen->d.ia5);
  break;
  case 6:
    BIO_printf(out, "URI:");
  ASN1_STRING_print(out, gen->d.ia5);
  break;
  case 4:
    BIO_printf(out, "DirName:");
  X509_NAME_print_ex(out, gen->d.dirn, 0, ((1 | 2 | 4 | 16 | 256 | 512) | 8 | (2 << 16) | (1 << 23) | 0));
  break;
  case 7:
    tmp = ossl_ipaddr_to_asc(gen->d.ip->data, gen->d.ip->length);
  if (tmp == ((void *)0))
    return 0;
  BIO_printf(out, "IP Address:%s", tmp);
  CRYPTO_free(tmp, "crypto/x509/v3_san.c", 308);
  break;
  case 8:
    BIO_printf(out, "Registered ID:");
  i2a_ASN1_OBJECT(out, gen->d.rid);
  break;
  }
  return 1;
}

c_fn static void * v2i_issuer_alt(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  const int num = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval));
  GENERAL_NAMES * gens = ((struct stack_st_GENERAL_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_GENERAL_NAME_compfunc_type(((void *)0)), (num)), sk_GENERAL_NAME_cmpfunc_thunk), sk_GENERAL_NAME_copyfunc_thunk), sk_GENERAL_NAME_freefunc_thunk));
  int i;
  if (gens == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 328, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < num; i++) {
    CONF_VALUE * cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if (!ossl_v3_name_cmp(cnf->name, "issuer") && cnf->value && strcmp(cnf->value, "copy") == 0) {
      if (!copy_issuer(ctx, gens))
        goto err;
    } else {
      GENERAL_NAME * gen = v2i_GENERAL_NAME(method, ctx, cnf);
      if (gen == ((void *)0))
        goto err;
      OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_type(gen));
    }
  }
  return gens;
  err:
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  return ((void *)0);
}

c_fn static int copy_issuer(X509V3_CTX * ctx, GENERAL_NAMES * gens) {
  GENERAL_NAMES * ialt = ((void *)0);
  GENERAL_NAME * gen;
  const X509_EXTENSION * ext;
  int i;
  int num;
  if (ctx != ((void *)0) && (ctx->flags & 1) != 0)
    return 1;
  if (!ctx || !ctx->issuer_cert) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 364, __func__), ERR_set_error)((34), (127), ((void *)0));
    goto err;
  }
  i = X509_get_ext_by_NID(ctx->issuer_cert, 85, -1);
  if (i < 0)
    return 1;
  if ((ext = X509_get_ext(ctx->issuer_cert, i)) == ((void *)0) || (ialt = X509V3_EXT_d2i(ext)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 372, __func__), ERR_set_error)((34), (126), ((void *)0));
    goto err;
  }
  num = OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(ialt));
  if (!OPENSSL_sk_reserve(ossl_check_GENERAL_NAME_sk_type(gens), (num))) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 378, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; i < num; i++) {
    gen = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(ialt), (i)));
    OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_type(gen));
  }
  OPENSSL_sk_free(ossl_check_GENERAL_NAME_sk_type(ialt));
  return 1;
  err:
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(ialt), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  return 0;
}

c_fn static void * v2i_subject_alt(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  GENERAL_NAMES * gens;
  CONF_VALUE * cnf;
  const int num = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval));
  int i;
  gens = ((struct stack_st_GENERAL_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_GENERAL_NAME_compfunc_type(((void *)0)), (num)), sk_GENERAL_NAME_cmpfunc_thunk), sk_GENERAL_NAME_copyfunc_thunk), sk_GENERAL_NAME_freefunc_thunk));
  if (gens == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 406, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < num; i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if (ossl_v3_name_cmp(cnf->name, "email") == 0 && cnf->value && strcmp(cnf->value, "copy") == 0) {
      if (!copy_email(ctx, gens, 0))
        goto err;
    } else
      if (ossl_v3_name_cmp(cnf->name, "email") == 0 && cnf->value && strcmp(cnf->value, "move") == 0) {
        if (!copy_email(ctx, gens, 1))
          goto err;
      } else {
        GENERAL_NAME * gen;
        if ((gen = v2i_GENERAL_NAME(method, ctx, cnf)) == ((void *)0))
          goto err;
        OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_type(gen));
      }
  }
  return gens;
  err:
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  return ((void *)0);
}

c_fn static int copy_email(X509V3_CTX * ctx, GENERAL_NAMES * gens, int move_p) {
  const X509_NAME * nm;
  ASN1_IA5STRING * email = ((void *)0);
  X509_NAME_ENTRY * ne;
  GENERAL_NAME * gen = ((void *)0);
  int i = -1;
  if (ctx != ((void *)0) && (ctx->flags & 1) != 0)
    return 1;
  if (ctx == ((void *)0) || (ctx->subject_cert == ((void *)0) && ctx->subject_req == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 449, __func__), ERR_set_error)((34), (125), ((void *)0));
    return 0;
  }
  nm = ctx->subject_cert != ((void *)0) ? X509_get_subject_name(ctx->subject_cert) : X509_REQ_get_subject_name(ctx->subject_req);
  while ((i = X509_NAME_get_index_by_NID(nm, 48, i)) >= 0) {
    if (move_p) {
      return 0;
    }
    ne = (X509_NAME_ENTRY *)X509_NAME_get_entry(nm, i);
    email = ASN1_STRING_dup(X509_NAME_ENTRY_get_data(ne));
    if (email == ((void *)0) || (gen = GENERAL_NAME_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 471, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    gen->d.ia5 = email;
    email = ((void *)0);
    gen->type = 1;
    if (!OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_type(gen))) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 478, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    gen = ((void *)0);
  }
  return 1;
  err:
  GENERAL_NAME_free(gen);
  ASN1_IA5STRING_free(email);
  return 0;
}

c_fn GENERAL_NAMES * v2i_GENERAL_NAMES(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, struct stack_st_CONF_VALUE * nval) {
  GENERAL_NAME * gen;
  GENERAL_NAMES * gens;
  CONF_VALUE * cnf;
  const int num = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval));
  int i;
  gens = ((struct stack_st_GENERAL_NAME *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_reserve(ossl_check_GENERAL_NAME_compfunc_type(((void *)0)), (num)), sk_GENERAL_NAME_cmpfunc_thunk), sk_GENERAL_NAME_copyfunc_thunk), sk_GENERAL_NAME_freefunc_thunk));
  if (gens == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 503, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  for (i = 0; i < num; i++) {
    cnf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if ((gen = v2i_GENERAL_NAME(method, ctx, cnf)) == ((void *)0))
      goto err;
    OPENSSL_sk_push(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_type(gen));
  }
  return gens;
  err:
  OPENSSL_sk_pop_free(ossl_check_GENERAL_NAME_sk_type(gens), ossl_check_GENERAL_NAME_freefunc_type(GENERAL_NAME_free));
  return ((void *)0);
}

c_fn GENERAL_NAME * v2i_GENERAL_NAME(const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, CONF_VALUE * cnf) {
  return v2i_GENERAL_NAME_ex(((void *)0), method, ctx, cnf, 0);
}

c_fn GENERAL_NAME * a2i_GENERAL_NAME(GENERAL_NAME * out, const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, int gen_type, const char * value, int is_nc) {
  char is_string = 0;
  GENERAL_NAME * gen = ((void *)0);
  if (!value) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 534, __func__), ERR_set_error)((34), (124), ((void *)0));
    return ((void *)0);
  }
  gen = GENERAL_NAME_new();
  if (gen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 540, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  switch (gen_type) {
  case 6:
  case 1:
  case 2:
    is_string = 1;
  break;
  case 8:
    {
      ASN1_OBJECT * obj;
      if ((obj = OBJ_txt2obj(value, 0)) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 554, __func__), ERR_set_error)(34, 119, "value=%s", value);
        goto err;
      }
      gen->d.rid = obj;
    }
  break;
  case 7:
    if (is_nc)
      gen->d.ip = a2i_IPADDRESS_NC(value);
    else
      gen->d.ip = a2i_IPADDRESS(value);
  if (gen->d.ip == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 567, __func__), ERR_set_error)(34, 118, "value=%s", value);
    goto err;
  }
  break;
  case 4:
    if (!do_dirname(gen, value, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 575, __func__), ERR_set_error)((34), (149), ((void *)0));
      goto err;
    }
  break;
  case 0:
    if (!do_othername(gen, value, ctx)) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 582, __func__), ERR_set_error)((34), (147), ((void *)0));
      goto err;
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 587, __func__), ERR_set_error)((34), (167), ((void *)0));
  goto err;
  }
  if (is_string) {
    if ((gen->d.ia5 = ASN1_IA5STRING_new()) == ((void *)0) || !ossl_asn1_string_set1_string(gen->d.ia5, value)) {
      ASN1_IA5STRING_free(gen->d.ia5);
      gen->d.ia5 = ((void *)0);
      (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 596, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  gen->type = gen_type;
  if (out != ((void *)0)) {
    GENERAL_NAME old = *out;
    *out = *gen;
    *gen = old;
    GENERAL_NAME_free(gen);
    return out;
  }
  return gen;
  err:
  GENERAL_NAME_free(gen);
  return ((void *)0);
}

c_fn GENERAL_NAME * v2i_GENERAL_NAME_ex(GENERAL_NAME * out, const X509V3_EXT_METHOD * method, X509V3_CTX * ctx, CONF_VALUE * cnf, int is_nc) {
  int type;
  char * name;
  char * value;
  name = cnf->name;
  value = cnf->value;
  if (!value) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 630, __func__), ERR_set_error)((34), (124), ((void *)0));
    return ((void *)0);
  }
  if (!ossl_v3_name_cmp(name, "email"))
    type = 1;
  else
    if (!ossl_v3_name_cmp(name, "URI"))
      type = 6;
    else
      if (!ossl_v3_name_cmp(name, "DNS"))
        type = 2;
      else
        if (!ossl_v3_name_cmp(name, "RID"))
          type = 8;
        else
          if (!ossl_v3_name_cmp(name, "IP"))
            type = 7;
          else
            if (!ossl_v3_name_cmp(name, "dirName"))
              type = 4;
            else
              if (!ossl_v3_name_cmp(name, "otherName"))
                type = 0;
              else {
                (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 649, __func__), ERR_set_error)(34, 117, "name=%s", name);
                return ((void *)0);
              }
  return a2i_GENERAL_NAME(out, method, ctx, type, value, is_nc);
}

c_fn static int do_othername(GENERAL_NAME * gen, const char * value, X509V3_CTX * ctx) {
  char * objtmp = ((void *)0);
  const char * p;
  size_t objlen;
  if ((p = strchr(value, ';')) == ((void *)0))
    return 0;
  if ((gen->d.otherName = OTHERNAME_new()) == ((void *)0))
    return 0;
  ASN1_TYPE_free(gen->d.otherName->value);
  if ((gen->d.otherName->value = ASN1_generate_v3(p + 1, ctx)) == ((void *)0))
    goto err;
  objlen = p - value;
  objtmp = CRYPTO_strndup(value, objlen, "crypto/x509/v3_san.c", 675);
  if (objtmp == ((void *)0))
    goto err;
  gen->d.otherName->type_id = OBJ_txt2obj(objtmp, 0);
  CRYPTO_free(objtmp, "crypto/x509/v3_san.c", 679);
  if (!gen->d.otherName->type_id)
    goto err;
  return 1;
  err:
  OTHERNAME_free(gen->d.otherName);
  gen->d.otherName = ((void *)0);
  return 0;
}

c_fn static int do_dirname(GENERAL_NAME * gen, const char * value, X509V3_CTX * ctx) {
  int ret = 0;
  struct stack_st_CONF_VALUE * sk = ((void *)0);
  X509_NAME * nm;
  if ((nm = X509_NAME_new()) == ((void *)0))
    goto err;
  sk = X509V3_get_section(ctx, value);
  if (!sk) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_san.c", 700, __func__), ERR_set_error)(34, 150, "section=%s", value);
    goto err;
  }
  ret = X509V3_NAME_from_section(nm, sk, (4096 | 1));
  if (!ret)
    goto err;
  gen->d.dirn = nm;
  err:
  if (ret == 0)
    X509_NAME_free(nm);
  X509V3_section_free(ctx, sk);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3San
