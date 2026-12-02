import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Conf

open C99

c_tu_begin sourceTU "crypto/x509/v3_conf.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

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

c_proto unsigned char * OPENSSL_hexstr2buf(const char * str, long * buflen);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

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

c_proto extern int i2d_ASN1_TYPE(const ASN1_TYPE * a, unsigned char * * out);

c_fwd struct stack_st_ASN1_OBJECT;

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto ASN1_TYPE * ASN1_generate_v3(const char * str, X509V3_CTX * cnf);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_fwd union lh_CONF_VALUE_dummy;

c_union lh_CONF_VALUE_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_CONF_VALUE {
  union lh_CONF_VALUE_dummy dummy;
};

c_fwd struct conf_method_st;

c_typedef struct conf_method_st CONF_METHOD;

c_struct conf_method_st {
  const char * name;
  CONF * (*create)(CONF_METHOD *);
  int (*init)(CONF *);
  int (*destroy)(CONF *);
  int (*destroy_data)(CONF *);
  int (*load_bio)(CONF *, BIO *, long *);
  int (*dump)(const CONF *, BIO *);
  int (*is_number)(const CONF *, char);
  int (*to_int)(const CONF *, char);
  int (*load)(CONF *, const char *, long *);
};

c_struct conf_st {
  CONF_METHOD * meth;
  void * meth_data;
  struct lhash_st_CONF_VALUE * data;
  int flag_dollarid;
  int flag_abspath;
  char * includedir;
  OSSL_LIB_CTX * libctx;
};

c_proto void CONF_set_nconf(CONF * conf, struct lhash_st_CONF_VALUE * hash);

c_proto struct stack_st_CONF_VALUE * CONF_get_section(struct lhash_st_CONF_VALUE * conf, const char * section);

c_proto char * CONF_get_string(struct lhash_st_CONF_VALUE * conf, const char * group, const char * name);

c_proto CONF * NCONF_new(CONF_METHOD * meth);

c_proto void NCONF_free(CONF * conf);

c_proto struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section);

c_proto char * NCONF_get_string(const CONF * conf, const char * group, const char * name);

c_proto const char * OBJ_nid2sn(int n);

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_proto int OBJ_sn2nid(const char * s);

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

c_typedef void (*sk_X509_EXTENSION_freefunc)(X509_EXTENSION *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_EXTENSION_freefunc_type(sk_X509_EXTENSION_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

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

c_proto extern void X509_ATTRIBUTE_free(X509_ATTRIBUTE * a);

c_proto extern void X509_EXTENSION_free(X509_EXTENSION * a);

c_proto extern const ASN1_ITEM * X509_EXTENSIONS_it(void);

c_proto int * X509_REQ_get_extension_nids(void);

c_proto X509_ATTRIBUTE * X509_REQ_delete_attr(X509_REQ * req, int loc);

c_proto int X509_REQ_add1_attr_by_NID(X509_REQ * req, int nid, int type, const unsigned char * bytes, int len);

c_proto int X509v3_get_ext_by_OBJ(const struct stack_st_X509_EXTENSION * x, const ASN1_OBJECT * obj, int lastpos);

c_proto X509_EXTENSION * X509v3_delete_ext(struct stack_st_X509_EXTENSION * x, int loc);

c_proto struct stack_st_X509_EXTENSION * X509v3_add_ext(struct stack_st_X509_EXTENSION * * x, const X509_EXTENSION * ex, int loc);

c_proto X509_EXTENSION * X509_EXTENSION_create_by_NID(X509_EXTENSION * * ex, int nid, int crit, ASN1_OCTET_STRING * data);

c_proto X509_EXTENSION * X509_EXTENSION_create_by_OBJ(X509_EXTENSION * * ex, const ASN1_OBJECT * obj, int crit, ASN1_OCTET_STRING * data);

c_proto const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex);

c_proto int X509at_get_attr_by_NID(const struct stack_st_X509_ATTRIBUTE * x, int nid, int lastpos);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto void X509V3_conf_free(CONF_VALUE * val);

c_proto X509_EXTENSION * X509V3_EXT_nconf_nid(CONF * conf, X509V3_CTX * ctx, int ext_nid, const char * value);

c_proto X509_EXTENSION * X509V3_EXT_nconf(CONF * conf, X509V3_CTX * ctx, const char * name, const char * value);

c_proto int X509V3_EXT_add_nconf_sk(CONF * conf, X509V3_CTX * ctx, const char * section, struct stack_st_X509_EXTENSION * * sk);

c_proto int X509V3_EXT_add_nconf(CONF * conf, X509V3_CTX * ctx, const char * section, X509 * cert);

c_proto int X509V3_EXT_REQ_add_nconf(CONF * conf, X509V3_CTX * ctx, const char * section, X509_REQ * req);

c_proto int X509V3_EXT_CRL_add_nconf(CONF * conf, X509V3_CTX * ctx, const char * section, X509_CRL * crl);

c_proto void X509V3_set_nconf(X509V3_CTX * ctx, CONF * conf);

c_proto void X509V3_set_ctx(X509V3_CTX * ctx, X509 * issuer, X509 * subject, X509_REQ * req, X509_CRL * crl, int flags);

c_proto const X509V3_EXT_METHOD * X509V3_EXT_get_nid(int nid);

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

c_proto struct stack_st_X509_EXTENSION * ossl_x509_req_get1_extensions_by_nid(const X509_REQ * req, int nid);

c_proto static int v3_check_critical(const char * * value);

c_proto static int v3_check_generic(const char * * value);

c_proto static X509_EXTENSION * do_ext_nconf(CONF * conf, X509V3_CTX * ctx, int ext_nid, int crit, const char * value);

c_proto static X509_EXTENSION * v3_generic_extension(const char * ext, const char * value, int crit, int type, X509V3_CTX * ctx);

c_proto static char * conf_lhash_get_string(void * db, const char * section, const char * value);

c_proto static struct stack_st_CONF_VALUE * conf_lhash_get_section(void * db, const char * section);

c_proto static X509_EXTENSION * do_ext_i2d(const X509V3_EXT_METHOD * method, int ext_nid, int crit, void * ext_struc);

c_proto static unsigned char * generic_asn1(const char * value, X509V3_CTX * ctx, long * ext_len);

c_fn static X509_EXTENSION * X509V3_EXT_nconf_int(CONF * conf, X509V3_CTX * ctx, const char * section, const char * name, const char * value) {
  int crit;
  int ext_type;
  X509_EXTENSION * ret;
  crit = v3_check_critical(&value);
  if ((ext_type = v3_check_generic(&value)))
    return v3_generic_extension(name, value, crit, ext_type, ctx);
  ret = do_ext_nconf(conf, ctx, OBJ_sn2nid(name), crit, value);
  if (!ret) {
    if (section != ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 48, __func__), ERR_set_error)(34, 128, "section=%s, name=%s, value=%s", section, name, value);
    else
      (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 52, __func__), ERR_set_error)(34, 128, "name=%s, value=%s", name, value);
  }
  return ret;
}

c_fn X509_EXTENSION * X509V3_EXT_nconf(CONF * conf, X509V3_CTX * ctx, const char * name, const char * value) {
  X509V3_CTX tmpctx;
  if (ctx == ((void *)0)) {
    X509V3_set_ctx(&tmpctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0), 0);
    X509V3_set_nconf(&tmpctx, conf);
  }
  return X509V3_EXT_nconf_int(conf, ctx ? ctx : &tmpctx, ((void *)0), name, value);
}

c_fn X509_EXTENSION * X509V3_EXT_nconf_nid(CONF * conf, X509V3_CTX * ctx, int ext_nid, const char * value) {
  int crit;
  int ext_type;
  X509V3_CTX tmpctx;
  if (ctx == ((void *)0)) {
    X509V3_set_ctx(&tmpctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0), 0);
    X509V3_set_nconf(&tmpctx, conf);
  }
  crit = v3_check_critical(&value);
  if ((ext_type = v3_check_generic(&value)))
    return v3_generic_extension(OBJ_nid2sn(ext_nid), value, crit, ext_type, ctx ? ctx : &tmpctx);
  return do_ext_nconf(conf, ctx ? ctx : &tmpctx, ext_nid, crit, value);
}

c_fn static X509_EXTENSION * do_ext_nconf(CONF * conf, X509V3_CTX * ctx, int ext_nid, int crit, const char * value) {
  const X509V3_EXT_METHOD * method;
  X509_EXTENSION * ext;
  struct stack_st_CONF_VALUE * nval;
  void * ext_struc;
  if (ext_nid == 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 101, __func__), ERR_set_error)((34), (130), ((void *)0));
    return ((void *)0);
  }
  if ((method = X509V3_EXT_get_nid(ext_nid)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 105, __func__), ERR_set_error)((34), (129), ((void *)0));
    return ((void *)0);
  }
  if (method->v2i) {
    if (*value == '@')
      nval = NCONF_get_section(conf, value + 1);
    else
      nval = X509V3_parse_list(value);
    if (nval == ((void *)0) || OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)) <= 0) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 115, __func__), ERR_set_error)(34, 105, "name=%s,section=%s", OBJ_nid2sn(ext_nid), value);
      if (*value != '@')
        OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(nval), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
      return ((void *)0);
    }
    ext_struc = method->v2i(method, ctx, nval);
    if (*value != '@')
      OPENSSL_sk_pop_free(ossl_check_CONF_VALUE_sk_type(nval), ossl_check_CONF_VALUE_freefunc_type(X509V3_conf_free));
    if (!ext_struc)
      return ((void *)0);
  } else
    if (method->s2i) {
      if ((ext_struc = method->s2i(method, ctx, value)) == ((void *)0))
        return ((void *)0);
    } else
      if (method->r2i) {
        if (!ctx->db || !ctx->db_meth) {
          (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 131, __func__), ERR_set_error)((34), (136), ((void *)0));
          return ((void *)0);
        }
        if ((ext_struc = method->r2i(method, ctx, value)) == ((void *)0))
          return ((void *)0);
      } else {
        (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 137, __func__), ERR_set_error)(34, 103, "name=%s", OBJ_nid2sn(ext_nid));
        return ((void *)0);
      }
  ext = do_ext_i2d(method, ext_nid, crit, ext_struc);
  if (method->it)
    ASN1_item_free(ext_struc, (method->it()));
  else
    method->ext_free(ext_struc);
  return ext;
}

c_fn static X509_EXTENSION * do_ext_i2d(const X509V3_EXT_METHOD * method, int ext_nid, int crit, void * ext_struc) {
  unsigned char * ext_der = ((void *)0);
  int ext_len;
  ASN1_OCTET_STRING * ext_oct = ((void *)0);
  X509_EXTENSION * ext;
  if (method->it) {
    ext_der = ((void *)0);
    ext_len = ASN1_item_i2d(ext_struc, &ext_der, (method->it()));
    if (ext_len < 0) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 163, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
  } else {
    unsigned char * p;
    ext_len = method->i2d(ext_struc, ((void *)0));
    if (ext_len <= 0) {
      (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 171, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if ((ext_der = CRYPTO_malloc(ext_len, "crypto/x509/v3_conf.c", 174)) == ((void *)0))
      goto err;
    p = ext_der;
    method->i2d(ext_struc, &p);
  }
  if ((ext_oct = ASN1_OCTET_STRING_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 180, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ext_oct->data = ext_der;
  ext_der = ((void *)0);
  ext_oct->length = ext_len;
  ext = X509_EXTENSION_create_by_NID(((void *)0), ext_nid, crit, ext_oct);
  if (!ext) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 189, __func__), ERR_set_error)((34), ((34 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ASN1_OCTET_STRING_free(ext_oct);
  return ext;
  err:
  CRYPTO_free(ext_der, "crypto/x509/v3_conf.c", 197);
  ASN1_OCTET_STRING_free(ext_oct);
  return ((void *)0);
}

c_fn X509_EXTENSION * X509V3_EXT_i2d(int ext_nid, int crit, void * ext_struc) {
  const X509V3_EXT_METHOD * method;
  if ((method = X509V3_EXT_get_nid(ext_nid)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 209, __func__), ERR_set_error)((34), (129), ((void *)0));
    return ((void *)0);
  }
  return do_ext_i2d(method, ext_nid, crit, ext_struc);
}

c_fn static int v3_check_critical(const char * * value) {
  const char * p = *value;
  if (!((strncmp(p, "critical,", (sizeof(("critical,"))) - 1) == 0) ? ((p) += (sizeof(("critical,"))) - 1, 1) : 0))
    return 0;
  while ((ossl_ctype_check((*p), 8)))
    p++;
  *value = p;
  return 1;
}

c_fn static int v3_check_generic(const char * * value) {
  int gen_type = 0;
  const char * p = *value;
  if (((strncmp(p, "DER:", (sizeof(("DER:"))) - 1) == 0) ? ((p) += (sizeof(("DER:"))) - 1, 1) : 0)) {
    gen_type = 1;
  } else
    if (((strncmp(p, "ASN1:", (sizeof(("ASN1:"))) - 1) == 0) ? ((p) += (sizeof(("ASN1:"))) - 1, 1) : 0)) {
      gen_type = 2;
    } else
      return 0;
  while ((ossl_ctype_check((*p), 8)))
    p++;
  *value = p;
  return gen_type;
}

c_fn static X509_EXTENSION * v3_generic_extension(const char * ext, const char * value, int crit, int gen_type, X509V3_CTX * ctx) {
  unsigned char * ext_der = ((void *)0);
  long ext_len = 0;
  ASN1_OBJECT * obj = ((void *)0);
  ASN1_OCTET_STRING * oct = ((void *)0);
  X509_EXTENSION * extension = ((void *)0);
  if ((obj = OBJ_txt2obj(ext, 0)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 259, __func__), ERR_set_error)(34, 115, "name=%s", ext);
    goto err;
  }
  if (gen_type == 1)
    ext_der = OPENSSL_hexstr2buf(value, &ext_len);
  else
    if (gen_type == 2)
      ext_der = generic_asn1(value, ctx, &ext_len);
  if (ext_der == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 270, __func__), ERR_set_error)(34, 116, "value=%s", value);
    goto err;
  }
  if ((oct = ASN1_OCTET_STRING_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 276, __func__), ERR_set_error)((34), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  oct->data = ext_der;
  oct->length = ext_len;
  ext_der = ((void *)0);
  extension = X509_EXTENSION_create_by_OBJ(((void *)0), obj, crit, oct);
  err:
  ASN1_OBJECT_free(obj);
  ASN1_OCTET_STRING_free(oct);
  CRYPTO_free(ext_der, "crypto/x509/v3_conf.c", 289);
  return extension;
}

c_fn static unsigned char * generic_asn1(const char * value, X509V3_CTX * ctx, long * ext_len) {
  ASN1_TYPE * typ;
  unsigned char * ext_der = ((void *)0);
  typ = ASN1_generate_v3(value, ctx);
  if (typ == ((void *)0))
    return ((void *)0);
  *ext_len = i2d_ASN1_TYPE(typ, &ext_der);
  ASN1_TYPE_free(typ);
  return ext_der;
}

c_fn static void delete_ext(struct stack_st_X509_EXTENSION * sk, X509_EXTENSION * dext) {
  int idx;
  const ASN1_OBJECT * obj;
  obj = X509_EXTENSION_get_object(dext);
  while ((idx = X509v3_get_ext_by_OBJ(sk, obj, -1)) >= 0)
    X509_EXTENSION_free(X509v3_delete_ext(sk, idx));
}

c_fn int X509V3_EXT_add_nconf_sk(CONF * conf, X509V3_CTX * ctx, const char * section, struct stack_st_X509_EXTENSION * * sk) {
  X509_EXTENSION * ext;
  struct stack_st_CONF_VALUE * nval;
  const CONF_VALUE * val;
  int i;
  int akid = -1;
  int skid = -1;
  X509V3_CTX tmpctx;
  if (ctx == ((void *)0)) {
    X509V3_set_ctx(&tmpctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0), 0);
    X509V3_set_nconf(&tmpctx, conf);
    ctx = &tmpctx;
  }
  if ((nval = NCONF_get_section(conf, section)) == ((void *)0))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); i++) {
    val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if (strcmp(val->name, "authorityKeyIdentifier") == 0)
      akid = i;
    else
      if (strcmp(val->name, "subjectKeyIdentifier") == 0)
        skid = i;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(nval)); i++) {
    val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (i)));
    if (skid > akid && akid >= 0) {
      if (i == akid)
        val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (skid)));
      else
        if (i == skid)
          val = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(nval), (akid)));
    }
    if ((ext = X509V3_EXT_nconf_int(conf, ctx, val->section, val->name, val->value)) == ((void *)0))
      return 0;
    if (sk != ((void *)0)) {
      if (ctx->flags == 2)
        delete_ext(*sk, ext);
      if (X509v3_add_ext(sk, ext, -1) == ((void *)0)) {
        X509_EXTENSION_free(ext);
        return 0;
      }
    }
    X509_EXTENSION_free(ext);
  }
  if (sk != ((void *)0) && OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(*sk)) == 0) {
    OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(*sk));
    *sk = ((void *)0);
  }
  return 1;
}

c_fn int X509V3_EXT_add_nconf(CONF * conf, X509V3_CTX * ctx, const char * section, X509 * cert) {
  struct stack_st_X509_EXTENSION * * sk = ((void *)0);
  if (cert != ((void *)0))
    sk = &cert->cert_info.extensions;
  return X509V3_EXT_add_nconf_sk(conf, ctx, section, sk);
}

c_fn int X509V3_EXT_CRL_add_nconf(CONF * conf, X509V3_CTX * ctx, const char * section, X509_CRL * crl) {
  struct stack_st_X509_EXTENSION * * sk = ((void *)0);
  if (crl != ((void *)0))
    sk = &crl->crl.extensions;
  return X509V3_EXT_add_nconf_sk(conf, ctx, section, sk);
}

c_fn static int update_req_extensions(X509_REQ * req, int * pnid, struct stack_st_X509_EXTENSION * exts) {
  unsigned char * ext = ((void *)0);
  int ret = 0;
  int loc = -1;
  int extlen = 0;
  if (pnid == ((void *)0) || *pnid == 0)
    if ((pnid = X509_REQ_get_extension_nids()) == ((void *)0))
      return 0;
  loc = X509at_get_attr_by_NID(req->req_info.attributes, *pnid, -1);
  if (exts != ((void *)0)) {
    extlen = ASN1_item_i2d((const ASN1_VALUE *)exts, &ext, (X509_EXTENSIONS_it()));
    if (extlen <= 0)
      return ret;
  }
  if (loc != -1) {
    X509_ATTRIBUTE * att = X509_REQ_delete_attr(req, loc);
    if (att == ((void *)0))
      goto end;
    X509_ATTRIBUTE_free(att);
  }
  if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)) > 0)
    ret = X509_REQ_add1_attr_by_NID(req, *pnid, 16, ext, extlen);
  else
    ret = 1;
  end:
  CRYPTO_free(ext, "crypto/x509/v3_conf.c", 433);
  return ret;
}

c_fn int X509V3_EXT_REQ_add_nconf(CONF * conf, X509V3_CTX * ctx, const char * section, X509_REQ * req) {
  struct stack_st_X509_EXTENSION * exts = ((void *)0);
  int ret;
  int * pnid = ((void *)0);
  if (req != ((void *)0)) {
    for (pnid = X509_REQ_get_extension_nids(); *pnid != 0; pnid++) {
      exts = ossl_x509_req_get1_extensions_by_nid(req, *pnid);
      if (OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(exts)) > 0)
        break;
      OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(exts));
      exts = ((void *)0);
    }
  }
  ret = X509V3_EXT_add_nconf_sk(conf, ctx, section, &exts);
  if (ret && req != ((void *)0))
    ret = update_req_extensions(req, pnid, exts);
  OPENSSL_sk_pop_free(ossl_check_X509_EXTENSION_sk_type(exts), ossl_check_X509_EXTENSION_freefunc_type(X509_EXTENSION_free));
  return ret;
}

c_fn char * X509V3_get_string(X509V3_CTX * ctx, const char * name, const char * section) {
  if (!ctx->db || !ctx->db_meth || !ctx->db_meth->get_string) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 474, __func__), ERR_set_error)((34), (148), ((void *)0));
    return ((void *)0);
  }
  return ctx->db_meth->get_string(ctx->db, name, section);
}

c_fn struct stack_st_CONF_VALUE * X509V3_get_section(X509V3_CTX * ctx, const char * section) {
  if (!ctx->db || !ctx->db_meth || !ctx->db_meth->get_section) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 483, __func__), ERR_set_error)((34), (148), ((void *)0));
    return ((void *)0);
  }
  return ctx->db_meth->get_section(ctx->db, section);
}

c_fn void X509V3_string_free(X509V3_CTX * ctx, char * str) {
  if (!str)
    return;
  if (ctx->db_meth->free_string)
    ctx->db_meth->free_string(ctx->db, str);
}

c_fn void X509V3_section_free(X509V3_CTX * ctx, struct stack_st_CONF_VALUE * section) {
  if (!section)
    return;
  if (ctx->db_meth->free_section)
    ctx->db_meth->free_section(ctx->db, section);
}

c_fn static char * nconf_get_string(void * db, const char * section, const char * value) {
  return NCONF_get_string(db, section, value);
}

c_fn static struct stack_st_CONF_VALUE * nconf_get_section(void * db, const char * section) {
  return NCONF_get_section(db, section);
}

c_global static X509V3_CONF_METHOD nconf_method = { nconf_get_string, nconf_get_section, ((void *)0), ((void *)0) };

c_fn void X509V3_set_nconf(X509V3_CTX * ctx, CONF * conf) {
  if (ctx == ((void *)0))
    return;
  ctx->db_meth = &nconf_method;
  ctx->db = conf;
}

c_fn void X509V3_set_ctx(X509V3_CTX * ctx, X509 * issuer, X509 * subject, X509_REQ * req, X509_CRL * crl, int flags) {
  if (ctx == ((void *)0))
    return;
  ctx->flags = flags;
  ctx->issuer_cert = issuer;
  ctx->subject_cert = subject;
  ctx->subject_req = req;
  ctx->crl = crl;
  ctx->db_meth = ((void *)0);
  ctx->db = ((void *)0);
  ctx->issuer_pkey = ((void *)0);
}

c_fn int X509V3_set_issuer_pkey(X509V3_CTX * ctx, EVP_PKEY * pkey) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 549, __func__), ERR_set_error)((34), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->subject_cert == ((void *)0) && pkey != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 553, __func__), ERR_set_error)((34), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ctx->issuer_pkey = pkey;
  return 1;
}

c_fn X509_EXTENSION * X509V3_EXT_conf(struct lhash_st_CONF_VALUE * conf, X509V3_CTX * ctx, const char * name, const char * value) {
  CONF * ctmp;
  X509_EXTENSION * ret;
  if ((ctmp = NCONF_new(((void *)0))) == ((void *)0))
    return ((void *)0);
  CONF_set_nconf(ctmp, conf);
  ret = X509V3_EXT_nconf(ctmp, ctx, name, value);
  CONF_set_nconf(ctmp, ((void *)0));
  NCONF_free(ctmp);
  return ret;
}

c_fn X509_EXTENSION * X509V3_EXT_conf_nid(struct lhash_st_CONF_VALUE * conf, X509V3_CTX * ctx, int ext_nid, const char * value) {
  CONF * ctmp;
  X509_EXTENSION * ret;
  if ((ctmp = NCONF_new(((void *)0))) == ((void *)0))
    return ((void *)0);
  CONF_set_nconf(ctmp, conf);
  ret = X509V3_EXT_nconf_nid(ctmp, ctx, ext_nid, value);
  CONF_set_nconf(ctmp, ((void *)0));
  NCONF_free(ctmp);
  return ret;
}

c_fn static char * conf_lhash_get_string(void * db, const char * section, const char * value) {
  return CONF_get_string(db, section, value);
}

c_fn static struct stack_st_CONF_VALUE * conf_lhash_get_section(void * db, const char * section) {
  return CONF_get_section(db, section);
}

c_global static X509V3_CONF_METHOD conf_lhash_method = { conf_lhash_get_string, conf_lhash_get_section, ((void *)0), ((void *)0) };

c_fn void X509V3_set_conf_lhash(X509V3_CTX * ctx, struct lhash_st_CONF_VALUE * lhash) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_conf.c", 612, __func__), ERR_set_error)((34), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return;
  }
  ctx->db_meth = &conf_lhash_method;
  ctx->db = lhash;
}

c_fn int X509V3_EXT_add_conf(struct lhash_st_CONF_VALUE * conf, X509V3_CTX * ctx, const char * section, X509 * cert) {
  CONF * ctmp;
  int ret;
  if ((ctmp = NCONF_new(((void *)0))) == ((void *)0))
    return 0;
  CONF_set_nconf(ctmp, conf);
  ret = X509V3_EXT_add_nconf(ctmp, ctx, section, cert);
  CONF_set_nconf(ctmp, ((void *)0));
  NCONF_free(ctmp);
  return ret;
}

c_fn int X509V3_EXT_CRL_add_conf(struct lhash_st_CONF_VALUE * conf, X509V3_CTX * ctx, const char * section, X509_CRL * crl) {
  CONF * ctmp;
  int ret;
  if ((ctmp = NCONF_new(((void *)0))) == ((void *)0))
    return 0;
  CONF_set_nconf(ctmp, conf);
  ret = X509V3_EXT_CRL_add_nconf(ctmp, ctx, section, crl);
  CONF_set_nconf(ctmp, ((void *)0));
  NCONF_free(ctmp);
  return ret;
}

c_fn int X509V3_EXT_REQ_add_conf(struct lhash_st_CONF_VALUE * conf, X509V3_CTX * ctx, const char * section, X509_REQ * req) {
  CONF * ctmp;
  int ret;
  if ((ctmp = NCONF_new(((void *)0))) == ((void *)0))
    return 0;
  CONF_set_nconf(ctmp, conf);
  ret = X509V3_EXT_REQ_add_nconf(ctmp, ctx, section, req);
  CONF_set_nconf(ctmp, ((void *)0));
  NCONF_free(ctmp);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Conf
