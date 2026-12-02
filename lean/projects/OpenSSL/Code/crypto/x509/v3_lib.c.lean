import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.V3Lib

open C99

c_tu_begin sourceTU "crypto/x509/v3_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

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

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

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

c_fwd struct stack_st_ASN1_OBJECT;

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct stack_st_CONF_VALUE;

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto const void * OBJ_bsearch_(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *));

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

c_typedef X509_EXTENSION * (*sk_X509_EXTENSION_copyfunc)(const X509_EXTENSION *);

c_fn static inline void sk_X509_EXTENSION_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509_EXTENSION_freefunc freefunc = (sk_X509_EXTENSION_freefunc)freefunc_arg;
  freefunc((X509_EXTENSION *)ptr);
}

c_fn static inline void * sk_X509_EXTENSION_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509_EXTENSION_copyfunc copyfunc = (sk_X509_EXTENSION_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509_EXTENSION *)ptr);
}

c_fn static inline int sk_X509_EXTENSION_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509_EXTENSION *const *, const X509_EXTENSION *const *) = (int (*)(const X509_EXTENSION *const *, const X509_EXTENSION *const *))(cmp);
  const X509_EXTENSION *const * at = (const X509_EXTENSION *const *)a;
  const X509_EXTENSION *const * bt = (const X509_EXTENSION *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509_EXTENSION * ossl_check_X509_EXTENSION_type(X509_EXTENSION * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_EXTENSION_sk_type(const struct stack_st_X509_EXTENSION * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_EXTENSION_sk_type(struct stack_st_X509_EXTENSION * sk) {
  return (OPENSSL_STACK *)sk;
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

c_proto int X509v3_get_ext_by_NID(const struct stack_st_X509_EXTENSION * x, int nid, int lastpos);

c_proto const ASN1_OBJECT * X509_EXTENSION_get_object(const X509_EXTENSION * ex);

c_proto const ASN1_OCTET_STRING * X509_EXTENSION_get_data(const X509_EXTENSION * ne);

c_proto int X509_EXTENSION_get_critical(const X509_EXTENSION * ex);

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

c_fwd struct stack_st_X509V3_EXT_METHOD;

c_typedef int (*sk_X509V3_EXT_METHOD_compfunc)(const X509V3_EXT_METHOD *const *, const X509V3_EXT_METHOD *const *);

c_typedef void (*sk_X509V3_EXT_METHOD_freefunc)(X509V3_EXT_METHOD *);

c_typedef X509V3_EXT_METHOD * (*sk_X509V3_EXT_METHOD_copyfunc)(const X509V3_EXT_METHOD *);

c_fn static inline void sk_X509V3_EXT_METHOD_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_X509V3_EXT_METHOD_freefunc freefunc = (sk_X509V3_EXT_METHOD_freefunc)freefunc_arg;
  freefunc((X509V3_EXT_METHOD *)ptr);
}

c_fn static inline void * sk_X509V3_EXT_METHOD_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_X509V3_EXT_METHOD_copyfunc copyfunc = (sk_X509V3_EXT_METHOD_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const X509V3_EXT_METHOD *)ptr);
}

c_fn static inline int sk_X509V3_EXT_METHOD_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const X509V3_EXT_METHOD *const *, const X509V3_EXT_METHOD *const *) = (int (*)(const X509V3_EXT_METHOD *const *, const X509V3_EXT_METHOD *const *))(cmp);
  const X509V3_EXT_METHOD *const * at = (const X509V3_EXT_METHOD *const *)a;
  const X509V3_EXT_METHOD *const * bt = (const X509V3_EXT_METHOD *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline X509V3_EXT_METHOD * ossl_check_X509V3_EXT_METHOD_type(X509V3_EXT_METHOD * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509V3_EXT_METHOD_sk_type(const struct stack_st_X509V3_EXT_METHOD * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509V3_EXT_METHOD_sk_type(struct stack_st_X509V3_EXT_METHOD * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_X509V3_EXT_METHOD_compfunc_type(sk_X509V3_EXT_METHOD_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509V3_EXT_METHOD_freefunc_type(sk_X509V3_EXT_METHOD_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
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

c_proto int X509V3_EXT_add(X509V3_EXT_METHOD * ext);

c_proto const X509V3_EXT_METHOD * X509V3_EXT_get(const X509_EXTENSION * ext);

c_proto const X509V3_EXT_METHOD * X509V3_EXT_get_nid(int nid);

c_proto void * X509V3_EXT_d2i(const X509_EXTENSION * ext);

c_proto X509_EXTENSION * X509V3_EXT_i2d(int ext_nid, int crit, void * ext_struc);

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

c_global extern const X509V3_EXT_METHOD ossl_v3_bcons;

c_global extern const X509V3_EXT_METHOD ossl_v3_nscert;

c_global extern const X509V3_EXT_METHOD ossl_v3_key_usage;

c_global extern const X509V3_EXT_METHOD ossl_v3_ext_ku;

c_global extern const X509V3_EXT_METHOD ossl_v3_pkey_usage_period;

c_global extern const X509V3_EXT_METHOD ossl_v3_sxnet;

c_global extern const X509V3_EXT_METHOD ossl_v3_info;

c_global extern const X509V3_EXT_METHOD ossl_v3_sinfo;

c_global extern const X509V3_EXT_METHOD ossl_v3_ns_ia5_list[8];

c_global extern const X509V3_EXT_METHOD ossl_v3_alt[3];

c_global extern const X509V3_EXT_METHOD ossl_v3_skey_id;

c_global extern const X509V3_EXT_METHOD ossl_v3_akey_id;

c_global extern const X509V3_EXT_METHOD ossl_v3_crl_num;

c_global extern const X509V3_EXT_METHOD ossl_v3_crl_reason;

c_global extern const X509V3_EXT_METHOD ossl_v3_crl_invdate;

c_global extern const X509V3_EXT_METHOD ossl_v3_delta_crl;

c_global extern const X509V3_EXT_METHOD ossl_v3_cpols;

c_global extern const X509V3_EXT_METHOD ossl_v3_crld;

c_global extern const X509V3_EXT_METHOD ossl_v3_freshest_crl;

c_global extern const X509V3_EXT_METHOD ossl_v3_ocsp_nonce;

c_global extern const X509V3_EXT_METHOD ossl_v3_ocsp_accresp;

c_global extern const X509V3_EXT_METHOD ossl_v3_ocsp_acutoff;

c_global extern const X509V3_EXT_METHOD ossl_v3_ocsp_crlid;

c_global extern const X509V3_EXT_METHOD ossl_v3_ocsp_nocheck;

c_global extern const X509V3_EXT_METHOD ossl_v3_ocsp_serviceloc;

c_global extern const X509V3_EXT_METHOD ossl_v3_crl_hold;

c_global extern const X509V3_EXT_METHOD ossl_v3_pci;

c_global extern const X509V3_EXT_METHOD ossl_v3_policy_mappings;

c_global extern const X509V3_EXT_METHOD ossl_v3_policy_constraints;

c_global extern const X509V3_EXT_METHOD ossl_v3_name_constraints;

c_global extern const X509V3_EXT_METHOD ossl_v3_inhibit_anyp;

c_global extern const X509V3_EXT_METHOD ossl_v3_idp;

c_global extern const X509V3_EXT_METHOD ossl_v3_addr;

c_global extern const X509V3_EXT_METHOD ossl_v3_asid;

c_global extern const X509V3_EXT_METHOD ossl_v3_ct_scts[3];

c_global extern const X509V3_EXT_METHOD ossl_v3_tls_feature;

c_global extern const X509V3_EXT_METHOD ossl_v3_ext_admission;

c_global extern const X509V3_EXT_METHOD ossl_v3_utf8_list[1];

c_global extern const X509V3_EXT_METHOD ossl_v3_issuer_sign_tool;

c_global extern const X509V3_EXT_METHOD ossl_v3_group_ac;

c_global extern const X509V3_EXT_METHOD ossl_v3_soa_identifier;

c_global extern const X509V3_EXT_METHOD ossl_v3_no_assertion;

c_global extern const X509V3_EXT_METHOD ossl_v3_no_rev_avail;

c_global extern const X509V3_EXT_METHOD ossl_v3_single_use;

c_global extern const X509V3_EXT_METHOD ossl_v3_indirect_issuer;

c_global extern const X509V3_EXT_METHOD ossl_v3_targeting_information;

c_global extern const X509V3_EXT_METHOD ossl_v3_holder_name_constraints;

c_global extern const X509V3_EXT_METHOD ossl_v3_delegated_name_constraints;

c_global extern const X509V3_EXT_METHOD ossl_v3_subj_dir_attrs;

c_global extern const X509V3_EXT_METHOD ossl_v3_associated_info;

c_global extern const X509V3_EXT_METHOD ossl_v3_acc_cert_policies;

c_global extern const X509V3_EXT_METHOD ossl_v3_acc_priv_policies;

c_global extern const X509V3_EXT_METHOD ossl_v3_user_notice;

c_global extern const X509V3_EXT_METHOD ossl_v3_battcons;

c_global extern const X509V3_EXT_METHOD ossl_v3_audit_identity;

c_global extern const X509V3_EXT_METHOD ossl_v3_issued_on_behalf_of;

c_global extern const X509V3_EXT_METHOD ossl_v3_authority_attribute_identifier;

c_global extern const X509V3_EXT_METHOD ossl_v3_role_spec_cert_identifier;

c_global extern const X509V3_EXT_METHOD ossl_v3_attribute_descriptor;

c_global extern const X509V3_EXT_METHOD ossl_v3_time_specification;

c_global extern const X509V3_EXT_METHOD ossl_v3_attribute_mappings;

c_global extern const X509V3_EXT_METHOD ossl_v3_allowed_attribute_assignments;

c_global extern const X509V3_EXT_METHOD ossl_v3_aa_issuing_dist_point;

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

c_proto int ossl_ignored_x509_extension(const X509_EXTENSION * ex, int flags);

c_global static struct stack_st_X509V3_EXT_METHOD * ext_list = ((void *)0);

c_proto static int ext_cmp(const X509V3_EXT_METHOD *const * a, const X509V3_EXT_METHOD *const * b);

c_proto static void ext_list_free(X509V3_EXT_METHOD * ext);

c_fn int X509V3_EXT_add(X509V3_EXT_METHOD * ext) {
  if (ext_list == ((void *)0) && (ext_list = ((struct stack_st_X509V3_EXT_METHOD *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_X509V3_EXT_METHOD_compfunc_type(ext_cmp)), sk_X509V3_EXT_METHOD_cmpfunc_thunk), sk_X509V3_EXT_METHOD_copyfunc_thunk), sk_X509V3_EXT_METHOD_freefunc_thunk))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_lib.c", 30, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!OPENSSL_sk_push(ossl_check_X509V3_EXT_METHOD_sk_type(ext_list), ossl_check_X509V3_EXT_METHOD_type(ext))) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_lib.c", 34, __func__), ERR_set_error)((34), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int ext_cmp(const X509V3_EXT_METHOD *const * a, const X509V3_EXT_METHOD *const * b) {
  return ((*a)->ext_nid - (*b)->ext_nid);
}

c_proto static int ext_cmp_BSEARCH_CMP_FN(const void * arg0, const void * arg1);

c_proto static const X509V3_EXT_METHOD * * OBJ_bsearch_ext(const X509V3_EXT_METHOD * * key, const X509V3_EXT_METHOD *const * base, int num);

c_fn static int ext_cmp_BSEARCH_CMP_FN(const void * a_, const void * b_) {
  const X509V3_EXT_METHOD *const * a = a_;
  const X509V3_EXT_METHOD *const * b = b_;
  return ext_cmp(a, b);
}

c_fn static const X509V3_EXT_METHOD * * OBJ_bsearch_ext(const X509V3_EXT_METHOD * * key, const X509V3_EXT_METHOD *const * base, int num) {
  return (const X509V3_EXT_METHOD * *)OBJ_bsearch_(key, base, num, (sizeof(const X509V3_EXT_METHOD *)), ext_cmp_BSEARCH_CMP_FN);
}

c_proto extern void dummy_prototype(void);

c_global static const X509V3_EXT_METHOD *const standard_exts[73] = {
  &ossl_v3_nscert, &ossl_v3_ns_ia5_list[0], &ossl_v3_ns_ia5_list[1], &ossl_v3_ns_ia5_list[2], &ossl_v3_ns_ia5_list[3], &ossl_v3_ns_ia5_list[4], &ossl_v3_ns_ia5_list[5], &ossl_v3_ns_ia5_list[6],
  &ossl_v3_skey_id, &ossl_v3_key_usage, &ossl_v3_pkey_usage_period, &ossl_v3_alt[0], &ossl_v3_alt[1], &ossl_v3_bcons, &ossl_v3_crl_num, &ossl_v3_cpols,
  &ossl_v3_akey_id, &ossl_v3_crld, &ossl_v3_ext_ku, &ossl_v3_delta_crl, &ossl_v3_crl_reason, &ossl_v3_crl_invdate, &ossl_v3_sxnet, &ossl_v3_info,
  &ossl_v3_audit_identity, &ossl_v3_addr, &ossl_v3_asid, &ossl_v3_ocsp_nonce, &ossl_v3_ocsp_crlid, &ossl_v3_ocsp_accresp, &ossl_v3_ocsp_nocheck, &ossl_v3_ocsp_acutoff,
  &ossl_v3_ocsp_serviceloc, &ossl_v3_sinfo, &ossl_v3_policy_constraints, &ossl_v3_targeting_information, &ossl_v3_no_rev_avail, &ossl_v3_crl_hold, &ossl_v3_pci, &ossl_v3_name_constraints,
  &ossl_v3_policy_mappings, &ossl_v3_inhibit_anyp, &ossl_v3_subj_dir_attrs, &ossl_v3_idp, &ossl_v3_alt[2], &ossl_v3_freshest_crl, &ossl_v3_ct_scts[0], &ossl_v3_ct_scts[1],
  &ossl_v3_ct_scts[2], &ossl_v3_utf8_list[0], &ossl_v3_issuer_sign_tool, &ossl_v3_tls_feature, &ossl_v3_ext_admission, &ossl_v3_authority_attribute_identifier, &ossl_v3_role_spec_cert_identifier, &ossl_v3_battcons,
  &ossl_v3_delegated_name_constraints, &ossl_v3_time_specification, &ossl_v3_attribute_descriptor, &ossl_v3_user_notice, &ossl_v3_soa_identifier, &ossl_v3_acc_cert_policies, &ossl_v3_acc_priv_policies, &ossl_v3_indirect_issuer,
  &ossl_v3_no_assertion, &ossl_v3_aa_issuing_dist_point, &ossl_v3_issued_on_behalf_of, &ossl_v3_single_use, &ossl_v3_group_ac, &ossl_v3_allowed_attribute_assignments, &ossl_v3_attribute_mappings, &ossl_v3_holder_name_constraints,
  &ossl_v3_associated_info
};

c_fn const X509V3_EXT_METHOD * X509V3_EXT_get_nid(int nid) {
  X509V3_EXT_METHOD tmp;
  const X509V3_EXT_METHOD * t = &tmp;
  const X509V3_EXT_METHOD *const * ret;
  int idx;
  if (nid < 0)
    return ((void *)0);
  tmp.ext_nid = nid;
  ret = OBJ_bsearch_ext(&t, standard_exts, ((sizeof((standard_exts))) / (sizeof(((standard_exts)[0])))));
  if (ret)
    return *ret;
  if (!ext_list)
    return ((void *)0);
  OPENSSL_sk_sort(ossl_check_X509V3_EXT_METHOD_sk_type(ext_list));
  idx = OPENSSL_sk_find(ossl_check_X509V3_EXT_METHOD_sk_type(ext_list), ossl_check_X509V3_EXT_METHOD_type(&tmp));
  return ((X509V3_EXT_METHOD *)OPENSSL_sk_value(ossl_check_const_X509V3_EXT_METHOD_sk_type(ext_list), (idx)));
}

c_fn const X509V3_EXT_METHOD * X509V3_EXT_get(const X509_EXTENSION * ext) {
  int nid;
  if ((nid = OBJ_obj2nid(X509_EXTENSION_get_object(ext))) == 0)
    return ((void *)0);
  return X509V3_EXT_get_nid(nid);
}

c_fn int X509V3_EXT_add_list(X509V3_EXT_METHOD * extlist) {
  for (; extlist->ext_nid != -1; extlist++)
    if (!X509V3_EXT_add(extlist))
      return 0;
  return 1;
}

c_fn int X509V3_EXT_add_alias(int nid_to, int nid_from) {
  const X509V3_EXT_METHOD * ext;
  X509V3_EXT_METHOD * tmpext;
  if ((ext = X509V3_EXT_get_nid(nid_from)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_lib.c", 96, __func__), ERR_set_error)((34), (102), ((void *)0));
    return 0;
  }
  if ((tmpext = CRYPTO_malloc((sizeof((*tmpext))), "crypto/x509/v3_lib.c", 99)) == ((void *)0))
    return 0;
  *tmpext = *ext;
  tmpext->ext_nid = nid_to;
  tmpext->ext_flags |= 1;
  if (!X509V3_EXT_add(tmpext)) {
    CRYPTO_free(tmpext, "crypto/x509/v3_lib.c", 105);
    return 0;
  }
  return 1;
}

c_fn void X509V3_EXT_cleanup(void) {
  OPENSSL_sk_pop_free(ossl_check_X509V3_EXT_METHOD_sk_type(ext_list), ossl_check_X509V3_EXT_METHOD_freefunc_type(ext_list_free));
  ext_list = ((void *)0);
}

c_fn static void ext_list_free(X509V3_EXT_METHOD * ext) {
  if (ext->ext_flags & 1)
    CRYPTO_free(ext, "crypto/x509/v3_lib.c", 120);
}

c_fn int X509V3_add_standard_extensions(void) {
  return 1;
}

c_fn int ossl_ignored_x509_extension(const X509_EXTENSION * ex, int flags) {
  if (ex->value.length == 2 && (ex->value.data[0] == 48 || ex->value.data[0] == 4)) {
    ASN1_OBJECT * obj = ex->object;
    ASN1_OBJECT * skid = OBJ_nid2obj(82);
    ASN1_OBJECT * akid = OBJ_nid2obj(90);
    if (OBJ_cmp(obj, skid) == 0 || OBJ_cmp(obj, akid) == 0) {
      if ((flags & 16) == 0)
        (ERR_new(), ERR_set_debug("crypto/x509/v3_lib.c", 157, __func__), ERR_set_error)(11, 146, "Invalid empty X.509 %s extension", obj->sn);
      return 1;
    }
  }
  return 0;
}

c_fn void * X509V3_EXT_d2i(const X509_EXTENSION * ext) {
  const X509V3_EXT_METHOD * method;
  const unsigned char * p;
  const ASN1_STRING * extvalue;
  size_t extlen;
  if ((method = X509V3_EXT_get(ext)) == ((void *)0))
    return ((void *)0);
  extvalue = X509_EXTENSION_get_data(ext);
  p = ASN1_STRING_get0_data(extvalue);
  extlen = ASN1_STRING_get_length(extvalue);
  if (extlen > 2147483647)
    return ((void *)0);
  if (method->it)
    return ASN1_item_d2i(((void *)0), &p, (int)extlen, (method->it()));
  return method->d2i(((void *)0), &p, (int)extlen);
}

c_fn void * X509V3_get_d2i(const struct stack_st_X509_EXTENSION * x, int nid, int * crit, int * idx) {
  int lastpos;
  int i;
  int n;
  X509_EXTENSION * ex;
  X509_EXTENSION * found_ex = ((void *)0);
  if (!x) {
    if (idx)
      *idx = -1;
    if (crit)
      *crit = -1;
    return ((void *)0);
  }
  n = OPENSSL_sk_num(ossl_check_const_X509_EXTENSION_sk_type(x));
  if (idx == ((void *)0) || *idx < 0)
    lastpos = 0;
  else
    if (*idx >= n)
      lastpos = n;
    else
      lastpos = *idx + 1;
  for (i = lastpos; i < n; i++) {
    ex = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(x), (i)));
    if (OBJ_obj2nid(X509_EXTENSION_get_object(ex)) == nid) {
      if (idx) {
        *idx = i;
        found_ex = ex;
        break;
      } else
        if (found_ex) {
          if (crit)
            *crit = -2;
          return ((void *)0);
        }
      found_ex = ex;
    }
  }
  if (found_ex) {
    if (crit)
      *crit = X509_EXTENSION_get_critical(found_ex);
    return X509V3_EXT_d2i(found_ex);
  }
  if (idx)
    *idx = -1;
  if (crit)
    *crit = -1;
  return ((void *)0);
}

c_fn int X509V3_add1_i2d(struct stack_st_X509_EXTENSION * * x, int nid, void * value, int crit, unsigned long flags) {
  int errcode;
  int extidx = -1;
  X509_EXTENSION * ext = ((void *)0);
  X509_EXTENSION * extmp;
  struct stack_st_X509_EXTENSION * ret = ((void *)0);
  unsigned long ext_op = flags & 15L;
  if (ext_op != 1L)
    extidx = X509v3_get_ext_by_NID(*x, nid, -1);
  if (extidx >= 0) {
    if (ext_op == 4L)
      return 1;
    if (ext_op == 0L) {
      errcode = 145;
      goto err;
    }
    if (ext_op == 5L) {
      extmp = ((X509_EXTENSION *)OPENSSL_sk_delete(ossl_check_X509_EXTENSION_sk_type(*x), (extidx)));
      if (extmp == ((void *)0))
        return -1;
      X509_EXTENSION_free(extmp);
      return 1;
    }
  } else {
    if ((ext_op == 3L) || (ext_op == 5L)) {
      errcode = 102;
      goto err;
    }
  }
  ext = X509V3_EXT_i2d(nid, crit, value);
  if (!ext) {
    (ERR_new(), ERR_set_debug("crypto/x509/v3_lib.c", 310, __func__), ERR_set_error)((34), (144), ((void *)0));
    return 0;
  }
  if (extidx >= 0) {
    extmp = ((X509_EXTENSION *)OPENSSL_sk_value(ossl_check_const_X509_EXTENSION_sk_type(*x), (extidx)));
    if (ossl_ignored_x509_extension(ext, 16)) {
      if (!((X509_EXTENSION *)OPENSSL_sk_delete(ossl_check_X509_EXTENSION_sk_type(*x), (extidx))))
        return -1;
    } else
      if (!((X509_EXTENSION *)OPENSSL_sk_set(ossl_check_X509_EXTENSION_sk_type(*x), (extidx), ossl_check_X509_EXTENSION_type(ext)))) {
        return -1;
      }
    X509_EXTENSION_free(extmp);
    return 1;
  }
  ret = *x;
  if (*x == ((void *)0) && (ret = ((struct stack_st_X509_EXTENSION *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_X509_EXTENSION_cmpfunc_thunk), sk_X509_EXTENSION_copyfunc_thunk), sk_X509_EXTENSION_freefunc_thunk))) == ((void *)0))
    goto m_fail;
  if (!OPENSSL_sk_push(ossl_check_X509_EXTENSION_sk_type(ret), ossl_check_X509_EXTENSION_type(ext)))
    goto m_fail;
  *x = ret;
  return 1;
  m_fail:
  if (ret != *x)
    OPENSSL_sk_free(ossl_check_X509_EXTENSION_sk_type(ret));
  X509_EXTENSION_free(ext);
  return -1;
  err:
  if (!(flags & 16))
    (ERR_new(), ERR_set_debug("crypto/x509/v3_lib.c", 346, __func__), ERR_set_error)((34), (errcode), ((void *)0));
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.V3Lib
