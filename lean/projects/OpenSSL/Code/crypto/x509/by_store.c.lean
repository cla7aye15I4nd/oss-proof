import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.ByStore

open C99

c_tu_begin sourceTU "crypto/x509/by_store.c"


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

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_ex(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto void OPENSSL_sk_zero(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_proto int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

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

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct ssl_dane_st;

c_typedef struct ssl_dane_st SSL_DANE;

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

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_store_ctx_st;

c_typedef struct x509_store_ctx_st X509_STORE_CTX;

c_fwd struct x509_object_st;

c_typedef struct x509_object_st X509_OBJECT;

c_fwd struct x509_lookup_st;

c_typedef struct x509_lookup_st X509_LOOKUP;

c_fwd struct x509_lookup_method_st;

c_typedef struct x509_lookup_method_st X509_LOOKUP_METHOD;

c_fwd struct X509_VERIFY_PARAM_st;

c_typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct X509_POLICY_TREE_st;

c_typedef struct X509_POLICY_TREE_st X509_POLICY_TREE;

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

c_fwd struct ossl_store_info_st;

c_typedef struct ossl_store_info_st OSSL_STORE_INFO;

c_fwd struct ossl_store_search_st;

c_typedef struct ossl_store_search_st OSSL_STORE_SEARCH;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct stack_st_X509;

c_fwd struct stack_st_X509_REVOKED;

c_fwd struct stack_st_X509_CRL;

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

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_fwd struct X509_crl_info_st;

c_typedef struct X509_crl_info_st X509_CRL_INFO;

c_fwd struct stack_st_OCSP_RESPONSE;

c_typedef enum { X509_LU_NONE = 0, X509_LU_X509, X509_LU_CRL } X509_LOOKUP_TYPE;

c_fwd struct stack_st_X509_LOOKUP;

c_fwd struct stack_st_X509_OBJECT;

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_proto X509_OBJECT * X509_OBJECT_retrieve_by_subject(struct stack_st_X509_OBJECT * h, X509_LOOKUP_TYPE type, const X509_NAME * name);

c_proto int X509_OBJECT_set1_X509(X509_OBJECT * a, X509 * obj);

c_proto int X509_OBJECT_set1_X509_CRL(X509_OBJECT * a, X509_CRL * obj);

c_proto int X509_STORE_unlock(X509_STORE * xs);

c_proto int X509_STORE_add_cert(X509_STORE * xs, const X509 * x);

c_proto int X509_STORE_add_crl(X509_STORE * xs, X509_CRL * x);

c_proto int X509_LOOKUP_set_method_data(X509_LOOKUP * ctx, void * data);

c_proto void * X509_LOOKUP_get_method_data(const X509_LOOKUP * ctx);

c_proto X509_STORE * X509_LOOKUP_get_store(const X509_LOOKUP * ctx);

c_proto extern void X509_free(X509 * a);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_fwd struct ossl_store_ctx_st;

c_typedef struct ossl_store_ctx_st OSSL_STORE_CTX;

c_typedef OSSL_STORE_INFO * (*OSSL_STORE_post_process_info_fn)(OSSL_STORE_INFO *, void *);

c_proto OSSL_STORE_CTX * OSSL_STORE_open_ex(const char * uri, OSSL_LIB_CTX * libctx, const char * propq, const UI_METHOD * ui_method, void * ui_data, const OSSL_PARAM * params, OSSL_STORE_post_process_info_fn post_process, void * post_process_data);

c_proto OSSL_STORE_INFO * OSSL_STORE_load(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_close(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_INFO_get_type(const OSSL_STORE_INFO * info);

c_proto const char * OSSL_STORE_INFO_get0_NAME(const OSSL_STORE_INFO * info);

c_proto X509 * OSSL_STORE_INFO_get0_CERT(const OSSL_STORE_INFO * info);

c_proto X509_CRL * OSSL_STORE_INFO_get0_CRL(const OSSL_STORE_INFO * info);

c_proto void OSSL_STORE_INFO_free(OSSL_STORE_INFO * info);

c_proto OSSL_STORE_SEARCH * OSSL_STORE_SEARCH_by_name(const X509_NAME * name);

c_proto void OSSL_STORE_SEARCH_free(OSSL_STORE_SEARCH * search);

c_proto int OSSL_STORE_find(OSSL_STORE_CTX * ctx, const OSSL_STORE_SEARCH * search);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ossl_qnode_st;

c_typedef struct ossl_qnode_st OSSL_QNODE;

c_struct ossl_qnode_st {
  OSSL_QNODE * next;
  OSSL_QNODE * * prev;
};

c_struct ossl_queue_st {
  OSSL_QNODE * head;
};

c_typedef struct ossl_queue_st OSSL_QUEUE;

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

c_struct x509_store_ctx_st {
  X509_STORE * store;
  X509 * cert;
  struct stack_st_X509 * untrusted;
  struct stack_st_X509_CRL * crls;
  struct stack_st_OCSP_RESPONSE * ocsp_resp;
  X509_VERIFY_PARAM * param;
  void * other_ctx;
  int (*verify)(X509_STORE_CTX *);
  int (*verify_cb)(int, X509_STORE_CTX *);
  X509_STORE_CTX_get_issuer_fn get_issuer;
  X509_STORE_CTX_check_issued_fn check_issued;
  int (*check_revocation)(X509_STORE_CTX *);
  int (*get_crl)(X509_STORE_CTX *, X509_CRL * *, X509 *);
  int (*check_crl)(X509_STORE_CTX *, X509_CRL *);
  int (*cert_crl)(X509_STORE_CTX *, X509_CRL *, X509 *);
  int (*check_policy)(X509_STORE_CTX *);
  struct stack_st_X509 * (*lookup_certs)(const X509_STORE_CTX *, const X509_NAME *);
  struct stack_st_X509_CRL * (*lookup_crls)(const X509_STORE_CTX *, const X509_NAME *);
  int (*cleanup)(X509_STORE_CTX *);
  int valid;
  int num_untrusted;
  struct stack_st_X509 * chain;
  X509_POLICY_TREE * tree;
  int explicit_policy;
  int error_depth;
  int error;
  X509 * current_cert;
  X509 * current_issuer;
  X509_CRL * current_crl;
  int current_crl_score;
  unsigned int current_reasons;
  X509_STORE_CTX * parent;
  CRYPTO_EX_DATA ex_data;
  SSL_DANE * dane;
  int bare_ta_signed;
  EVP_PKEY * rpk;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct x509_object_st {
  X509_LOOKUP_TYPE type;
  union {
    X509 * x509;
    X509_CRL * crl;
  } data;
  OSSL_QNODE ossl_queue_x509_objs;
  uint64_t ossl_htable_hash_x509_objs;
  struct stack_st_X509_OBJECT * same;
};

c_fwd struct stack_st_X509_BUFFER;

c_struct X509_VERIFY_PARAM_st {
  char * name;
  int64_t check_time;
  uint32_t inh_flags;
  unsigned long flags;
  int purpose;
  int trust;
  int depth;
  int auth_level;
  struct stack_st_ASN1_OBJECT * policies;
  struct stack_st_X509_BUFFER * hosts;
  int (*validate_host)(const char *, size_t);
  struct stack_st_X509_BUFFER * ips;
  int (*validate_ip)(const uint8_t *, size_t);
  struct stack_st_X509_BUFFER * rfc822s;
  int (*validate_rfc822)(const char *, size_t);
  struct stack_st_X509_BUFFER * smtputf8s;
  int (*validate_smtputf8)(const char *, size_t);
  unsigned int hostflags;
  char * peername;
};

c_struct x509_crl_method_st {
  int flags;
  int (*crl_init)(X509_CRL *);
  int (*crl_free)(X509_CRL *);
  int (*crl_lookup)(X509_CRL *, X509_REVOKED * *, const ASN1_INTEGER *, const X509_NAME *);
  int (*crl_verify)(X509_CRL *, EVP_PKEY *);
};

c_struct x509_lookup_method_st {
  char * name;
  int (*new_item)(X509_LOOKUP *);
  void (*free)(X509_LOOKUP *);
  int (*init)(X509_LOOKUP *);
  int (*shutdown)(X509_LOOKUP *);
  int (*ctrl)(X509_LOOKUP *, int, const char *, long, char * *);
  int (*get_by_subject)(X509_LOOKUP *, X509_LOOKUP_TYPE, const X509_NAME *, X509_OBJECT *);
  int (*get_by_issuer_serial)(X509_LOOKUP *, X509_LOOKUP_TYPE, const X509_NAME *, const ASN1_INTEGER *, X509_OBJECT *);
  int (*get_by_fingerprint)(X509_LOOKUP *, X509_LOOKUP_TYPE, const unsigned char *, int, X509_OBJECT *);
  int (*get_by_alias)(X509_LOOKUP *, X509_LOOKUP_TYPE, const char *, int, X509_OBJECT *);
  int (*get_by_subject_ex)(X509_LOOKUP *, X509_LOOKUP_TYPE, const X509_NAME *, X509_OBJECT *, OSSL_LIB_CTX *, const char *);
  int (*ctrl_ex)(X509_LOOKUP *, int, const char *, long, char * *, OSSL_LIB_CTX *, const char *);
};

c_struct x509_lookup_st {
  int init;
  int skip;
  X509_LOOKUP_METHOD * method;
  void * method_data;
  X509_STORE * store_ctx;
};

c_struct ossl_htable_x509_objs_st {
  OSSL_QUEUE * dyn_buckets;
  size_t mask;
  size_t num;
  OSSL_QUEUE inline_buckets[8];
};

c_typedef struct ossl_htable_x509_objs_st OSSL_HTABLE_x509_objs;

c_struct x509_store_st {
  int cache;
  OSSL_HTABLE_x509_objs * objs_ht;
  struct stack_st_X509_OBJECT * objs;
  struct stack_st_X509_LOOKUP * get_cert_methods;
  X509_VERIFY_PARAM * param;
  int (*verify)(X509_STORE_CTX *);
  int (*verify_cb)(int, X509_STORE_CTX *);
  X509_STORE_CTX_get_issuer_fn get_issuer;
  X509_STORE_CTX_check_issued_fn check_issued;
  int (*check_revocation)(X509_STORE_CTX *);
  int (*get_crl)(X509_STORE_CTX *, X509_CRL * *, X509 *);
  int (*check_crl)(X509_STORE_CTX *, X509_CRL *);
  int (*cert_crl)(X509_STORE_CTX *, X509_CRL *, X509 *);
  int (*check_policy)(X509_STORE_CTX *);
  struct stack_st_X509 * (*lookup_certs)(const X509_STORE_CTX *, const X509_NAME *);
  struct stack_st_X509_CRL * (*lookup_crls)(const X509_STORE_CTX *, const X509_NAME *);
  int (*cleanup)(X509_STORE_CTX *);
  CRYPTO_EX_DATA ex_data;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
};

c_proto int ossl_x509_store_read_lock(X509_STORE * xs);

c_proto X509_OBJECT * ossl_x509_store_ht_get_by_subject(const X509_STORE * store, X509_LOOKUP_TYPE type, const X509_NAME * xn);

c_struct cached_store_st {
  char * uri;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_typedef struct cached_store_st CACHED_STORE;

c_fwd struct stack_st_CACHED_STORE;

c_typedef int (*sk_CACHED_STORE_compfunc)(const CACHED_STORE *const *, const CACHED_STORE *const *);

c_typedef void (*sk_CACHED_STORE_freefunc)(CACHED_STORE *);

c_typedef CACHED_STORE * (*sk_CACHED_STORE_copyfunc)(const CACHED_STORE *);

c_fn static inline void sk_CACHED_STORE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CACHED_STORE_freefunc freefunc = (sk_CACHED_STORE_freefunc)freefunc_arg;
  freefunc((CACHED_STORE *)ptr);
}

c_fn static inline void * sk_CACHED_STORE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CACHED_STORE_copyfunc copyfunc = (sk_CACHED_STORE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CACHED_STORE *)ptr);
}

c_fn static inline int sk_CACHED_STORE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CACHED_STORE *const *, const CACHED_STORE *const *) = (int (*)(const CACHED_STORE *const *, const CACHED_STORE *const *))(cmp);
  const CACHED_STORE *const * at = (const CACHED_STORE *const *)a;
  const CACHED_STORE *const * bt = (const CACHED_STORE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CACHED_STORE_num(const struct stack_st_CACHED_STORE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CACHED_STORE * sk_CACHED_STORE_value(const struct stack_st_CACHED_STORE * sk, int idx) {
  return (CACHED_STORE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CACHED_STORE * sk_CACHED_STORE_new(sk_CACHED_STORE_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CACHED_STORE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CACHED_STORE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CACHED_STORE_copyfunc_thunk);
  return (struct stack_st_CACHED_STORE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CACHED_STORE * sk_CACHED_STORE_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CACHED_STORE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CACHED_STORE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CACHED_STORE_copyfunc_thunk);
  return (struct stack_st_CACHED_STORE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CACHED_STORE * sk_CACHED_STORE_new_reserve(sk_CACHED_STORE_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CACHED_STORE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CACHED_STORE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CACHED_STORE_copyfunc_thunk);
  return (struct stack_st_CACHED_STORE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CACHED_STORE_reserve(struct stack_st_CACHED_STORE * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CACHED_STORE_free(struct stack_st_CACHED_STORE * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CACHED_STORE_zero(struct stack_st_CACHED_STORE * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CACHED_STORE * sk_CACHED_STORE_delete(struct stack_st_CACHED_STORE * sk, int i) {
  return (CACHED_STORE *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline CACHED_STORE * sk_CACHED_STORE_delete_ptr(struct stack_st_CACHED_STORE * sk, CACHED_STORE * ptr) {
  return (CACHED_STORE *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CACHED_STORE_push(struct stack_st_CACHED_STORE * sk, CACHED_STORE * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CACHED_STORE_unshift(struct stack_st_CACHED_STORE * sk, CACHED_STORE * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline CACHED_STORE * sk_CACHED_STORE_pop(struct stack_st_CACHED_STORE * sk) {
  return (CACHED_STORE *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CACHED_STORE * sk_CACHED_STORE_shift(struct stack_st_CACHED_STORE * sk) {
  return (CACHED_STORE *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CACHED_STORE_pop_free(struct stack_st_CACHED_STORE * sk, sk_CACHED_STORE_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CACHED_STORE_freefunc_thunk;
  sk = (struct stack_st_CACHED_STORE *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CACHED_STORE_insert(struct stack_st_CACHED_STORE * sk, CACHED_STORE * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline CACHED_STORE * sk_CACHED_STORE_set(struct stack_st_CACHED_STORE * sk, int idx, CACHED_STORE * ptr) {
  return (CACHED_STORE *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CACHED_STORE_find(const struct stack_st_CACHED_STORE * sk, CACHED_STORE * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CACHED_STORE_find_ex(const struct stack_st_CACHED_STORE * sk, CACHED_STORE * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CACHED_STORE_find_all(const struct stack_st_CACHED_STORE * sk, CACHED_STORE * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CACHED_STORE_sort(struct stack_st_CACHED_STORE * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CACHED_STORE_is_sorted(const struct stack_st_CACHED_STORE * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CACHED_STORE * sk_CACHED_STORE_dup(const struct stack_st_CACHED_STORE * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CACHED_STORE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CACHED_STORE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CACHED_STORE_copyfunc_thunk);
  return (struct stack_st_CACHED_STORE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CACHED_STORE * sk_CACHED_STORE_deep_copy(const struct stack_st_CACHED_STORE * sk, sk_CACHED_STORE_copyfunc copyfunc, sk_CACHED_STORE_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CACHED_STORE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CACHED_STORE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CACHED_STORE_copyfunc_thunk);
  return (struct stack_st_CACHED_STORE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_CACHED_STORE_compfunc sk_CACHED_STORE_set_cmp_func(struct stack_st_CACHED_STORE * sk, sk_CACHED_STORE_compfunc compare) {
  return (sk_CACHED_STORE_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn static int cache_objects(X509_LOOKUP * lctx, CACHED_STORE * store, const OSSL_STORE_SEARCH * criterion, int depth) {
  int ok = 1;
  OSSL_STORE_CTX * ctx;
  X509_STORE * xstore = X509_LOOKUP_get_store(lctx);
  if ((ctx = OSSL_STORE_open_ex(store->uri, store->libctx, store->propq, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0))) == ((void *)0))
    return 0;
  if (criterion != ((void *)0)) {
    ERR_set_mark();
    OSSL_STORE_find(ctx, criterion);
    ERR_pop_to_mark();
  }
  for (; ; ) {
    OSSL_STORE_INFO * info = OSSL_STORE_load(ctx);
    int infotype;
    if (info == ((void *)0))
      break;
    infotype = OSSL_STORE_INFO_get_type(info);
    switch (infotype) {
    case 1:
      if (depth > 0) {
        CACHED_STORE substore;
        substore.uri = (char *)OSSL_STORE_INFO_get0_NAME(info);
        substore.libctx = store->libctx;
        substore.propq = store->propq;
        ok = cache_objects(lctx, &substore, criterion, depth - 1);
      }
    break;
    case 5:
      ok = X509_STORE_add_cert(xstore, OSSL_STORE_INFO_get0_CERT(info));
    break;
    case 6:
      ok = X509_STORE_add_crl(xstore, OSSL_STORE_INFO_get0_CRL(info));
    break;
    default:
      break;
    }
    OSSL_STORE_INFO_free(info);
    if (!ok)
      break;
  }
  OSSL_STORE_close(ctx);
  return ok;
}

c_fn static void free_store(CACHED_STORE * store) {
  if (store != ((void *)0)) {
    CRYPTO_free(store->uri, "crypto/x509/by_store.c", 118);
    CRYPTO_free(store->propq, "crypto/x509/by_store.c", 119);
    CRYPTO_free(store, "crypto/x509/by_store.c", 120);
  }
}

c_fn static void by_store_free(X509_LOOKUP * ctx) {
  struct stack_st_CACHED_STORE * stores = X509_LOOKUP_get_method_data(ctx);
  sk_CACHED_STORE_pop_free(stores, free_store);
}

c_fn static int by_store_ctrl_ex(X509_LOOKUP * ctx, int cmd, const char * argp, long argl, char * * retp, OSSL_LIB_CTX * libctx, const char * propq) {
  switch (cmd) {
  case 3:
    if (argp != ((void *)0)) {
      struct stack_st_CACHED_STORE * stores = X509_LOOKUP_get_method_data(ctx);
      CACHED_STORE * store = CRYPTO_zalloc((sizeof((*store))), "crypto/x509/by_store.c", 138);
      OSSL_STORE_CTX * sctx;
      if (store == ((void *)0)) {
        return 0;
      }
      store->uri = CRYPTO_strdup(argp, "crypto/x509/by_store.c", 145);
      store->libctx = libctx;
      if (propq != ((void *)0))
        store->propq = CRYPTO_strdup(propq, "crypto/x509/by_store.c", 148);
      sctx = OSSL_STORE_open_ex(argp, libctx, propq, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0));
      if (sctx == ((void *)0) || (propq != ((void *)0) && store->propq == ((void *)0)) || store->uri == ((void *)0)) {
        OSSL_STORE_close(sctx);
        free_store(store);
        return 0;
      }
      OSSL_STORE_close(sctx);
      if (stores == ((void *)0)) {
        stores = sk_CACHED_STORE_new_null();
        if (stores != ((void *)0))
          X509_LOOKUP_set_method_data(ctx, stores);
      }
      if (stores == ((void *)0) || sk_CACHED_STORE_push(stores, store) <= 0) {
        free_store(store);
        return 0;
      }
      return 1;
    }
  return 1;
  case 4:
    {
      CACHED_STORE store;
      store.uri = (char *)argp;
      store.libctx = libctx;
      store.propq = (char *)propq;
      return cache_objects(ctx, &store, ((void *)0), 0);
    }
  default:
    return 0;
  }
}

c_fn static int by_store_ctrl(X509_LOOKUP * ctx, int cmd, const char * argp, long argl, char * * retp) {
  return by_store_ctrl_ex(ctx, cmd, argp, argl, retp, ((void *)0), ((void *)0));
}

c_fn static int by_store(X509_LOOKUP * ctx, X509_LOOKUP_TYPE type, const OSSL_STORE_SEARCH * criterion, X509_OBJECT * ret) {
  struct stack_st_CACHED_STORE * stores = X509_LOOKUP_get_method_data(ctx);
  int i;
  int ok = 0;
  for (i = 0; i < sk_CACHED_STORE_num(stores); i++) {
    ok = cache_objects(ctx, sk_CACHED_STORE_value(stores, i), criterion, 1);
    if (ok)
      break;
  }
  return ok;
}

c_fn static int by_store_subject(X509_LOOKUP * ctx, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret) {
  OSSL_STORE_SEARCH * criterion = OSSL_STORE_SEARCH_by_name((X509_NAME *)name);
  int ok = by_store(ctx, type, criterion, ret);
  X509_OBJECT * tmp = ((void *)0);
  OSSL_STORE_SEARCH_free(criterion);
  if (ok) {
    X509_STORE * store = X509_LOOKUP_get_store(ctx);
    if (!ossl_x509_store_read_lock(store))
      return 0;
    if (store->objs_ht != ((void *)0))
      tmp = ossl_x509_store_ht_get_by_subject(store, type, name);
    else
      if (store->objs != ((void *)0))
        tmp = X509_OBJECT_retrieve_by_subject(store->objs, type, name);
    X509_STORE_unlock(store);
  }
  ok = 0;
  if (tmp != ((void *)0)) {
    switch (type) {
    case X509_LU_X509:
      ok = X509_OBJECT_set1_X509(ret, tmp->data.x509);
    if (ok)
      X509_free(tmp->data.x509);
    break;
    case X509_LU_CRL:
      ok = X509_OBJECT_set1_X509_CRL(ret, tmp->data.crl);
    if (ok)
      X509_CRL_free(tmp->data.crl);
    break;
    case X509_LU_NONE:
      break;
    }
  }
  return ok;
}

c_global static X509_LOOKUP_METHOD x509_store_lookup = {
  "Load certificates and CRLs from OSSL_STORE URIs", ((void *)0), by_store_free, ((void *)0), ((void *)0), by_store_ctrl, by_store_subject, ((void *)0),
  ((void *)0), ((void *)0), ((void *)0), by_store_ctrl_ex
};

c_fn X509_LOOKUP_METHOD * X509_LOOKUP_store(void) {
  return &x509_store_lookup;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.ByStore
