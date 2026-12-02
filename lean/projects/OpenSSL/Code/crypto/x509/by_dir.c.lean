import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.ByDir

open C99

c_tu_begin sourceTU "crypto/x509/by_dir.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __dev_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef unsigned long __ino_t;

c_typedef unsigned int __mode_t;

c_typedef unsigned long __nlink_t;

c_typedef long __off_t;

c_typedef long __time_t;

c_typedef long __blksize_t;

c_typedef long __blkcnt_t;

c_typedef long __syscall_slong_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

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

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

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

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto char * ossl_safe_getenv(const char * name);

c_struct stat {
  __dev_t st_dev;
  __ino_t st_ino;
  __nlink_t st_nlink;
  __mode_t st_mode;
  __uid_t st_uid;
  __gid_t st_gid;
  int __pad0;
  __dev_t st_rdev;
  __off_t st_size;
  __blksize_t st_blksize;
  __blkcnt_t st_blocks;
  struct timespec st_atim;
  struct timespec st_mtim;
  struct timespec st_ctim;
  __syscall_slong_t __glibc_reserved[3];
};

c_pp "extern int stat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int stat(const char * __file, struct stat * __buf);

c_pp "extern int lstat(const char *restrict, struct stat *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern int lstat(const char * __file, struct stat * __buf);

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

c_pp "__attribute__((unused))"
c_fn static inline X509_OBJECT * ossl_check_X509_OBJECT_type(X509_OBJECT * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_OBJECT_sk_type(const struct stack_st_X509_OBJECT * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_OBJECT_sk_type(struct stack_st_X509_OBJECT * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_proto int X509_STORE_unlock(X509_STORE * xs);

c_proto int X509_load_cert_file_ex(X509_LOOKUP * ctx, const char * file, int type, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_load_crl_file(X509_LOOKUP * ctx, const char * file, int type);

c_proto const char * X509_get_default_cert_dir(void);

c_proto const char * X509_get_default_cert_dir_env(void);

c_proto unsigned long X509_NAME_hash_ex(const X509_NAME * x, OSSL_LIB_CTX * libctx, const char * propq, int * ok);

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

c_fwd struct lookup_dir_hashes_st;

c_typedef struct lookup_dir_hashes_st BY_DIR_HASH;

c_fwd struct lookup_dir_entry_st;

c_typedef struct lookup_dir_entry_st BY_DIR_ENTRY;

c_fwd struct stack_st_BY_DIR_HASH;

c_typedef int (*sk_BY_DIR_HASH_compfunc)(const BY_DIR_HASH *const *, const BY_DIR_HASH *const *);

c_typedef void (*sk_BY_DIR_HASH_freefunc)(BY_DIR_HASH *);

c_typedef BY_DIR_HASH * (*sk_BY_DIR_HASH_copyfunc)(const BY_DIR_HASH *);

c_fn static inline void sk_BY_DIR_HASH_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_BY_DIR_HASH_freefunc freefunc = (sk_BY_DIR_HASH_freefunc)freefunc_arg;
  freefunc((BY_DIR_HASH *)ptr);
}

c_fn static inline void * sk_BY_DIR_HASH_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_BY_DIR_HASH_copyfunc copyfunc = (sk_BY_DIR_HASH_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const BY_DIR_HASH *)ptr);
}

c_fn static inline int sk_BY_DIR_HASH_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const BY_DIR_HASH *const *, const BY_DIR_HASH *const *) = (int (*)(const BY_DIR_HASH *const *, const BY_DIR_HASH *const *))(cmp);
  const BY_DIR_HASH *const * at = (const BY_DIR_HASH *const *)a;
  const BY_DIR_HASH *const * bt = (const BY_DIR_HASH *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline BY_DIR_HASH * sk_BY_DIR_HASH_value(const struct stack_st_BY_DIR_HASH * sk, int idx) {
  return (BY_DIR_HASH *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BY_DIR_HASH * sk_BY_DIR_HASH_new(sk_BY_DIR_HASH_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BY_DIR_HASH_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BY_DIR_HASH_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BY_DIR_HASH_copyfunc_thunk);
  return (struct stack_st_BY_DIR_HASH *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BY_DIR_HASH_push(struct stack_st_BY_DIR_HASH * sk, BY_DIR_HASH * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BY_DIR_HASH_pop_free(struct stack_st_BY_DIR_HASH * sk, sk_BY_DIR_HASH_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BY_DIR_HASH_freefunc_thunk;
  sk = (struct stack_st_BY_DIR_HASH *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BY_DIR_HASH_find(const struct stack_st_BY_DIR_HASH * sk, BY_DIR_HASH * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BY_DIR_HASH_sort(struct stack_st_BY_DIR_HASH * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_fwd struct stack_st_BY_DIR_ENTRY;

c_typedef void (*sk_BY_DIR_ENTRY_freefunc)(BY_DIR_ENTRY *);

c_typedef BY_DIR_ENTRY * (*sk_BY_DIR_ENTRY_copyfunc)(const BY_DIR_ENTRY *);

c_fn static inline void sk_BY_DIR_ENTRY_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_BY_DIR_ENTRY_freefunc freefunc = (sk_BY_DIR_ENTRY_freefunc)freefunc_arg;
  freefunc((BY_DIR_ENTRY *)ptr);
}

c_fn static inline void * sk_BY_DIR_ENTRY_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_BY_DIR_ENTRY_copyfunc copyfunc = (sk_BY_DIR_ENTRY_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const BY_DIR_ENTRY *)ptr);
}

c_fn static inline int sk_BY_DIR_ENTRY_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const BY_DIR_ENTRY *const *, const BY_DIR_ENTRY *const *) = (int (*)(const BY_DIR_ENTRY *const *, const BY_DIR_ENTRY *const *))(cmp);
  const BY_DIR_ENTRY *const * at = (const BY_DIR_ENTRY *const *)a;
  const BY_DIR_ENTRY *const * bt = (const BY_DIR_ENTRY *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BY_DIR_ENTRY_num(const struct stack_st_BY_DIR_ENTRY * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline BY_DIR_ENTRY * sk_BY_DIR_ENTRY_value(const struct stack_st_BY_DIR_ENTRY * sk, int idx) {
  return (BY_DIR_ENTRY *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BY_DIR_ENTRY * sk_BY_DIR_ENTRY_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BY_DIR_ENTRY_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BY_DIR_ENTRY_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BY_DIR_ENTRY_copyfunc_thunk);
  return (struct stack_st_BY_DIR_ENTRY *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BY_DIR_ENTRY_push(struct stack_st_BY_DIR_ENTRY * sk, BY_DIR_ENTRY * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BY_DIR_ENTRY_pop_free(struct stack_st_BY_DIR_ENTRY * sk, sk_BY_DIR_ENTRY_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BY_DIR_ENTRY_freefunc_thunk;
  sk = (struct stack_st_BY_DIR_ENTRY *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_proto int ossl_x509_store_read_lock(X509_STORE * xs);

c_proto X509_OBJECT * ossl_x509_store_ht_get_by_subject(const X509_STORE * store, X509_LOOKUP_TYPE type, const X509_NAME * xn);

c_struct lookup_dir_hashes_st {
  unsigned long hash;
  int suffix;
};

c_struct lookup_dir_entry_st {
  char * dir;
  int dir_type;
  struct stack_st_BY_DIR_HASH * hashes;
};

c_struct lookup_dir_st {
  BUF_MEM * buffer;
  struct stack_st_BY_DIR_ENTRY * dirs;
  CRYPTO_RWLOCK * lock;
};

c_typedef struct lookup_dir_st BY_DIR;

c_proto static int dir_ctrl(X509_LOOKUP * ctx, int cmd, const char * argp, long argl, char * * retp);

c_proto static int new_dir(X509_LOOKUP * lu);

c_proto static void free_dir(X509_LOOKUP * lu);

c_proto static int add_cert_dir(BY_DIR * ctx, const char * dir, int type);

c_proto static int get_cert_by_subject(X509_LOOKUP * xl, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret);

c_proto static int get_cert_by_subject_ex(X509_LOOKUP * xl, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret, OSSL_LIB_CTX * libctx, const char * propq);

c_global static X509_LOOKUP_METHOD x509_dir_lookup = {
  "Load certs from files in a directory", new_dir, free_dir, ((void *)0), ((void *)0), dir_ctrl, get_cert_by_subject, ((void *)0),
  ((void *)0), ((void *)0), get_cert_by_subject_ex, ((void *)0)
};

c_fn X509_LOOKUP_METHOD * X509_LOOKUP_hash_dir(void) {
  return &x509_dir_lookup;
}

c_fn static int dir_ctrl(X509_LOOKUP * ctx, int cmd, const char * argp, long argl, char * * retp) {
  int ret = 0;
  BY_DIR * ld = (BY_DIR *)ctx->method_data;
  switch (cmd) {
  case 2:
    if (argl == 3) {
      const char * dir = ossl_safe_getenv(X509_get_default_cert_dir_env());
      if (dir)
        ret = add_cert_dir(ld, dir, 1);
      else
        ret = add_cert_dir(ld, X509_get_default_cert_dir(), 1);
      if (!ret) {
        (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 99, __func__), ERR_set_error)((11), (103), ((void *)0));
      }
    } else
      ret = add_cert_dir(ld, argp, (int)argl);
  break;
  }
  return ret;
}

c_fn static int new_dir(X509_LOOKUP * lu) {
  BY_DIR * a = CRYPTO_malloc((sizeof((*a))), "crypto/x509/by_dir.c", 110);
  if (a == ((void *)0))
    return 0;
  if ((a->buffer = BUF_MEM_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 116, __func__), ERR_set_error)((11), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  a->dirs = ((void *)0);
  a->lock = CRYPTO_THREAD_lock_new();
  if (a->lock == ((void *)0)) {
    BUF_MEM_free(a->buffer);
    (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 123, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  lu->method_data = a;
  return 1;
  err:
  CRYPTO_free(a, "crypto/x509/by_dir.c", 130);
  return 0;
}

c_fn static void by_dir_hash_free(BY_DIR_HASH * hash) {
  CRYPTO_free(hash, "crypto/x509/by_dir.c", 136);
}

c_fn static int by_dir_hash_cmp(const BY_DIR_HASH *const * a, const BY_DIR_HASH *const * b) {
  if ((*a)->hash > (*b)->hash)
    return 1;
  if ((*a)->hash < (*b)->hash)
    return -1;
  return 0;
}

c_fn static void by_dir_entry_free(BY_DIR_ENTRY * ent) {
  CRYPTO_free(ent->dir, "crypto/x509/by_dir.c", 151);
  sk_BY_DIR_HASH_pop_free(ent->hashes, by_dir_hash_free);
  CRYPTO_free(ent, "crypto/x509/by_dir.c", 153);
}

c_fn static void free_dir(X509_LOOKUP * lu) {
  BY_DIR * a = (BY_DIR *)lu->method_data;
  sk_BY_DIR_ENTRY_pop_free(a->dirs, by_dir_entry_free);
  BUF_MEM_free(a->buffer);
  CRYPTO_THREAD_lock_free(a->lock);
  CRYPTO_free(a, "crypto/x509/by_dir.c", 163);
}

c_fn static int add_cert_dir(BY_DIR * ctx, const char * dir, int type) {
  int j;
  size_t len;
  const char * s;
  const char * ss;
  const char * p;
  if (dir == ((void *)0) || *dir == '\x00') {
    (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 173, __func__), ERR_set_error)((11), (113), ((void *)0));
    return 0;
  }
  s = dir;
  p = s;
  do {
    if ((*p == ':') || (*p == '\x00')) {
      BY_DIR_ENTRY * ent;
      ss = s;
      s = p + 1;
      len = p - ss;
      if (len == 0)
        continue;
      for (j = 0; j < sk_BY_DIR_ENTRY_num(ctx->dirs); j++) {
        ent = sk_BY_DIR_ENTRY_value(ctx->dirs, j);
        if (strlen(ent->dir) == len && strncmp(ent->dir, ss, len) == 0)
          break;
      }
      if (j < sk_BY_DIR_ENTRY_num(ctx->dirs))
        continue;
      if (ctx->dirs == ((void *)0)) {
        ctx->dirs = sk_BY_DIR_ENTRY_new_null();
        if (!ctx->dirs) {
          (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 198, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
          return 0;
        }
      }
      ent = CRYPTO_malloc((sizeof((*ent))), "crypto/x509/by_dir.c", 202);
      if (ent == ((void *)0))
        return 0;
      ent->dir_type = type;
      ent->hashes = sk_BY_DIR_HASH_new(by_dir_hash_cmp);
      ent->dir = CRYPTO_strndup(ss, len, "crypto/x509/by_dir.c", 207);
      if (ent->dir == ((void *)0) || ent->hashes == ((void *)0)) {
        by_dir_entry_free(ent);
        return 0;
      }
      if (!sk_BY_DIR_ENTRY_push(ctx->dirs, ent)) {
        by_dir_entry_free(ent);
        (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 214, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
        return 0;
      }
    }
  } while (*p++ != '\x00');
  return 1;
}

c_union c2lean_anon_1 {
  X509 st_x509;
  X509_CRL crl;
};

c_fn static int get_cert_by_subject_ex(X509_LOOKUP * xl, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret, OSSL_LIB_CTX * libctx, const char * propq) {
  BY_DIR * ctx;
  union c2lean_anon_1 data;
  int res;
  int ok = 0;
  int i;
  int j;
  int k;
  unsigned long h;
  BUF_MEM * b = ((void *)0);
  X509_OBJECT stmp;
  X509_OBJECT * tmp = ((void *)0);
  const char * postfix = "";
  if (name == ((void *)0))
    return 0;
  stmp.type = type;
  if (type == X509_LU_X509) {
    data.st_x509.cert_info.subject = (X509_NAME *)name;
    stmp.data.x509 = &data.st_x509;
  } else
    if (type == X509_LU_CRL) {
      data.crl.crl.issuer = (X509_NAME *)name;
      stmp.data.crl = &data.crl;
      postfix = "r";
    } else {
      (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 250, __func__), ERR_set_error)((11), (112), ((void *)0));
      goto finish;
    }
  if ((b = BUF_MEM_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 255, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
    goto finish;
  }
  ctx = (BY_DIR *)xl->method_data;
  h = X509_NAME_hash_ex(name, libctx, propq, &i);
  if (i == 0)
    goto finish;
  for (i = 0; i < sk_BY_DIR_ENTRY_num(ctx->dirs); i++) {
    BY_DIR_ENTRY * ent;
    int idx;
    BY_DIR_HASH htmp;
    BY_DIR_HASH * hent;
    ent = sk_BY_DIR_ENTRY_value(ctx->dirs, i);
    j = (int)strlen(ent->dir) + 1 + 8 + 6 + 1 + 1;
    if (!BUF_MEM_grow(b, j)) {
      (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 271, __func__), ERR_set_error)((11), ((7 | (2 << 18L))), ((void *)0));
      goto finish;
    }
    if (type == X509_LU_CRL && ent->hashes) {
      htmp.hash = h;
      if (!CRYPTO_THREAD_read_lock(ctx->lock))
        goto finish;
      idx = sk_BY_DIR_HASH_find(ent->hashes, &htmp);
      if (idx >= 0) {
        hent = sk_BY_DIR_HASH_value(ent->hashes, idx);
        k = hent->suffix;
      } else {
        hent = ((void *)0);
        k = 0;
      }
      CRYPTO_THREAD_unlock(ctx->lock);
    } else {
      k = 0;
      hent = ((void *)0);
    }
    for (; ; ) {
      char c = '/';
      {
        snprintf(b->data, b->max, "%s%c%08lx.%s%d", ent->dir, c, h, postfix, k);
      }
      {
        struct stat st;
        if (lstat(b->data, &st) < 0)
          break;
        if (stat(b->data, &st) < 0) {
          k++;
          continue;
        }
      }
      res = 0;
      ERR_set_mark();
      if (type == X509_LU_X509)
        res = X509_load_cert_file_ex(xl, b->data, ent->dir_type, libctx, propq);
      else
        if (type == X509_LU_CRL)
          res = X509_load_crl_file(xl, b->data, ent->dir_type);
      ERR_pop_to_mark();
      res = 1;
      if (res == 0)
        break;
      k++;
    }
    if (k > 0) {
      struct stack_st_X509_OBJECT * objs;
      if (ossl_x509_store_read_lock(xl->store_ctx) == 0)
        goto finish;
      if (xl->store_ctx->objs_ht != ((void *)0)) {
        tmp = ossl_x509_store_ht_get_by_subject(xl->store_ctx, type, name);
      } else
        if ((objs = xl->store_ctx->objs) != ((void *)0)) {
          j = OPENSSL_sk_find(ossl_check_X509_OBJECT_sk_type(objs), ossl_check_X509_OBJECT_type(&stmp));
          tmp = ((X509_OBJECT *)OPENSSL_sk_value(ossl_check_const_X509_OBJECT_sk_type(objs), (j)));
        }
      X509_STORE_unlock(xl->store_ctx);
    } else {
      tmp = ((void *)0);
    }
    if (type == X509_LU_CRL && k > 0) {
      if (!CRYPTO_THREAD_write_lock(ctx->lock))
        goto finish;
      if (hent == ((void *)0)) {
        htmp.hash = h;
        idx = sk_BY_DIR_HASH_find(ent->hashes, &htmp);
        hent = sk_BY_DIR_HASH_value(ent->hashes, idx);
      }
      if (hent == ((void *)0)) {
        hent = CRYPTO_malloc((sizeof((*hent))), "crypto/x509/by_dir.c", 396);
        if (hent == ((void *)0)) {
          CRYPTO_THREAD_unlock(ctx->lock);
          ok = 0;
          goto finish;
        }
        hent->hash = h;
        hent->suffix = k;
        if (!sk_BY_DIR_HASH_push(ent->hashes, hent)) {
          CRYPTO_THREAD_unlock(ctx->lock);
          CRYPTO_free(hent, "crypto/x509/by_dir.c", 406);
          (ERR_new(), ERR_set_debug("crypto/x509/by_dir.c", 407, __func__), ERR_set_error)((11), ((15 | (2 << 18L))), ((void *)0));
          ok = 0;
          goto finish;
        }
        sk_BY_DIR_HASH_sort(ent->hashes);
      } else
        if (hent->suffix < k) {
          hent->suffix = k;
        }
      CRYPTO_THREAD_unlock(ctx->lock);
    }
    if (tmp != ((void *)0)) {
      ok = 1;
      ret->type = tmp->type;
      memcpy(&ret->data, &tmp->data, (sizeof((ret->data))));
      ERR_clear_error();
      goto finish;
    }
  }
  finish:
  BUF_MEM_free(b);
  return ok;
}

c_fn static int get_cert_by_subject(X509_LOOKUP * xl, X509_LOOKUP_TYPE type, const X509_NAME * name, X509_OBJECT * ret) {
  return get_cert_by_subject_ex(xl, type, name, ret, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.ByDir
