import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.ByFile

open C99

c_tu_begin sourceTU "crypto/x509/by_file.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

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

c_typedef_fn int pem_password_cb(char *, int, int, void *);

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

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const BIO_METHOD * BIO_s_file(void);

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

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

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto void ERR_clear_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto char * ossl_safe_getenv(const char * name);

c_struct evp_cipher_info_st {
  const EVP_CIPHER * cipher;
  unsigned char iv[16];
};

c_typedef struct evp_cipher_info_st EVP_CIPHER_INFO;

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

c_struct private_key_st {
  int version;
  X509_ALGOR * enc_algor;
  ASN1_OCTET_STRING * enc_pkey;
  EVP_PKEY * dec_pkey;
  int key_length;
  char * key_data;
  int key_free;
  EVP_CIPHER_INFO cipher;
};

c_typedef struct private_key_st X509_PKEY;

c_struct X509_info_st {
  X509 * x509;
  X509_CRL * crl;
  X509_PKEY * x_pkey;
  EVP_CIPHER_INFO enc_cipher;
  int enc_len;
  char * enc_data;
};

c_typedef struct X509_info_st X509_INFO;

c_fwd struct stack_st_X509_INFO;

c_typedef void (*sk_X509_INFO_freefunc)(X509_INFO *);

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_X509_INFO_sk_type(const struct stack_st_X509_INFO * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_INFO_sk_type(struct stack_st_X509_INFO * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_X509_INFO_freefunc_type(sk_X509_INFO_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_fwd struct stack_st_OCSP_RESPONSE;

c_typedef enum { X509_LU_NONE = 0, X509_LU_X509, X509_LU_CRL } X509_LOOKUP_TYPE;

c_fwd struct stack_st_X509_LOOKUP;

c_fwd struct stack_st_X509_OBJECT;

c_typedef int (*X509_STORE_CTX_get_issuer_fn)(X509 * *, X509_STORE_CTX *, const X509 *);

c_typedef int (*X509_STORE_CTX_check_issued_fn)(X509_STORE_CTX *, const X509 *, const X509 *);

c_proto int X509_STORE_add_cert(X509_STORE * xs, const X509 * x);

c_proto int X509_STORE_add_crl(X509_STORE * xs, X509_CRL * x);

c_proto int X509_load_cert_file_ex(X509_LOOKUP * ctx, const char * file, int type, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int X509_load_cert_crl_file_ex(X509_LOOKUP * ctx, const char * file, int type, OSSL_LIB_CTX * libctx, const char * propq);

c_proto X509 * d2i_X509_bio(BIO * bp, X509 * * x509);

c_proto X509_CRL * d2i_X509_CRL_bio(BIO * bp, X509_CRL * * crl);

c_proto const char * X509_get_default_cert_file(void);

c_proto const char * X509_get_default_cert_file_env(void);

c_proto extern void X509_free(X509 * a);

c_proto X509 * X509_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto void X509_INFO_free(X509_INFO * a);

c_proto struct stack_st_X509_INFO * PEM_X509_INFO_read_bio_ex(BIO * bp, struct stack_st_X509_INFO * sk, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern X509 * PEM_read_bio_X509_AUX(BIO * out, X509 * * x, pem_password_cb * cb, void * u);

c_proto extern X509_CRL * PEM_read_bio_X509_CRL(BIO * out, X509_CRL * * x, pem_password_cb * cb, void * u);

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

c_proto static int by_file_ctrl(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret);

c_proto static int by_file_ctrl_ex(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret, OSSL_LIB_CTX * libctx, const char * propq);

c_global static X509_LOOKUP_METHOD x509_file_lookup = {
  "Load file into cache", ((void *)0), ((void *)0), ((void *)0), ((void *)0), by_file_ctrl, ((void *)0), ((void *)0),
  ((void *)0), ((void *)0), ((void *)0), by_file_ctrl_ex
};

c_fn X509_LOOKUP_METHOD * X509_LOOKUP_file(void) {
  return &x509_file_lookup;
}

c_fn static int by_file_ctrl_ex(X509_LOOKUP * ctx, int cmd, const char * argp, long argl, char * * ret, OSSL_LIB_CTX * libctx, const char * propq) {
  int ok = 0;
  const char * file;
  switch (cmd) {
  case 1:
    if (argl == 3) {
      file = ossl_safe_getenv(X509_get_default_cert_file_env());
      if (file)
        ok = (X509_load_cert_crl_file_ex(ctx, file, 1, libctx, propq) != 0);
      else
        ok = (X509_load_cert_crl_file_ex(ctx, X509_get_default_cert_file(), 1, libctx, propq) != 0);
      if (!ok)
        (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 70, __func__), ERR_set_error)((11), (104), ((void *)0));
    } else {
      if (argl == 1)
        ok = (X509_load_cert_crl_file_ex(ctx, argp, 1, libctx, propq) != 0);
      else
        ok = (X509_load_cert_file_ex(ctx, argp, (int)argl, libctx, propq) != 0);
    }
  break;
  }
  return ok;
}

c_fn static int by_file_ctrl(X509_LOOKUP * ctx, int cmd, const char * argp, long argl, char * * ret) {
  return by_file_ctrl_ex(ctx, cmd, argp, argl, ret, ((void *)0), ((void *)0));
}

c_fn int X509_load_cert_file_ex(X509_LOOKUP * ctx, const char * file, int type, OSSL_LIB_CTX * libctx, const char * propq) {
  BIO * in = ((void *)0);
  int count = 0;
  X509 * x = ((void *)0);
  if (file == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 100, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  in = BIO_new(BIO_s_file());
  if ((in == ((void *)0)) || ((int)BIO_ctrl(in, 108, 1 | 2, (char *)(file)) <= 0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 107, __func__), ERR_set_error)((11), ((32 | (2 << 18L))), ((void *)0));
    goto err;
  }
  x = X509_new_ex(libctx, propq);
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 113, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (type == 1) {
    for (; ; ) {
      ERR_set_mark();
      if (PEM_read_bio_X509_AUX(in, &x, ((void *)0), "") == ((void *)0)) {
        if ((ERR_GET_REASON(ERR_peek_last_error()) == 108) && (count > 0)) {
          ERR_pop_to_mark();
          break;
        } else {
          ERR_clear_last_mark();
          if (count == 0) {
            (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 127, __func__), ERR_set_error)((11), (135), ((void *)0));
          } else {
            (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 129, __func__), ERR_set_error)((11), ((9 | (2 << 18L))), ((void *)0));
            count = 0;
          }
          goto err;
        }
      }
      ERR_clear_last_mark();
      if (!X509_STORE_add_cert(ctx->store_ctx, x)) {
        count = 0;
        goto err;
      }
      X509_free(x);
      x = X509_new_ex(libctx, propq);
      if (x == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 147, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
        count = 0;
        goto err;
      }
      count++;
    }
  } else
    if (type == 2) {
      if (d2i_X509_bio(in, &x) == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 155, __func__), ERR_set_error)((11), (135), ((void *)0));
        goto err;
      }
      count = X509_STORE_add_cert(ctx->store_ctx, x);
    } else {
      (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 160, __func__), ERR_set_error)((11), (100), ((void *)0));
      goto err;
    }
  err:
  X509_free(x);
  BIO_free(in);
  return count;
}

c_fn int X509_load_cert_file(X509_LOOKUP * ctx, const char * file, int type) {
  return X509_load_cert_file_ex(ctx, file, type, ((void *)0), ((void *)0));
}

c_fn int X509_load_crl_file(X509_LOOKUP * ctx, const char * file, int type) {
  BIO * in = ((void *)0);
  int count = 0;
  X509_CRL * x = ((void *)0);
  if (file == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 181, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  in = BIO_new(BIO_s_file());
  if ((in == ((void *)0)) || ((int)BIO_ctrl(in, 108, 1 | 2, (char *)(file)) <= 0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 188, __func__), ERR_set_error)((11), ((32 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (type == 1) {
    for (; ; ) {
      x = PEM_read_bio_X509_CRL(in, ((void *)0), ((void *)0), "");
      if (x == ((void *)0)) {
        if ((ERR_GET_REASON(ERR_peek_last_error()) == 108) && (count > 0)) {
          ERR_clear_error();
          break;
        } else {
          if (count == 0) {
            (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 201, __func__), ERR_set_error)((11), (137), ((void *)0));
          } else {
            (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 203, __func__), ERR_set_error)((11), ((9 | (2 << 18L))), ((void *)0));
            count = 0;
          }
          goto err;
        }
      }
      if (!X509_STORE_add_crl(ctx->store_ctx, x)) {
        count = 0;
        goto err;
      }
      count++;
      X509_CRL_free(x);
      x = ((void *)0);
    }
  } else
    if (type == 2) {
      x = d2i_X509_CRL_bio(in, ((void *)0));
      if (x == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 220, __func__), ERR_set_error)((11), (137), ((void *)0));
        goto err;
      }
      count = X509_STORE_add_crl(ctx->store_ctx, x);
    } else {
      (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 225, __func__), ERR_set_error)((11), (100), ((void *)0));
      goto err;
    }
  err:
  X509_CRL_free(x);
  BIO_free(in);
  return count;
}

c_fn int X509_load_cert_crl_file_ex(X509_LOOKUP * ctx, const char * file, int type, OSSL_LIB_CTX * libctx, const char * propq) {
  struct stack_st_X509_INFO * inf = ((void *)0);
  X509_INFO * itmp = ((void *)0);
  BIO * in = ((void *)0);
  int i;
  int count = 0;
  if (type != 1)
    return X509_load_cert_file_ex(ctx, file, type, libctx, propq);
  in = BIO_new_file(file, "r");
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 250, __func__), ERR_set_error)((11), ((32 | (2 << 18L))), ((void *)0));
    return 0;
  }
  inf = PEM_X509_INFO_read_bio_ex(in, ((void *)0), ((void *)0), "", libctx, propq);
  BIO_free(in);
  if (inf == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 256, __func__), ERR_set_error)((11), ((9 | (2 << 18L))), ((void *)0));
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_X509_INFO_sk_type(inf)); i++) {
    itmp = ((X509_INFO *)OPENSSL_sk_value(ossl_check_const_X509_INFO_sk_type(inf), (i)));
    if (itmp->x509) {
      if (!X509_STORE_add_cert(ctx->store_ctx, itmp->x509)) {
        count = 0;
        goto err;
      }
      count++;
    }
    if (itmp->crl) {
      if (!X509_STORE_add_crl(ctx->store_ctx, itmp->crl)) {
        count = 0;
        goto err;
      }
      count++;
    }
  }
  if (count == 0)
    (ERR_new(), ERR_set_debug("crypto/x509/by_file.c", 277, __func__), ERR_set_error)((11), (136), ((void *)0));
  err:
  OPENSSL_sk_pop_free(ossl_check_X509_INFO_sk_type(inf), ossl_check_X509_INFO_freefunc_type(X509_INFO_free));
  return count;
}

c_fn int X509_load_cert_crl_file(X509_LOOKUP * ctx, const char * file, int type) {
  return X509_load_cert_crl_file_ex(ctx, file, type, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.ByFile
