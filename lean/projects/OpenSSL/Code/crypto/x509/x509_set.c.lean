import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.X509Set

open C99

c_tu_begin sourceTU "crypto/x509/x509_set.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct X509_POLICY_CACHE_st;

c_typedef struct X509_POLICY_CACHE_st X509_POLICY_CACHE;

c_fwd struct AUTHORITY_KEYID_st;

c_typedef struct AUTHORITY_KEYID_st AUTHORITY_KEYID;

c_fwd struct NAME_CONSTRAINTS_st;

c_typedef struct NAME_CONSTRAINTS_st NAME_CONSTRAINTS;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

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

c_proto int ASN1_STRING_copy(ASN1_STRING * dst, const ASN1_STRING * str);

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto extern void ASN1_INTEGER_free(ASN1_INTEGER * a);

c_proto extern void ASN1_TIME_free(ASN1_TIME * a);

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_PKEY_type(int type);

c_proto int EVP_PKEY_get_security_bits(const EVP_PKEY * pkey);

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

c_fwd struct x509_cert_aux_st;

c_typedef struct x509_cert_aux_st X509_CERT_AUX;

c_fwd struct x509_cinf_st;

c_typedef struct x509_cinf_st X509_CINF;

c_proto int X509_PUBKEY_set(X509_PUBKEY * * x, EVP_PKEY * pkey);

c_proto EVP_PKEY * X509_PUBKEY_get0(const X509_PUBKEY * key);

c_proto int X509_NAME_set(X509_NAME * * xn, const X509_NAME * name);

c_proto int X509_SIG_INFO_get(const X509_SIG_INFO * siginf, int * mdnid, int * pknid, int * secbits, uint32_t * flags);

c_proto long X509_get_version(const X509 * x);

c_fwd struct stack_st_GENERAL_NAME;

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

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

c_struct evp_pkey_asn1_method_st {
  int pkey_id;
  int pkey_base_id;
  unsigned long pkey_flags;
  char * pem_str;
  char * info;
  int (*pub_decode)(EVP_PKEY *, const X509_PUBKEY *);
  int (*pub_encode)(X509_PUBKEY *, const EVP_PKEY *);
  int (*pub_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*pub_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*priv_decode)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *);
  int (*priv_encode)(PKCS8_PRIV_KEY_INFO *, const EVP_PKEY *);
  int (*priv_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*pkey_size)(const EVP_PKEY *);
  int (*pkey_bits)(const EVP_PKEY *);
  int (*pkey_security_bits)(const EVP_PKEY *);
  int (*param_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*param_encode)(const EVP_PKEY *, unsigned char * *);
  int (*param_missing)(const EVP_PKEY *);
  int (*param_copy)(EVP_PKEY *, const EVP_PKEY *);
  int (*param_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*param_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*sig_print)(BIO *, const X509_ALGOR *, const ASN1_STRING *, int, ASN1_PCTX *);
  void (*pkey_free)(EVP_PKEY *);
  int (*pkey_ctrl)(EVP_PKEY *, int, long, void *);
  int (*old_priv_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*old_priv_encode)(const EVP_PKEY *, unsigned char * *);
  int (*item_verify)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, const X509_ALGOR *, const ASN1_BIT_STRING *, EVP_PKEY *);
  int (*item_sign)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, X509_ALGOR *, X509_ALGOR *, ASN1_BIT_STRING *);
  int (*siginf_set)(X509_SIG_INFO *, const X509_ALGOR *, const ASN1_STRING *);
  int (*pkey_check)(const EVP_PKEY *);
  int (*pkey_public_check)(const EVP_PKEY *);
  int (*pkey_param_check)(const EVP_PKEY *);
  int (*set_priv_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*set_pub_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*get_priv_key)(const EVP_PKEY *, unsigned char *, size_t *);
  int (*get_pub_key)(const EVP_PKEY *, unsigned char *, size_t *);
  size_t (*dirty_cnt)(const EVP_PKEY *);
  int (*export_to)(const EVP_PKEY *, void *, OSSL_FUNC_keymgmt_import_fn *, OSSL_LIB_CTX *, const char *);
  OSSL_CALLBACK * import_from;
  int (*copy)(EVP_PKEY *, EVP_PKEY *);
  int (*priv_decode_ex)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *, OSSL_LIB_CTX *, const char *);
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_struct X509_name_st {
  struct stack_st_X509_NAME_ENTRY * entries;
  int modified;
  BUF_MEM * bytes;
  unsigned char * canon_enc;
  int canon_enclen;
  uint64_t canon_hash;
};

c_struct x509_sig_info_st {
  int mdnid;
  int pknid;
  int secbits;
  uint32_t flags;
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

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_proto int ossl_x509_set1_time(int * modified, ASN1_TIME * * ptm, const ASN1_TIME * tm);

c_proto int ossl_x509_get_signature_info_ex(const X509 * x, int * mdnid, int * pknid, int * secbits, uint32_t * flags, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ossl_x509_get0_libctx(const X509 * x, OSSL_LIB_CTX * * libctx, const char * * propq);

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_asn1_find(int type);

c_fn int X509_set_version(X509 * x, long version) {
  if (x == ((void *)0))
    return 0;
  if (version == X509_get_version(x))
    return 1;
  if (version == 0) {
    ASN1_INTEGER_free(x->cert_info.version);
    x->cert_info.version = ((void *)0);
    x->cert_info.enc.modified = 1;
    return 1;
  }
  if (x->cert_info.version == ((void *)0)) {
    if ((x->cert_info.version = ASN1_INTEGER_new()) == ((void *)0))
      return 0;
  }
  if (!ASN1_INTEGER_set(x->cert_info.version, version))
    return 0;
  x->cert_info.enc.modified = 1;
  return 1;
}

c_fn int X509_set_serialNumber(X509 * x, ASN1_INTEGER * serial) {
  ASN1_INTEGER * in;
  if (x == ((void *)0))
    return 0;
  in = &x->cert_info.serialNumber;
  if (in != serial && !ASN1_STRING_copy(in, serial))
    return 0;
  x->cert_info.enc.modified = 1;
  return 1;
}

c_fn int X509_set_issuer_name(X509 * x, const X509_NAME * name) {
  if (x == ((void *)0) || !X509_NAME_set(&x->cert_info.issuer, name))
    return 0;
  x->cert_info.enc.modified = 1;
  return 1;
}

c_fn int X509_set_subject_name(X509 * x, const X509_NAME * name) {
  if (x == ((void *)0) || !X509_NAME_set(&x->cert_info.subject, name))
    return 0;
  x->cert_info.enc.modified = 1;
  return 1;
}

c_fn int ossl_x509_set1_time(int * modified, ASN1_TIME * * ptm, const ASN1_TIME * tm) {
  ASN1_TIME * new;
  if (*ptm == tm)
    return 1;
  new = ASN1_STRING_dup(tm);
  if (tm != ((void *)0) && new == ((void *)0))
    return 0;
  ASN1_TIME_free(*ptm);
  *ptm = new;
  if (modified != ((void *)0))
    *modified = 1;
  return 1;
}

c_fn int X509_set1_notBefore(X509 * x, const ASN1_TIME * tm) {
  if (x == ((void *)0) || tm == ((void *)0))
    return 0;
  return ossl_x509_set1_time(&x->cert_info.enc.modified, &x->cert_info.validity.notBefore, tm);
}

c_fn int X509_set1_notAfter(X509 * x, const ASN1_TIME * tm) {
  if (x == ((void *)0) || tm == ((void *)0))
    return 0;
  return ossl_x509_set1_time(&x->cert_info.enc.modified, &x->cert_info.validity.notAfter, tm);
}

c_fn int X509_set_pubkey(X509 * x, EVP_PKEY * pkey) {
  if (x == ((void *)0))
    return 0;
  if (!X509_PUBKEY_set(&(x->cert_info.key), pkey))
    return 0;
  x->cert_info.enc.modified = 1;
  return 1;
}

c_fn int X509_up_ref(X509 * x) {
  int i;
  if (!CRYPTO_UP_REF(&x->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return i > 1;
}

c_fn long X509_get_version(const X509 * x) {
  return ASN1_INTEGER_get(x->cert_info.version);
}

c_fn const ASN1_TIME * X509_get0_notBefore(const X509 * x) {
  return x->cert_info.validity.notBefore;
}

c_fn const ASN1_TIME * X509_get0_notAfter(const X509 * x) {
  return x->cert_info.validity.notAfter;
}

c_fn ASN1_TIME * X509_getm_notBefore(X509 * x) {
  return x->cert_info.validity.notBefore;
}

c_fn ASN1_TIME * X509_getm_notAfter(X509 * x) {
  return x->cert_info.validity.notAfter;
}

c_fn int X509_get_signature_type(const X509 * x) {
  return EVP_PKEY_type(OBJ_obj2nid(x->sig_alg.algorithm));
}

c_fn const X509_PUBKEY * X509_get_X509_PUBKEY(const X509 * x) {
  return x->cert_info.key;
}

c_fn const struct stack_st_X509_EXTENSION * X509_get0_extensions(const X509 * x) {
  return x->cert_info.extensions;
}

c_fn void X509_get0_uids(const X509 * x, const ASN1_BIT_STRING * * piuid, const ASN1_BIT_STRING * * psuid) {
  if (piuid != ((void *)0))
    *piuid = x->cert_info.issuerUID;
  if (psuid != ((void *)0))
    *psuid = x->cert_info.subjectUID;
}

c_fn const X509_ALGOR * X509_get0_tbs_sigalg(const X509 * x) {
  return &x->cert_info.signature;
}

c_fn int X509_SIG_INFO_get(const X509_SIG_INFO * siginf, int * mdnid, int * pknid, int * secbits, uint32_t * flags) {
  if (mdnid != ((void *)0))
    *mdnid = siginf->mdnid;
  if (pknid != ((void *)0))
    *pknid = siginf->pknid;
  if (secbits != ((void *)0))
    *secbits = siginf->secbits;
  if (flags != ((void *)0))
    *flags = siginf->flags;
  return (siginf->flags & 1) != 0;
}

c_fn void X509_SIG_INFO_set(X509_SIG_INFO * siginf, int mdnid, int pknid, int secbits, uint32_t flags) {
  siginf->mdnid = mdnid;
  siginf->pknid = pknid;
  siginf->secbits = secbits;
  siginf->flags = flags;
}

c_fn static int x509_sig_info_init(X509_SIG_INFO * siginf, const X509_ALGOR * alg, const ASN1_STRING * sig, const EVP_PKEY * pubkey, OSSL_LIB_CTX * libctx, const char * propq) {
  int pknid;
  int mdnid;
  int md_size;
  EVP_MD * md;
  const EVP_PKEY_ASN1_METHOD * ameth;
  siginf->mdnid = 0;
  siginf->pknid = 0;
  siginf->secbits = -1;
  siginf->flags = 0;
  if (!OBJ_find_sigid_algs(OBJ_obj2nid(alg->algorithm), &mdnid, &pknid) || pknid == 0) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_set.c", 220, __func__), ERR_set_error)((11), (144), ((void *)0));
    return 0;
  }
  siginf->mdnid = mdnid;
  siginf->pknid = pknid;
  switch (mdnid) {
  case 0:
    ameth = evp_pkey_asn1_find(pknid);
  if (ameth != ((void *)0) && ameth->siginf_set != ((void *)0) && ameth->siginf_set(siginf, alg, sig))
    break;
  if (pubkey != ((void *)0)) {
    int secbits;
    secbits = EVP_PKEY_get_security_bits(pubkey);
    if (secbits != 0) {
      siginf->secbits = secbits;
      break;
    }
  }
  (ERR_new(), ERR_set_debug("crypto/x509/x509_set.c", 242, __func__), ERR_set_error)((11), (142), ((void *)0));
  return 0;
  case 64:
    siginf->secbits = 63;
  break;
  case 4:
    siginf->secbits = 39;
  break;
  case 809:
    siginf->secbits = 105;
  break;
  default:
    {
      char md_name[80];
      ASN1_OBJECT * md_obj = OBJ_nid2obj(mdnid);
      if (md_obj == ((void *)0) || i2t_ASN1_OBJECT(md_name, (sizeof((md_name))), md_obj) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/x509/x509_set.c", 279, __func__), ERR_set_error)(11, 141, "nid=%d", mdnid);
        return 0;
      }
      md = EVP_MD_fetch(libctx, md_name, propq);
      if (md == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/x509/x509_set.c", 285, __func__), ERR_set_error)(11, 141, "nid=%d name=%s", mdnid, md_name);
        return 0;
      }
    }
  md_size = EVP_MD_get_size(md);
  EVP_MD_free(md);
  if (md_size <= 0)
    return 0;
  siginf->secbits = md_size * 4;
  break;
  }
  switch (mdnid) {
  case 64:
  case 672:
  case 673:
  case 674:
    siginf->flags |= 2;
  }
  siginf->flags |= 1;
  return 1;
}

c_fn int ossl_x509_get_signature_info_ex(const X509 * x, int * mdnid, int * pknid, int * secbits, uint32_t * flags, OSSL_LIB_CTX * libctx, const char * propq) {
  X509_SIG_INFO siginf;
  ERR_set_mark();
  (void)x509_sig_info_init(&siginf, &x->sig_alg, &x->signature, X509_PUBKEY_get0(x->cert_info.key), libctx, propq);
  ERR_pop_to_mark();
  return X509_SIG_INFO_get(&siginf, mdnid, pknid, secbits, flags);
}

c_fn int X509_get_signature_info(const X509 * x, int * mdnid, int * pknid, int * secbits, uint32_t * flags) {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  if (x == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x509_set.c", 327, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ossl_x509_get0_libctx(x, &libctx, &propq);
  return ossl_x509_get_signature_info_ex(x, mdnid, pknid, secbits, flags, libctx, propq);
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.X509Set
