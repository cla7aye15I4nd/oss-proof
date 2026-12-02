import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoX509.XPubkey

open C99

c_tu_begin sourceTU "crypto/x509/x_pubkey.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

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

c_fwd struct ossl_encoder_ctx_st;

c_typedef struct ossl_encoder_ctx_st OSSL_ENCODER_CTX;

c_fwd struct ossl_decoder_ctx_st;

c_typedef struct ossl_decoder_ctx_st OSSL_DECODER_CTX;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_fwd struct stack_st_X509_ALGOR;

c_struct ASN1_ENCODING_st {
  unsigned char * enc;
  long len;
  int modified;
};

c_typedef struct ASN1_ENCODING_st ASN1_ENCODING;

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

c_fwd struct ASN1_TLC_st;

c_typedef struct ASN1_TLC_st ASN1_TLC;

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

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto extern ASN1_BIT_STRING * ASN1_BIT_STRING_new(void);

c_proto extern void ASN1_BIT_STRING_free(ASN1_BIT_STRING * a);

c_proto extern const ASN1_ITEM * ASN1_BIT_STRING_it(void);

c_proto int ASN1_BIT_STRING_set1(ASN1_BIT_STRING * abs, const uint8_t * data, size_t length, int unused_bits);

c_proto ASN1_VALUE * ASN1_item_new(const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_new_ex(const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void ASN1_item_free(ASN1_VALUE * val, const ASN1_ITEM * it);

c_proto ASN1_VALUE * ASN1_item_d2i_ex(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_VALUE * ASN1_item_d2i(ASN1_VALUE * * val, const unsigned char * * in, long len, const ASN1_ITEM * it);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto int ASN1_item_print(BIO * out, const ASN1_VALUE * ifld, int indent, const ASN1_ITEM * it, const ASN1_PCTX * pctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_struct ASN1_TLC_st {
  char valid;
  int ret;
  long plen;
  int ptag;
  int pclass;
  int hdrlen;
};

c_typedef_fn int ASN1_ex_d2i(ASN1_VALUE * *, const unsigned char * *, long, const ASN1_ITEM *, int, int, char, ASN1_TLC *);

c_typedef_fn int ASN1_ex_d2i_ex(ASN1_VALUE * *, const unsigned char * *, long, const ASN1_ITEM *, int, int, char, ASN1_TLC *, OSSL_LIB_CTX *, const char *);

c_typedef_fn int ASN1_ex_i2d(const ASN1_VALUE * *, unsigned char * *, const ASN1_ITEM *, int, int);

c_typedef_fn int ASN1_ex_new_func(ASN1_VALUE * *, const ASN1_ITEM *);

c_typedef_fn int ASN1_ex_new_ex_func(ASN1_VALUE * *, const ASN1_ITEM *, OSSL_LIB_CTX *, const char *);

c_typedef_fn void ASN1_ex_free_func(ASN1_VALUE * *, const ASN1_ITEM *);

c_typedef_fn int ASN1_ex_print_func(BIO *, const ASN1_VALUE * *, int, const char *, const ASN1_PCTX *);

c_struct ASN1_EXTERN_FUNCS_st {
  void * app_data;
  ASN1_ex_new_func * asn1_ex_new;
  ASN1_ex_free_func * asn1_ex_free;
  ASN1_ex_free_func * asn1_ex_clear;
  ASN1_ex_d2i * asn1_ex_d2i;
  ASN1_ex_i2d * asn1_ex_i2d;
  ASN1_ex_print_func * asn1_ex_print;
  ASN1_ex_new_ex_func * asn1_ex_new_ex;
  ASN1_ex_d2i_ex * asn1_ex_d2i_ex;
};

c_typedef struct ASN1_EXTERN_FUNCS_st ASN1_EXTERN_FUNCS;

c_proto int ASN1_item_ex_i2d(const ASN1_VALUE * * pval, unsigned char * * out, const ASN1_ITEM * it, int tag, int aclass);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_set_type(EVP_PKEY * pkey, int type);

c_proto extern int EVP_PKEY_assign(EVP_PKEY * pkey, int type, void * key);

c_proto extern struct rsa_st * EVP_PKEY_get1_RSA(EVP_PKEY * pkey);

c_proto extern struct dsa_st * EVP_PKEY_get1_DSA(EVP_PKEY * pkey);

c_proto extern struct dh_st * EVP_PKEY_get1_DH(EVP_PKEY * pkey);

c_proto extern struct ec_key_st * EVP_PKEY_get1_EC_KEY(EVP_PKEY * pkey);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto EVP_PKEY * EVP_PKEY_dup(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_eq(const EVP_PKEY * a, const EVP_PKEY * b);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern void RSA_free(RSA * r);

c_proto extern void DH_free(DH * dh);

c_proto extern void DSA_free(DSA * r);

c_proto extern void DSA_get0_pqg(const DSA * d, const BIGNUM * * p, const BIGNUM * * q, const BIGNUM * * g);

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

c_proto extern X509_ALGOR * X509_ALGOR_dup(const X509_ALGOR * a);

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto int X509_ALGOR_cmp(const X509_ALGOR * a, const X509_ALGOR * b);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern const ASN1_ITEM * X509_ALGOR_it(void);

c_proto extern X509_PUBKEY * X509_PUBKEY_new(void);

c_proto extern void X509_PUBKEY_free(X509_PUBKEY * a);

c_proto extern X509_PUBKEY * d2i_X509_PUBKEY(X509_PUBKEY * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_PUBKEY(const X509_PUBKEY * a, unsigned char * * out);

c_proto extern const ASN1_ITEM * X509_PUBKEY_it(void);

c_proto EVP_PKEY * X509_PUBKEY_get0(const X509_PUBKEY * key);

c_proto EVP_PKEY * X509_PUBKEY_get(const X509_PUBKEY * key);

c_proto extern int i2d_PUBKEY(const EVP_PKEY * a, unsigned char * * out);

c_proto EVP_PKEY * d2i_PUBKEY_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern DSA * d2i_DSA_PUBKEY(DSA * * a, const unsigned char * * in, long len);

c_proto void X509_PUBKEY_set0_public_key(X509_PUBKEY * pub, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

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

c_proto void ossl_asn1_bit_string_set_unused_bits(ASN1_STRING * str, unsigned int num);

c_proto int asn1_item_embed_d2i(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx, int depth, OSSL_LIB_CTX * libctx, const char * propq);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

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

c_proto void ossl_ecx_key_free(ECX_KEY * key);

c_proto ECX_KEY * ossl_evp_pkey_get1_X25519(EVP_PKEY * pkey);

c_proto ECX_KEY * ossl_evp_pkey_get1_X448(EVP_PKEY * pkey);

c_proto ECX_KEY * ossl_evp_pkey_get1_ED25519(EVP_PKEY * pkey);

c_proto ECX_KEY * ossl_evp_pkey_get1_ED448(EVP_PKEY * pkey);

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

c_proto EVP_PKEY * ossl_d2i_PUBKEY_legacy(EVP_PKEY * * a, const unsigned char * * pp, long length);

c_proto void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx);

c_proto int OSSL_DECODER_from_data(OSSL_DECODER_CTX * ctx, const unsigned char * * pdata, size_t * pdata_len);

c_proto OSSL_DECODER_CTX * OSSL_DECODER_CTX_new_for_pkey(EVP_PKEY * * pkey, const char * input_type, const char * input_struct, const char * keytype, int selection, OSSL_LIB_CTX * libctx, const char * propquery);

c_proto void OSSL_ENCODER_CTX_free(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_CTX_get_num_encoders(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_to_bio(OSSL_ENCODER_CTX * ctx, BIO * out);

c_proto int OSSL_ENCODER_to_data(OSSL_ENCODER_CTX * ctx, unsigned char * * pdata, size_t * pdata_len);

c_proto OSSL_ENCODER_CTX * OSSL_ENCODER_CTX_new_for_pkey(const EVP_PKEY * pkey, int selection, const char * output_type, const char * output_struct, const char * propquery);

c_struct X509_pubkey_st {
  X509_ALGOR * algor;
  ASN1_BIT_STRING * public_key;
  EVP_PKEY * pkey;
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int flag_force_legacy : 1;
};

c_proto static int x509_pubkey_decode(EVP_PKEY * * pk, const X509_PUBKEY * key);

c_fn static int x509_pubkey_set0_libctx(X509_PUBKEY * x, OSSL_LIB_CTX * libctx, const char * propq) {
  if (x != ((void *)0)) {
    x->libctx = libctx;
    CRYPTO_free(x->propq, "crypto/x509/x_pubkey.c", 51);
    x->propq = ((void *)0);
    if (propq != ((void *)0)) {
      x->propq = CRYPTO_strdup(propq, "crypto/x509/x_pubkey.c", 54);
      if (x->propq == ((void *)0))
        return 0;
    }
  }
  return 1;
}

c_global static const ASN1_TEMPLATE X509_PUBKEY_INTERNAL_seq_tt[2] = { { (0), (0), __builtin_offsetof(X509_PUBKEY, algor), "algor", (X509_ALGOR_it) }, { (0), (0), __builtin_offsetof(X509_PUBKEY, public_key), "public_key", (ASN1_BIT_STRING_it) } };

c_fn static const ASN1_ITEM * X509_PUBKEY_INTERNAL_it(void) {
  static const ASN1_ITEM local_it = { 1, 16, X509_PUBKEY_INTERNAL_seq_tt, (sizeof((X509_PUBKEY_INTERNAL_seq_tt))) / (sizeof(ASN1_TEMPLATE)), ((void *)0), (sizeof(X509_PUBKEY)), "X509_PUBKEY" };
  return &local_it;
}

c_fn X509_PUBKEY * ossl_d2i_X509_PUBKEY_INTERNAL(const unsigned char * * pp, long len, OSSL_LIB_CTX * libctx, const char * propq) {
  X509_PUBKEY * xpub = CRYPTO_zalloc((sizeof((*xpub))), "crypto/x509/x_pubkey.c", 69);
  if (xpub == ((void *)0))
    return ((void *)0);
  return (X509_PUBKEY *)ASN1_item_d2i_ex((ASN1_VALUE * *)&xpub, pp, len, (X509_PUBKEY_INTERNAL_it()), libctx, propq);
}

c_fn void ossl_X509_PUBKEY_INTERNAL_free(X509_PUBKEY * xpub) {
  ASN1_item_free((ASN1_VALUE *)xpub, (X509_PUBKEY_INTERNAL_it()));
}

c_fn static void x509_pubkey_ex_free(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  X509_PUBKEY * pubkey;
  if (pval != ((void *)0) && (pubkey = (X509_PUBKEY *)*pval) != ((void *)0)) {
    X509_ALGOR_free(pubkey->algor);
    ASN1_BIT_STRING_free(pubkey->public_key);
    EVP_PKEY_free(pubkey->pkey);
    CRYPTO_free(pubkey->propq, "crypto/x509/x_pubkey.c", 91);
    CRYPTO_free(pubkey, "crypto/x509/x_pubkey.c", 92);
    *pval = ((void *)0);
  }
}

c_fn static int x509_pubkey_ex_populate(ASN1_VALUE * * pval, const ASN1_ITEM * it) {
  X509_PUBKEY * pubkey = (X509_PUBKEY *)*pval;
  return (pubkey->algor != ((void *)0) || (pubkey->algor = X509_ALGOR_new()) != ((void *)0)) && (pubkey->public_key != ((void *)0) || (pubkey->public_key = ASN1_BIT_STRING_new()) != ((void *)0));
}

c_fn static int x509_pubkey_ex_new_ex(ASN1_VALUE * * pval, const ASN1_ITEM * it, OSSL_LIB_CTX * libctx, const char * propq) {
  X509_PUBKEY * ret;
  if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/x509/x_pubkey.c", 112)) == ((void *)0))
    return 0;
  if (!x509_pubkey_ex_populate((ASN1_VALUE * *)&ret, ((void *)0)) || !x509_pubkey_set0_libctx(ret, libctx, propq)) {
    x509_pubkey_ex_free((ASN1_VALUE * *)&ret, ((void *)0));
    ret = ((void *)0);
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 118, __func__), ERR_set_error)((13), ((11 | (2 << 18L))), ((void *)0));
  } else {
    *pval = (ASN1_VALUE *)ret;
  }
  return ret != ((void *)0);
}

c_fn static int x509_pubkey_ex_d2i_ex(ASN1_VALUE * * pval, const unsigned char * * in, long len, const ASN1_ITEM * it, int tag, int aclass, char opt, ASN1_TLC * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  const unsigned char * in_saved = *in;
  size_t publen;
  X509_PUBKEY * pubkey;
  int ret;
  OSSL_DECODER_CTX * dctx = ((void *)0);
  unsigned char * tmpbuf = ((void *)0);
  if (*pval == ((void *)0) && !x509_pubkey_ex_new_ex(pval, it, libctx, propq))
    return 0;
  if (!x509_pubkey_ex_populate(pval, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 142, __func__), ERR_set_error)((13), ((11 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if ((ret = asn1_item_embed_d2i(pval, in, len, (X509_PUBKEY_INTERNAL_it()), tag, aclass, opt, ctx, 0, ((void *)0), ((void *)0))) <= 0) {
    x509_pubkey_ex_free(pval, it);
    return ret;
  }
  publen = *in - in_saved;
  if (!__builtin_expect(!!((publen > 0) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 158, __func__), ERR_set_error)((13), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pubkey = (X509_PUBKEY *)*pval;
  EVP_PKEY_free(pubkey->pkey);
  pubkey->pkey = ((void *)0);
  ERR_set_mark();
  if ((ret = x509_pubkey_decode(&pubkey->pkey, pubkey)) == -1) {
    ERR_clear_last_mark();
    goto end;
  }
  if (ret <= 0 && !pubkey->flag_force_legacy) {
    const unsigned char * p;
    char txtoidname[50];
    size_t slen = publen;
    if (aclass != 0) {
      tmpbuf = CRYPTO_memdup((in_saved), publen, "crypto/x509/x_pubkey.c", 194);
      if (tmpbuf == ((void *)0))
        return 0;
      in_saved = tmpbuf;
      *tmpbuf = 32 | 16;
    }
    p = in_saved;
    if (OBJ_obj2nid(pubkey->algor->algorithm) == 919) {
      OPENSSL_strlcpy(txtoidname, "RSA", (sizeof((txtoidname))));
    } else
      if (OBJ_obj2txt(txtoidname, (sizeof((txtoidname))), pubkey->algor->algorithm, 0) <= 0) {
        ERR_clear_last_mark();
        goto end;
      }
    if ((dctx = OSSL_DECODER_CTX_new_for_pkey(&pubkey->pkey, "DER", "SubjectPublicKeyInfo", txtoidname, (((4 | 128)) | 2), pubkey->libctx, pubkey->propq)) != ((void *)0))
      if (OSSL_DECODER_from_data(dctx, &p, &slen)) {
        if (slen != 0) {
          ERR_clear_last_mark();
          (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 236, __func__), ERR_set_error)((13), (110), ((void *)0));
          goto end;
        }
      }
  }
  ERR_pop_to_mark();
  ret = 1;
  end:
  OSSL_DECODER_CTX_free(dctx);
  CRYPTO_free(tmpbuf, "crypto/x509/x_pubkey.c", 246);
  return ret;
}

c_fn static int x509_pubkey_ex_i2d(const ASN1_VALUE * * pval, unsigned char * * out, const ASN1_ITEM * it, int tag, int aclass) {
  return ASN1_item_ex_i2d(pval, out, (X509_PUBKEY_INTERNAL_it()), tag, aclass);
}

c_fn static int x509_pubkey_ex_print(BIO * out, const ASN1_VALUE * * pval, int indent, const char * fname, const ASN1_PCTX * pctx) {
  return ASN1_item_print(out, *pval, indent, (X509_PUBKEY_INTERNAL_it()), pctx);
}

c_global static const ASN1_EXTERN_FUNCS x509_pubkey_ff = {
  ((void *)0), ((void *)0), x509_pubkey_ex_free, 0, ((void *)0), x509_pubkey_ex_i2d, x509_pubkey_ex_print, x509_pubkey_ex_new_ex,
  x509_pubkey_ex_d2i_ex
};

c_fn const ASN1_ITEM * X509_PUBKEY_it(void) {
  static const ASN1_ITEM local_it = { 4, 16, ((void *)0), 0, &x509_pubkey_ff, 0, "X509_PUBKEY" };
  return &local_it;
}

c_fn X509_PUBKEY * d2i_X509_PUBKEY(X509_PUBKEY * * a, const unsigned char * * in, long len) {
  return (X509_PUBKEY *)ASN1_item_d2i((ASN1_VALUE * *)a, in, len, (X509_PUBKEY_it()));
}

c_fn int i2d_X509_PUBKEY(const X509_PUBKEY * a, unsigned char * * out) {
  return ASN1_item_i2d((const ASN1_VALUE *)a, out, (X509_PUBKEY_it()));
}

c_fn X509_PUBKEY * X509_PUBKEY_new(void) {
  return (X509_PUBKEY *)ASN1_item_new((X509_PUBKEY_it()));
}

c_fn void X509_PUBKEY_free(X509_PUBKEY * a) {
  ASN1_item_free((ASN1_VALUE *)a, (X509_PUBKEY_it()));
}

c_fn X509_PUBKEY * X509_PUBKEY_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  X509_PUBKEY * pubkey = ((void *)0);
  pubkey = (X509_PUBKEY *)ASN1_item_new_ex((X509_PUBKEY_it()), libctx, propq);
  if (!x509_pubkey_set0_libctx(pubkey, libctx, propq)) {
    X509_PUBKEY_free(pubkey);
    pubkey = ((void *)0);
  }
  return pubkey;
}

c_fn X509_PUBKEY * X509_PUBKEY_dup(const X509_PUBKEY * a) {
  X509_PUBKEY * pubkey = CRYPTO_zalloc((sizeof((*pubkey))), "crypto/x509/x_pubkey.c", 297);
  if (pubkey == ((void *)0))
    return ((void *)0);
  if (!x509_pubkey_set0_libctx(pubkey, a->libctx, a->propq)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 302, __func__), ERR_set_error)((11), ((11 | (2 << 18L))), ((void *)0));
    x509_pubkey_ex_free((ASN1_VALUE * *)&pubkey, (X509_PUBKEY_INTERNAL_it()));
    return ((void *)0);
  }
  if ((pubkey->algor = X509_ALGOR_dup(a->algor)) == ((void *)0) || (pubkey->public_key = ASN1_BIT_STRING_new()) == ((void *)0) || !ASN1_BIT_STRING_set1(pubkey->public_key, a->public_key->data, a->public_key->length, 0)) {
    x509_pubkey_ex_free((ASN1_VALUE * *)&pubkey, (X509_PUBKEY_INTERNAL_it()));
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 313, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (a->pkey != ((void *)0)) {
    ERR_set_mark();
    pubkey->pkey = EVP_PKEY_dup(a->pkey);
    if (pubkey->pkey == ((void *)0)) {
      pubkey->flag_force_legacy = 1;
      if (x509_pubkey_decode(&pubkey->pkey, pubkey) <= 0) {
        x509_pubkey_ex_free((ASN1_VALUE * *)&pubkey, (X509_PUBKEY_INTERNAL_it()));
        ERR_clear_last_mark();
        return ((void *)0);
      }
    }
    ERR_pop_to_mark();
  }
  return pubkey;
}

c_fn int X509_PUBKEY_set(X509_PUBKEY * * x, EVP_PKEY * pkey) {
  X509_PUBKEY * pk = ((void *)0);
  if (x == ((void *)0) || pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 339, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (pkey->ameth != ((void *)0)) {
    if ((pk = X509_PUBKEY_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 345, __func__), ERR_set_error)((11), ((13 | (2 << 18L))), ((void *)0));
      goto error;
    }
    if (pkey->ameth->pub_encode != ((void *)0)) {
      if (!pkey->ameth->pub_encode(pk, pkey)) {
        (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 350, __func__), ERR_set_error)((11), (126), ((void *)0));
        goto error;
      }
    } else {
      (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 354, __func__), ERR_set_error)((11), (124), ((void *)0));
      goto error;
    }
  } else
    if (((pkey)->keymgmt != ((void *)0))) {
      unsigned char * der = ((void *)0);
      size_t derlen = 0;
      OSSL_ENCODER_CTX * ectx = OSSL_ENCODER_CTX_new_for_pkey(pkey, (((4 | 128)) | 2), "DER", "SubjectPublicKeyInfo", ((void *)0));
      if (OSSL_ENCODER_to_data(ectx, &der, &derlen)) {
        const unsigned char * pder = der;
        pk = d2i_X509_PUBKEY(((void *)0), &pder, (long)derlen);
      }
      OSSL_ENCODER_CTX_free(ectx);
      CRYPTO_free(der, "crypto/x509/x_pubkey.c", 371);
    }
  if (pk == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 375, __func__), ERR_set_error)((11), (111), ((void *)0));
    goto error;
  }
  if (*x != ((void *)0) && !x509_pubkey_set0_libctx(pk, (*x)->libctx, (*x)->propq))
    goto error;
  X509_PUBKEY_free(*x);
  if (!EVP_PKEY_up_ref(pkey)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 385, __func__), ERR_set_error)((11), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto error;
  }
  *x = pk;
  if (pk->pkey != ((void *)0))
    EVP_PKEY_free(pk->pkey);
  pk->pkey = pkey;
  return 1;
  error:
  X509_PUBKEY_free(pk);
  return 0;
}

c_fn static int x509_pubkey_decode(EVP_PKEY * * ppkey, const X509_PUBKEY * key) {
  EVP_PKEY * pkey;
  int nid;
  nid = OBJ_obj2nid(key->algor->algorithm);
  if (!key->flag_force_legacy)
    return 0;
  if (nid == 919)
    nid = 6;
  pkey = EVP_PKEY_new();
  if (pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 439, __func__), ERR_set_error)((11), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  if (!EVP_PKEY_set_type(pkey, nid)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 444, __func__), ERR_set_error)((11), (111), ((void *)0));
    goto error;
  }
  if (pkey->ameth->pub_decode) {
    if (!pkey->ameth->pub_decode(pkey, key))
      goto error;
  } else {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 457, __func__), ERR_set_error)((11), (124), ((void *)0));
    goto error;
  }
  *ppkey = pkey;
  return 1;
  error:
  EVP_PKEY_free(pkey);
  return 0;
}

c_fn EVP_PKEY * X509_PUBKEY_get0(const X509_PUBKEY * key) {
  if (key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 472, __func__), ERR_set_error)((11), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (key->pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 478, __func__), ERR_set_error)((6), (114), ((void *)0));
    return ((void *)0);
  }
  return key->pkey;
}

c_fn EVP_PKEY * X509_PUBKEY_get(const X509_PUBKEY * key) {
  EVP_PKEY * ret = X509_PUBKEY_get0(key);
  if (ret != ((void *)0) && !EVP_PKEY_up_ref(ret)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 490, __func__), ERR_set_error)((11), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    ret = ((void *)0);
  }
  return ret;
}

c_fn static EVP_PKEY * d2i_PUBKEY_int(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq, unsigned int force_legacy, X509_PUBKEY * (*d2i_x509_pubkey)(X509_PUBKEY * *, const unsigned char * *, long)) {
  X509_PUBKEY * xpk;
  X509_PUBKEY * xpk2 = ((void *)0);
  X509_PUBKEY * * pxpk = ((void *)0);
  EVP_PKEY * pktmp = ((void *)0);
  const unsigned char * q;
  q = *pp;
  if (libctx != ((void *)0) || propq != ((void *)0) || force_legacy) {
    xpk2 = CRYPTO_zalloc((sizeof((*xpk2))), "crypto/x509/x_pubkey.c", 520);
    if (xpk2 == ((void *)0))
      return ((void *)0);
    if (!x509_pubkey_set0_libctx(xpk2, libctx, propq))
      goto end;
    xpk2->flag_force_legacy = !!force_legacy;
    pxpk = &xpk2;
  }
  xpk = d2i_x509_pubkey(pxpk, &q, length);
  if (xpk == ((void *)0))
    goto end;
  pktmp = X509_PUBKEY_get(xpk);
  X509_PUBKEY_free(xpk);
  xpk2 = ((void *)0);
  if (pktmp == ((void *)0))
    goto end;
  *pp = q;
  if (a != ((void *)0)) {
    EVP_PKEY_free(*a);
    *a = pktmp;
  }
  end:
  X509_PUBKEY_free(xpk2);
  return pktmp;
}

c_fn EVP_PKEY * ossl_d2i_PUBKEY_legacy(EVP_PKEY * * a, const unsigned char * * pp, long length) {
  return d2i_PUBKEY_int(a, pp, length, ((void *)0), ((void *)0), 1, d2i_X509_PUBKEY);
}

c_fn EVP_PKEY * d2i_PUBKEY_ex(EVP_PKEY * * a, const unsigned char * * pp, long length, OSSL_LIB_CTX * libctx, const char * propq) {
  return d2i_PUBKEY_int(a, pp, length, libctx, propq, 0, d2i_X509_PUBKEY);
}

c_fn EVP_PKEY * d2i_PUBKEY(EVP_PKEY * * a, const unsigned char * * pp, long length) {
  return d2i_PUBKEY_ex(a, pp, length, ((void *)0), ((void *)0));
}

c_fn int i2d_PUBKEY(const EVP_PKEY * a, unsigned char * * pp) {
  int ret = -1;
  if (a == ((void *)0))
    return 0;
  if (a->ameth != ((void *)0)) {
    X509_PUBKEY * xpk = ((void *)0);
    if ((xpk = X509_PUBKEY_new()) == ((void *)0))
      return -1;
    if (a->ameth->pub_encode != ((void *)0) && a->ameth->pub_encode(xpk, a)) {
      xpk->pkey = (EVP_PKEY *)a;
      ret = i2d_X509_PUBKEY(xpk, pp);
      xpk->pkey = ((void *)0);
    }
    X509_PUBKEY_free(xpk);
  } else
    if (a->keymgmt != ((void *)0)) {
      OSSL_ENCODER_CTX * ctx = OSSL_ENCODER_CTX_new_for_pkey(a, (((4 | 128)) | 2), "DER", "SubjectPublicKeyInfo", ((void *)0));
      BIO * out = BIO_new(BIO_s_mem());
      BUF_MEM * buf = ((void *)0);
      if (OSSL_ENCODER_CTX_get_num_encoders(ctx) != 0 && out != ((void *)0) && OSSL_ENCODER_to_bio(ctx, out) && BIO_ctrl(out, 115, 0, (char *)(&buf)) > 0) {
        ret = (int)buf->length;
        if (pp != ((void *)0)) {
          if (*pp == ((void *)0)) {
            *pp = (unsigned char *)buf->data;
            buf->length = 0;
            buf->data = ((void *)0);
          } else {
            memcpy(*pp, buf->data, ret);
            *pp += ret;
          }
        }
      }
      BIO_free(out);
      OSSL_ENCODER_CTX_free(ctx);
    }
  return ret;
}

c_fn RSA * d2i_RSA_PUBKEY(RSA * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * pkey;
  RSA * key = ((void *)0);
  const unsigned char * q;
  q = *pp;
  pkey = ossl_d2i_PUBKEY_legacy(((void *)0), &q, length);
  if (pkey == ((void *)0))
    return ((void *)0);
  key = EVP_PKEY_get1_RSA(pkey);
  EVP_PKEY_free(pkey);
  if (key == ((void *)0))
    return ((void *)0);
  *pp = q;
  if (a != ((void *)0)) {
    RSA_free(*a);
    *a = key;
  }
  return key;
}

c_fn int i2d_RSA_PUBKEY(const RSA * a, unsigned char * * pp) {
  EVP_PKEY * pktmp;
  int ret;
  if (!a)
    return 0;
  pktmp = EVP_PKEY_new();
  if (pktmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 647, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)EVP_PKEY_assign((pktmp), 6, ((RSA *)a));
  ret = i2d_PUBKEY(pktmp, pp);
  pktmp->pkey.ptr = ((void *)0);
  EVP_PKEY_free(pktmp);
  return ret;
}

c_fn DH * ossl_d2i_DH_PUBKEY(DH * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * pkey;
  DH * key = ((void *)0);
  const unsigned char * q;
  q = *pp;
  pkey = ossl_d2i_PUBKEY_legacy(((void *)0), &q, length);
  if (pkey == ((void *)0))
    return ((void *)0);
  if (EVP_PKEY_get_id(pkey) == 28)
    key = EVP_PKEY_get1_DH(pkey);
  EVP_PKEY_free(pkey);
  if (key == ((void *)0))
    return ((void *)0);
  *pp = q;
  if (a != ((void *)0)) {
    DH_free(*a);
    *a = key;
  }
  return key;
}

c_fn int ossl_i2d_DH_PUBKEY(const DH * a, unsigned char * * pp) {
  EVP_PKEY * pktmp;
  int ret;
  if (!a)
    return 0;
  pktmp = EVP_PKEY_new();
  if (pktmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 689, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)EVP_PKEY_assign((pktmp), 28, ((DH *)a));
  ret = i2d_PUBKEY(pktmp, pp);
  pktmp->pkey.ptr = ((void *)0);
  EVP_PKEY_free(pktmp);
  return ret;
}

c_fn DH * ossl_d2i_DHx_PUBKEY(DH * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * pkey;
  DH * key = ((void *)0);
  const unsigned char * q;
  q = *pp;
  pkey = ossl_d2i_PUBKEY_legacy(((void *)0), &q, length);
  if (pkey == ((void *)0))
    return ((void *)0);
  if (EVP_PKEY_get_id(pkey) == 920)
    key = EVP_PKEY_get1_DH(pkey);
  EVP_PKEY_free(pkey);
  if (key == ((void *)0))
    return ((void *)0);
  *pp = q;
  if (a != ((void *)0)) {
    DH_free(*a);
    *a = key;
  }
  return key;
}

c_fn int ossl_i2d_DHx_PUBKEY(const DH * a, unsigned char * * pp) {
  EVP_PKEY * pktmp;
  int ret;
  if (!a)
    return 0;
  pktmp = EVP_PKEY_new();
  if (pktmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 730, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)EVP_PKEY_assign(pktmp, 920, (DH *)a);
  ret = i2d_PUBKEY(pktmp, pp);
  pktmp->pkey.ptr = ((void *)0);
  EVP_PKEY_free(pktmp);
  return ret;
}

c_fn DSA * d2i_DSA_PUBKEY(DSA * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * pkey;
  DSA * key = ((void *)0);
  const unsigned char * q;
  q = *pp;
  pkey = ossl_d2i_PUBKEY_legacy(((void *)0), &q, length);
  if (pkey == ((void *)0))
    return ((void *)0);
  key = EVP_PKEY_get1_DSA(pkey);
  EVP_PKEY_free(pkey);
  if (key == ((void *)0))
    return ((void *)0);
  *pp = q;
  if (a != ((void *)0)) {
    DSA_free(*a);
    *a = key;
  }
  return key;
}

c_fn DSA * ossl_d2i_DSA_PUBKEY(DSA * * a, const unsigned char * * pp, long length) {
  DSA * key = ((void *)0);
  const unsigned char * data;
  const BIGNUM * p;
  const BIGNUM * q;
  const BIGNUM * g;
  data = *pp;
  key = d2i_DSA_PUBKEY(((void *)0), &data, length);
  if (key == ((void *)0))
    return ((void *)0);
  DSA_get0_pqg(key, &p, &q, &g);
  if (p == ((void *)0) || q == ((void *)0) || g == ((void *)0)) {
    DSA_free(key);
    return ((void *)0);
  }
  *pp = data;
  if (a != ((void *)0)) {
    DSA_free(*a);
    *a = key;
  }
  return key;
}

c_fn int i2d_DSA_PUBKEY(const DSA * a, unsigned char * * pp) {
  EVP_PKEY * pktmp;
  int ret;
  if (!a)
    return 0;
  pktmp = EVP_PKEY_new();
  if (pktmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 796, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)EVP_PKEY_assign((pktmp), 116, ((DSA *)a));
  ret = i2d_PUBKEY(pktmp, pp);
  pktmp->pkey.ptr = ((void *)0);
  EVP_PKEY_free(pktmp);
  return ret;
}

c_fn EC_KEY * d2i_EC_PUBKEY(EC_KEY * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * pkey;
  EC_KEY * key = ((void *)0);
  const unsigned char * q;
  int type;
  q = *pp;
  pkey = ossl_d2i_PUBKEY_legacy(((void *)0), &q, length);
  if (pkey == ((void *)0))
    return ((void *)0);
  type = EVP_PKEY_get_id(pkey);
  if (type == 408 || type == 1172)
    key = EVP_PKEY_get1_EC_KEY(pkey);
  EVP_PKEY_free(pkey);
  if (key == ((void *)0))
    return ((void *)0);
  *pp = q;
  if (a != ((void *)0)) {
    EC_KEY_free(*a);
    *a = key;
  }
  return key;
}

c_fn int i2d_EC_PUBKEY(const EC_KEY * a, unsigned char * * pp) {
  EVP_PKEY * pktmp;
  int ret;
  if (a == ((void *)0))
    return 0;
  if ((pktmp = EVP_PKEY_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 841, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)EVP_PKEY_assign((pktmp), 408, ((EC_KEY *)a));
  ret = i2d_PUBKEY(pktmp, pp);
  pktmp->pkey.ptr = ((void *)0);
  EVP_PKEY_free(pktmp);
  return ret;
}

c_fn ECX_KEY * ossl_d2i_ED25519_PUBKEY(ECX_KEY * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * pkey;
  ECX_KEY * key = ((void *)0);
  const unsigned char * q;
  q = *pp;
  pkey = ossl_d2i_PUBKEY_legacy(((void *)0), &q, length);
  if (pkey == ((void *)0))
    return ((void *)0);
  key = ossl_evp_pkey_get1_ED25519(pkey);
  EVP_PKEY_free(pkey);
  if (key == ((void *)0))
    return ((void *)0);
  *pp = q;
  if (a != ((void *)0)) {
    ossl_ecx_key_free(*a);
    *a = key;
  }
  return key;
}

c_fn int ossl_i2d_ED25519_PUBKEY(const ECX_KEY * a, unsigned char * * pp) {
  EVP_PKEY * pktmp;
  int ret;
  if (a == ((void *)0))
    return 0;
  if ((pktmp = EVP_PKEY_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 883, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)EVP_PKEY_assign(pktmp, 1087, (ECX_KEY *)a);
  ret = i2d_PUBKEY(pktmp, pp);
  pktmp->pkey.ptr = ((void *)0);
  EVP_PKEY_free(pktmp);
  return ret;
}

c_fn ECX_KEY * ossl_d2i_ED448_PUBKEY(ECX_KEY * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * pkey;
  ECX_KEY * key = ((void *)0);
  const unsigned char * q;
  q = *pp;
  pkey = ossl_d2i_PUBKEY_legacy(((void *)0), &q, length);
  if (pkey == ((void *)0))
    return ((void *)0);
  if (EVP_PKEY_get_id(pkey) == 1088)
    key = ossl_evp_pkey_get1_ED448(pkey);
  EVP_PKEY_free(pkey);
  if (key == ((void *)0))
    return ((void *)0);
  *pp = q;
  if (a != ((void *)0)) {
    ossl_ecx_key_free(*a);
    *a = key;
  }
  return key;
}

c_fn int ossl_i2d_ED448_PUBKEY(const ECX_KEY * a, unsigned char * * pp) {
  EVP_PKEY * pktmp;
  int ret;
  if (a == ((void *)0))
    return 0;
  if ((pktmp = EVP_PKEY_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 925, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)EVP_PKEY_assign(pktmp, 1088, (ECX_KEY *)a);
  ret = i2d_PUBKEY(pktmp, pp);
  pktmp->pkey.ptr = ((void *)0);
  EVP_PKEY_free(pktmp);
  return ret;
}

c_fn ECX_KEY * ossl_d2i_X25519_PUBKEY(ECX_KEY * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * pkey;
  ECX_KEY * key = ((void *)0);
  const unsigned char * q;
  q = *pp;
  pkey = ossl_d2i_PUBKEY_legacy(((void *)0), &q, length);
  if (pkey == ((void *)0))
    return ((void *)0);
  if (EVP_PKEY_get_id(pkey) == 1034)
    key = ossl_evp_pkey_get1_X25519(pkey);
  EVP_PKEY_free(pkey);
  if (key == ((void *)0))
    return ((void *)0);
  *pp = q;
  if (a != ((void *)0)) {
    ossl_ecx_key_free(*a);
    *a = key;
  }
  return key;
}

c_fn int ossl_i2d_X25519_PUBKEY(const ECX_KEY * a, unsigned char * * pp) {
  EVP_PKEY * pktmp;
  int ret;
  if (a == ((void *)0))
    return 0;
  if ((pktmp = EVP_PKEY_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 967, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)EVP_PKEY_assign(pktmp, 1034, (ECX_KEY *)a);
  ret = i2d_PUBKEY(pktmp, pp);
  pktmp->pkey.ptr = ((void *)0);
  EVP_PKEY_free(pktmp);
  return ret;
}

c_fn ECX_KEY * ossl_d2i_X448_PUBKEY(ECX_KEY * * a, const unsigned char * * pp, long length) {
  EVP_PKEY * pkey;
  ECX_KEY * key = ((void *)0);
  const unsigned char * q;
  q = *pp;
  pkey = ossl_d2i_PUBKEY_legacy(((void *)0), &q, length);
  if (pkey == ((void *)0))
    return ((void *)0);
  if (EVP_PKEY_get_id(pkey) == 1035)
    key = ossl_evp_pkey_get1_X448(pkey);
  EVP_PKEY_free(pkey);
  if (key == ((void *)0))
    return ((void *)0);
  *pp = q;
  if (a != ((void *)0)) {
    ossl_ecx_key_free(*a);
    *a = key;
  }
  return key;
}

c_fn int ossl_i2d_X448_PUBKEY(const ECX_KEY * a, unsigned char * * pp) {
  EVP_PKEY * pktmp;
  int ret;
  if (a == ((void *)0))
    return 0;
  if ((pktmp = EVP_PKEY_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/x509/x_pubkey.c", 1009, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    return -1;
  }
  (void)EVP_PKEY_assign(pktmp, 1035, (ECX_KEY *)a);
  ret = i2d_PUBKEY(pktmp, pp);
  pktmp->pkey.ptr = ((void *)0);
  EVP_PKEY_free(pktmp);
  return ret;
}

c_fn void X509_PUBKEY_set0_public_key(X509_PUBKEY * pub, unsigned char * penc, int penclen) {
  ASN1_STRING_set0(pub->public_key, penc, penclen);
  ossl_asn1_bit_string_set_unused_bits(pub->public_key, 0);
}

c_fn int X509_PUBKEY_set0_param(X509_PUBKEY * pub, ASN1_OBJECT * aobj, int ptype, void * pval, unsigned char * penc, int penclen) {
  if (!X509_ALGOR_set0(pub->algor, aobj, ptype, pval))
    return 0;
  if (penc != ((void *)0))
    X509_PUBKEY_set0_public_key(pub, penc, penclen);
  return 1;
}

c_fn int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub) {
  if (ppkalg)
    *ppkalg = pub->algor->algorithm;
  if (pk) {
    *pk = pub->public_key->data;
    *ppklen = pub->public_key->length;
  }
  if (pa)
    *pa = pub->algor;
  return 1;
}

c_fn const ASN1_BIT_STRING * X509_get0_pubkey_bitstr(const X509 * x) {
  if (x == ((void *)0))
    return ((void *)0);
  return x->cert_info.key->public_key;
}

c_fn int X509_PUBKEY_eq(const X509_PUBKEY * a, const X509_PUBKEY * b) {
  X509_ALGOR * algA;
  X509_ALGOR * algB;
  EVP_PKEY * pA;
  EVP_PKEY * pB;
  if (a == b)
    return 1;
  if (a == ((void *)0) || b == ((void *)0))
    return 0;
  if (!X509_PUBKEY_get0_param(((void *)0), ((void *)0), ((void *)0), &algA, a) || algA == ((void *)0) || !X509_PUBKEY_get0_param(((void *)0), ((void *)0), ((void *)0), &algB, b) || algB == ((void *)0))
    return -2;
  if (X509_ALGOR_cmp(algA, algB) != 0)
    return 0;
  if ((pA = X509_PUBKEY_get0(a)) == ((void *)0) || (pB = X509_PUBKEY_get0(b)) == ((void *)0))
    return -2;
  return EVP_PKEY_eq(pA, pB);
}

c_fn int ossl_x509_PUBKEY_get0_libctx(OSSL_LIB_CTX * * plibctx, const char * * ppropq, const X509_PUBKEY * key) {
  if (plibctx)
    *plibctx = key->libctx;
  if (ppropq)
    *ppropq = key->propq;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoX509.XPubkey
