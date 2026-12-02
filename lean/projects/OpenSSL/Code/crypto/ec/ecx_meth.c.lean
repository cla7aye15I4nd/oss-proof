import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcxMeth

open C99

c_tu_begin sourceTU "crypto/ec/ecx_meth.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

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

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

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

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_keyexch_st;

c_typedef struct evp_keyexch_st EVP_KEYEXCH;

c_fwd struct evp_signature_st;

c_typedef struct evp_signature_st EVP_SIGNATURE;

c_fwd struct evp_asym_cipher_st;

c_typedef struct evp_asym_cipher_st EVP_ASYM_CIPHER;

c_fwd struct evp_kem_st;

c_typedef struct evp_kem_st EVP_KEM;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ec_key_method_st;

c_typedef struct ec_key_method_st EC_KEY_METHOD;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto void OSSL_PARAM_free(OSSL_PARAM * p);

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

c_proto int BIO_printf(BIO * bio, const char * format, ...);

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

c_proto extern int i2d_ASN1_OCTET_STRING(const ASN1_OCTET_STRING * a, unsigned char * * out);

c_proto int ASN1_buf_print(BIO * bp, const unsigned char * buf, size_t buflen, int off);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2ln(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int EVP_DigestVerifyInit(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, ENGINE * e, EVP_PKEY * pkey);

c_proto extern int EVP_PKEY_assign(EVP_PKEY * pkey, int type, void * key);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto void X509_SIG_INFO_set(X509_SIG_INFO * siginf, int mdnid, int pknid, int secbits, uint32_t flags);

c_proto int PKCS8_pkey_set0(PKCS8_PRIV_KEY_INFO * priv, ASN1_OBJECT * aobj, int version, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_set0_param(X509_PUBKEY * pub, ASN1_OBJECT * aobj, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int OSSL_PARAM_BLD_push_octet_string(OSSL_PARAM_BLD * bld, const char * key, const void * buf, size_t bsize);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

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

c_proto ECX_KEY * ossl_ecx_key_new(OSSL_LIB_CTX * libctx, ECX_KEY_TYPE type, int haspubkey, const char * propq);

c_proto void ossl_ecx_key_free(ECX_KEY * key);

c_proto ECX_KEY * ossl_ecx_key_dup(const ECX_KEY * key, int selection);

c_typedef enum { KEY_OP_PUBLIC, KEY_OP_PRIVATE, KEY_OP_KEYGEN } ecx_key_op_t;

c_proto ECX_KEY * ossl_ecx_key_op(const X509_ALGOR * palg, const unsigned char * p, int plen, int pkey_id, ecx_key_op_t op, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_ecx_key_fromdata(ECX_KEY * ecx, const OSSL_PARAM * param_pub_key, const OSSL_PARAM * param_priv_key, int include_private);

c_proto ECX_KEY * ossl_ecx_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_struct evp_pkey_ctx_st {
  int operation;
  OSSL_LIB_CTX * libctx;
  char * propquery;
  const char * keytype;
  EVP_KEYMGMT * keymgmt;
  union {
    struct {
      void * genctx;
    } keymgmt;
    struct {
      EVP_KEYEXCH * exchange;
      void * algctx;
    } kex;
    struct {
      EVP_SIGNATURE * signature;
      void * algctx;
    } sig;
    struct {
      EVP_ASYM_CIPHER * cipher;
      void * algctx;
    } ciph;
    struct {
      EVP_KEM * kem;
      void * algctx;
    } encap;
  } op;
  struct {
    char * dist_id_name;
    void * dist_id;
    size_t dist_id_len;
    unsigned int dist_id_set : 1;
  } cached_parameters;
  void * app_data;
  EVP_PKEY_gen_cb * pkey_gencb;
  int * keygen_info;
  int keygen_info_count;
  int legacy_keytype;
  EVP_PKEY * pkey;
  EVP_PKEY * peerkey;
  void * data;
  BIGNUM * rsa_pubexp;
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

c_struct ec_method_st {
  int flags;
  int field_type;
  int (*group_init)(EC_GROUP *);
  void (*group_finish)(EC_GROUP *);
  void (*group_clear_finish)(EC_GROUP *);
  int (*group_copy)(EC_GROUP *, const EC_GROUP *);
  int (*group_set_curve)(EC_GROUP *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*group_get_curve)(const EC_GROUP *, BIGNUM *, BIGNUM *, BIGNUM *, BN_CTX *);
  int (*group_get_degree)(const EC_GROUP *);
  int (*group_order_bits)(const EC_GROUP *);
  int (*group_check_discriminant)(const EC_GROUP *, BN_CTX *);
  int (*point_init)(EC_POINT *);
  void (*point_finish)(EC_POINT *);
  void (*point_clear_finish)(EC_POINT *);
  int (*point_copy)(EC_POINT *, const EC_POINT *);
  int (*point_set_to_infinity)(const EC_GROUP *, EC_POINT *);
  int (*point_set_affine_coordinates)(const EC_GROUP *, EC_POINT *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*point_get_affine_coordinates)(const EC_GROUP *, const EC_POINT *, BIGNUM *, BIGNUM *, BN_CTX *);
  int (*point_set_compressed_coordinates)(const EC_GROUP *, EC_POINT *, const BIGNUM *, int, BN_CTX *);
  size_t (*point2oct)(const EC_GROUP *, const EC_POINT *, point_conversion_form_t, unsigned char *, size_t, BN_CTX *);
  int (*oct2point)(const EC_GROUP *, EC_POINT *, const unsigned char *, size_t, BN_CTX *);
  int (*add)(const EC_GROUP *, EC_POINT *, const EC_POINT *, const EC_POINT *, BN_CTX *);
  int (*dbl)(const EC_GROUP *, EC_POINT *, const EC_POINT *, BN_CTX *);
  int (*invert)(const EC_GROUP *, EC_POINT *, BN_CTX *);
  int (*is_at_infinity)(const EC_GROUP *, const EC_POINT *);
  int (*is_on_curve)(const EC_GROUP *, const EC_POINT *, BN_CTX *);
  int (*point_cmp)(const EC_GROUP *, const EC_POINT *, const EC_POINT *, BN_CTX *);
  int (*make_affine)(const EC_GROUP *, EC_POINT *, BN_CTX *);
  int (*points_make_affine)(const EC_GROUP *, size_t, EC_POINT * *, BN_CTX *);
  int (*mul)(const EC_GROUP *, EC_POINT *, const BIGNUM *, size_t, const EC_POINT * *, const BIGNUM * *, BN_CTX *);
  int (*precompute_mult)(EC_GROUP *, BN_CTX *);
  int (*have_precompute_mult)(const EC_GROUP *);
  int (*field_mul)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_sqr)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_div)(const EC_GROUP *, BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_inv)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_encode)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_decode)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*field_set_to_one)(const EC_GROUP *, BIGNUM *, BN_CTX *);
  size_t (*priv2oct)(const EC_KEY *, unsigned char *, size_t);
  int (*oct2priv)(EC_KEY *, const unsigned char *, size_t);
  int (*set_private)(EC_KEY *, const BIGNUM *);
  int (*keygen)(EC_KEY *);
  int (*keycheck)(const EC_KEY *);
  int (*keygenpub)(EC_KEY *);
  int (*keycopy)(EC_KEY *, const EC_KEY *);
  void (*keyfinish)(EC_KEY *);
  int (*ecdh_compute_key)(unsigned char * *, size_t *, const EC_POINT *, const EC_KEY *);
  int (*ecdsa_sign_setup)(EC_KEY *, BN_CTX *, BIGNUM * *, BIGNUM * *);
  ECDSA_SIG * (*ecdsa_sign_sig)(const unsigned char *, int, const BIGNUM *, const BIGNUM *, EC_KEY *);
  int (*ecdsa_verify_sig)(const unsigned char *, int, const ECDSA_SIG *, EC_KEY *);
  int (*field_inverse_mod_ord)(const EC_GROUP *, BIGNUM *, const BIGNUM *, BN_CTX *);
  int (*blind_coordinates)(const EC_GROUP *, EC_POINT *, BN_CTX *);
  int (*ladder_pre)(const EC_GROUP *, EC_POINT *, EC_POINT *, EC_POINT *, BN_CTX *);
  int (*ladder_step)(const EC_GROUP *, EC_POINT *, EC_POINT *, EC_POINT *, BN_CTX *);
  int (*ladder_post)(const EC_GROUP *, EC_POINT *, EC_POINT *, EC_POINT *, BN_CTX *);
  int (*group_full_init)(EC_GROUP *, const unsigned char *);
};

c_fwd struct nistp224_pre_comp_st;

c_typedef struct nistp224_pre_comp_st NISTP224_PRE_COMP;

c_fwd struct nistp256_pre_comp_st;

c_typedef struct nistp256_pre_comp_st NISTP256_PRE_COMP;

c_fwd struct nistp384_pre_comp_st;

c_typedef struct nistp384_pre_comp_st NISTP384_PRE_COMP;

c_fwd struct nistp521_pre_comp_st;

c_typedef struct nistp521_pre_comp_st NISTP521_PRE_COMP;

c_fwd struct nistz256_pre_comp_st;

c_typedef struct nistz256_pre_comp_st NISTZ256_PRE_COMP;

c_fwd struct ec_pre_comp_st;

c_typedef struct ec_pre_comp_st EC_PRE_COMP;

c_enum {
  PCT_none,
  PCT_nistp224,
  PCT_nistp256,
  PCT_nistp384,
  PCT_nistp521,
  PCT_nistz256,
  PCT_ec
};

c_struct ec_group_st {
  const EC_METHOD * meth;
  EC_POINT * generator;
  BIGNUM * order;
  BIGNUM * cofactor;
  int curve_name;
  int asn1_flag;
  int decoded_from_explicit_params;
  point_conversion_form_t asn1_form;
  unsigned char * seed;
  size_t seed_len;
  BIGNUM * field;
  int poly[6];
  BIGNUM * a;
  BIGNUM * b;
  int a_is_minus3;
  void * field_data1;
  void * field_data2;
  int (*field_mod_func)(BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);
  BN_MONT_CTX * mont_data;
  unsigned int pre_comp_type;
  union {
    NISTP224_PRE_COMP * nistp224;
    NISTP256_PRE_COMP * nistp256;
    NISTP384_PRE_COMP * nistp384;
    NISTP521_PRE_COMP * nistp521;
    NISTZ256_PRE_COMP * nistz256;
    EC_PRE_COMP * ec;
  } pre_comp;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct ec_key_st {
  const EC_KEY_METHOD * meth;
  int version;
  EC_GROUP * group;
  EC_POINT * pub_key;
  BIGNUM * priv_key;
  unsigned int enc_flag;
  CRYPTO_REF_COUNT references;
  int flags;
  CRYPTO_EX_DATA ex_data;
  OSSL_LIB_CTX * libctx;
  char * propq;
  size_t dirty_cnt;
};

c_struct ec_point_st {
  const EC_METHOD * meth;
  int curve_name;
  BIGNUM * X;
  BIGNUM * Y;
  BIGNUM * Z;
  int Z_is_one;
};

c_struct ec_key_method_st {
  const char * name;
  int32_t flags;
  int (*init)(EC_KEY *);
  void (*finish)(EC_KEY *);
  int (*copy)(EC_KEY *, const EC_KEY *);
  int (*set_group)(EC_KEY *, const EC_GROUP *);
  int (*set_private)(EC_KEY *, const BIGNUM *);
  int (*set_public)(EC_KEY *, const EC_POINT *);
  int (*keygen)(EC_KEY *);
  int (*compute_key)(unsigned char * *, size_t *, const EC_POINT *, const EC_KEY *);
  int (*sign)(int, const unsigned char *, int, unsigned char *, unsigned int *, const BIGNUM *, const BIGNUM *, EC_KEY *);
  int (*sign_setup)(EC_KEY *, BN_CTX *, BIGNUM * *, BIGNUM * *);
  ECDSA_SIG * (*sign_sig)(const unsigned char *, int, const BIGNUM *, const BIGNUM *, EC_KEY *);
  int (*verify)(int, const unsigned char *, int, const unsigned char *, int, EC_KEY *);
  int (*verify_sig)(const unsigned char *, int, const ECDSA_SIG *, EC_KEY *);
};

c_struct ECDSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_fn static int ecx_pub_encode(X509_PUBKEY * pk, const EVP_PKEY * pkey) {
  const ECX_KEY * ecxkey = pkey->pkey.ecx;
  unsigned char * penc;
  if (ecxkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_meth.c", 37, __func__), ERR_set_error)((16), (116), ((void *)0));
    return 0;
  }
  penc = CRYPTO_memdup((ecxkey->pubkey), ((((pkey)->ameth->pkey_id) == 1034 || ((pkey)->ameth->pkey_id) == 1087) ? 32 : (((pkey)->ameth->pkey_id) == 1035 ? 56 : 57)), "crypto/ec/ecx_meth.c", 41);
  if (penc == ((void *)0))
    return 0;
  if (!X509_PUBKEY_set0_param(pk, OBJ_nid2obj(pkey->ameth->pkey_id), -1, ((void *)0), penc, ((((pkey)->ameth->pkey_id) == 1034 || ((pkey)->ameth->pkey_id) == 1087) ? 32 : (((pkey)->ameth->pkey_id) == 1035 ? 56 : 57)))) {
    CRYPTO_free(penc, "crypto/ec/ecx_meth.c", 47);
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_meth.c", 48, __func__), ERR_set_error)((16), ((11 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int ecx_pub_decode(EVP_PKEY * pkey, const X509_PUBKEY * pubkey) {
  const unsigned char * p;
  int pklen;
  X509_ALGOR * palg;
  ECX_KEY * ecx;
  int ret = 0;
  if (!X509_PUBKEY_get0_param(((void *)0), &p, &pklen, &palg, pubkey))
    return 0;
  ecx = ossl_ecx_key_op(palg, p, pklen, pkey->ameth->pkey_id, KEY_OP_PUBLIC, ((void *)0), ((void *)0));
  if (ecx != ((void *)0)) {
    ret = 1;
    EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, ecx);
  }
  return ret;
}

c_fn static int ecx_pub_cmp(const EVP_PKEY * a, const EVP_PKEY * b) {
  const ECX_KEY * akey = a->pkey.ecx;
  const ECX_KEY * bkey = b->pkey.ecx;
  if (akey == ((void *)0) || bkey == ((void *)0))
    return -2;
  return CRYPTO_memcmp(akey->pubkey, bkey->pubkey, ((((a)->ameth->pkey_id) == 1034 || ((a)->ameth->pkey_id) == 1087) ? 32 : (((a)->ameth->pkey_id) == 1035 ? 56 : 57))) == 0;
}

c_fn static int ecx_priv_decode_ex(EVP_PKEY * pkey, const PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * libctx, const char * propq) {
  int ret = 0;
  ECX_KEY * ecx = ossl_ecx_key_from_pkcs8(p8, libctx, propq);
  if (ecx != ((void *)0)) {
    ret = 1;
    EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, ecx);
  }
  return ret;
}

c_fn static int ecx_priv_encode(PKCS8_PRIV_KEY_INFO * p8, const EVP_PKEY * pkey) {
  const ECX_KEY * ecxkey = pkey->pkey.ecx;
  ASN1_OCTET_STRING oct;
  unsigned char * penc = ((void *)0);
  int penclen;
  if (ecxkey == ((void *)0) || ecxkey->privkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_meth.c", 106, __func__), ERR_set_error)((16), (123), ((void *)0));
    return 0;
  }
  oct.data = ecxkey->privkey;
  oct.length = ((((pkey)->ameth->pkey_id) == 1034 || ((pkey)->ameth->pkey_id) == 1087) ? 32 : (((pkey)->ameth->pkey_id) == 1035 ? 56 : 57));
  oct.flags = 0;
  penclen = i2d_ASN1_OCTET_STRING(&oct, &penc);
  if (penclen < 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_meth.c", 116, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!PKCS8_pkey_set0(p8, OBJ_nid2obj(pkey->ameth->pkey_id), 0, -1, ((void *)0), penc, penclen)) {
    CRYPTO_clear_free(penc, penclen, "crypto/ec/ecx_meth.c", 122);
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_meth.c", 123, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int ecx_size(const EVP_PKEY * pkey) {
  return ((((pkey)->ameth->pkey_id) == 1034 || ((pkey)->ameth->pkey_id) == 1087) ? 32 : (((pkey)->ameth->pkey_id) == 1035 ? 56 : 57));
}

c_fn static int ecx_bits(const EVP_PKEY * pkey) {
  if (((pkey->ameth->pkey_id) == 1034 || (pkey->ameth->pkey_id) == 1087)) {
    return 253;
  } else
    if ((pkey->ameth->pkey_id) == 1035) {
      return 448;
    } else {
      return 456;
    }
}

c_fn static int ecx_security_bits(const EVP_PKEY * pkey) {
  if (((pkey->ameth->pkey_id) == 1034 || (pkey->ameth->pkey_id) == 1087)) {
    return 128;
  } else {
    return 224;
  }
}

c_fn static void ecx_free(EVP_PKEY * pkey) {
  ossl_ecx_key_free(pkey->pkey.ecx);
}

c_fn static int ecx_cmp_parameters(const EVP_PKEY * a, const EVP_PKEY * b) {
  return 1;
}

c_fn static int ecx_key_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx, ecx_key_op_t op) {
  const ECX_KEY * ecxkey = pkey->pkey.ecx;
  const char * nm = OBJ_nid2ln(pkey->ameth->pkey_id);
  if (op == KEY_OP_PRIVATE) {
    if (ecxkey == ((void *)0) || ecxkey->privkey == ((void *)0)) {
      if (BIO_printf(bp, "%*s<INVALID PRIVATE KEY>\x0a", indent, "") <= 0)
        return 0;
      return 1;
    }
    if (BIO_printf(bp, "%*s%s Private-Key:\x0a", indent, "", nm) <= 0)
      return 0;
    if (BIO_printf(bp, "%*spriv:\x0a", indent, "") <= 0)
      return 0;
    if (ASN1_buf_print(bp, ecxkey->privkey, ((((pkey)->ameth->pkey_id) == 1034 || ((pkey)->ameth->pkey_id) == 1087) ? 32 : (((pkey)->ameth->pkey_id) == 1035 ? 56 : 57)), indent + 4) == 0)
      return 0;
  } else {
    if (ecxkey == ((void *)0)) {
      if (BIO_printf(bp, "%*s<INVALID PUBLIC KEY>\x0a", indent, "") <= 0)
        return 0;
      return 1;
    }
    if (BIO_printf(bp, "%*s%s Public-Key:\x0a", indent, "", nm) <= 0)
      return 0;
  }
  if (BIO_printf(bp, "%*spub:\x0a", indent, "") <= 0)
    return 0;
  if (ASN1_buf_print(bp, ecxkey->pubkey, ((((pkey)->ameth->pkey_id) == 1034 || ((pkey)->ameth->pkey_id) == 1087) ? 32 : (((pkey)->ameth->pkey_id) == 1035 ? 56 : 57)), indent + 4) == 0)
    return 0;
  return 1;
}

c_fn static int ecx_priv_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return ecx_key_print(bp, pkey, indent, ctx, KEY_OP_PRIVATE);
}

c_fn static int ecx_pub_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return ecx_key_print(bp, pkey, indent, ctx, KEY_OP_PUBLIC);
}

c_fn static int ecx_ctrl(EVP_PKEY * pkey, int op, long arg1, void * arg2) {
  switch (op) {
  case 9:
    {
      ECX_KEY * ecx = ossl_ecx_key_op(((void *)0), arg2, arg1, pkey->ameth->pkey_id, KEY_OP_PUBLIC, ((void *)0), ((void *)0));
      if (ecx != ((void *)0)) {
        EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, ecx);
        return 1;
      }
      return 0;
    }
  case 10:
    if (pkey->pkey.ecx != ((void *)0)) {
      unsigned char * * ppt = arg2;
      *ppt = CRYPTO_memdup((pkey->pkey.ecx->pubkey), ((((pkey)->ameth->pkey_id) == 1034 || ((pkey)->ameth->pkey_id) == 1087) ? 32 : (((pkey)->ameth->pkey_id) == 1035 ? 56 : 57)), "crypto/ec/ecx_meth.c", 235);
      if (*ppt != ((void *)0))
        return ((((pkey)->ameth->pkey_id) == 1034 || ((pkey)->ameth->pkey_id) == 1087) ? 32 : (((pkey)->ameth->pkey_id) == 1035 ? 56 : 57));
    }
  return 0;
  default:
    return -2;
  }
}

c_fn static int ecd_ctrl(EVP_PKEY * pkey, int op, long arg1, void * arg2) {
  switch (op) {
  case 3:
    *(int *)arg2 = 0;
  return 2;
  default:
    return -2;
  }
}

c_fn static int ecx_set_priv_key(EVP_PKEY * pkey, const unsigned char * priv, size_t len) {
  OSSL_LIB_CTX * libctx = ((void *)0);
  ECX_KEY * ecx = ((void *)0);
  if (pkey->keymgmt != ((void *)0))
    libctx = ossl_provider_libctx(EVP_KEYMGMT_get0_provider(pkey->keymgmt));
  ecx = ossl_ecx_key_op(((void *)0), priv, (int)len, pkey->ameth->pkey_id, KEY_OP_PRIVATE, libctx, ((void *)0));
  if (ecx != ((void *)0)) {
    EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, ecx);
    return 1;
  }
  return 0;
}

c_fn static int ecx_set_pub_key(EVP_PKEY * pkey, const unsigned char * pub, size_t len) {
  OSSL_LIB_CTX * libctx = ((void *)0);
  ECX_KEY * ecx = ((void *)0);
  if (pkey->keymgmt != ((void *)0))
    libctx = ossl_provider_libctx(EVP_KEYMGMT_get0_provider(pkey->keymgmt));
  ecx = ossl_ecx_key_op(((void *)0), pub, (int)len, pkey->ameth->pkey_id, KEY_OP_PUBLIC, libctx, ((void *)0));
  if (ecx != ((void *)0)) {
    EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, ecx);
    return 1;
  }
  return 0;
}

c_fn static int ecx_get_priv_key(const EVP_PKEY * pkey, unsigned char * priv, size_t * len) {
  const ECX_KEY * key = pkey->pkey.ecx;
  if (priv == ((void *)0)) {
    *len = (((pkey->ameth->pkey_id) == 1034 || (pkey->ameth->pkey_id) == 1087) ? 32 : ((pkey->ameth->pkey_id) == 1035 ? 56 : 57));
    return 1;
  }
  if (key == ((void *)0) || key->privkey == ((void *)0) || *len < (size_t)(((pkey->ameth->pkey_id) == 1034 || (pkey->ameth->pkey_id) == 1087) ? 32 : ((pkey->ameth->pkey_id) == 1035 ? 56 : 57)))
    return 0;
  *len = (((pkey->ameth->pkey_id) == 1034 || (pkey->ameth->pkey_id) == 1087) ? 32 : ((pkey->ameth->pkey_id) == 1035 ? 56 : 57));
  memcpy(priv, key->privkey, *len);
  return 1;
}

c_fn static int ecx_get_pub_key(const EVP_PKEY * pkey, unsigned char * pub, size_t * len) {
  const ECX_KEY * key = pkey->pkey.ecx;
  if (pub == ((void *)0)) {
    *len = (((pkey->ameth->pkey_id) == 1034 || (pkey->ameth->pkey_id) == 1087) ? 32 : ((pkey->ameth->pkey_id) == 1035 ? 56 : 57));
    return 1;
  }
  if (key == ((void *)0) || *len < (size_t)(((pkey->ameth->pkey_id) == 1034 || (pkey->ameth->pkey_id) == 1087) ? 32 : ((pkey->ameth->pkey_id) == 1035 ? 56 : 57)))
    return 0;
  *len = (((pkey->ameth->pkey_id) == 1034 || (pkey->ameth->pkey_id) == 1087) ? 32 : ((pkey->ameth->pkey_id) == 1035 ? 56 : 57));
  memcpy(pub, key->pubkey, *len);
  return 1;
}

c_fn static size_t ecx_pkey_dirty_cnt(const EVP_PKEY * pkey) {
  return 1;
}

c_fn static int ecx_pkey_export_to(const EVP_PKEY * from, void * to_keydata, OSSL_FUNC_keymgmt_import_fn * importer, OSSL_LIB_CTX * libctx, const char * propq) {
  const ECX_KEY * key = from->pkey.ecx;
  OSSL_PARAM_BLD * tmpl = OSSL_PARAM_BLD_new();
  OSSL_PARAM * params = ((void *)0);
  int selection = 0;
  int rv = 0;
  if (tmpl == ((void *)0))
    return 0;
  if (!OSSL_PARAM_BLD_push_octet_string(tmpl, OSSL_PKEY_PARAM_pub_key, key->pubkey, key->keylen))
    goto err;
  selection |= 2;
  if (key->privkey != ((void *)0)) {
    if (!OSSL_PARAM_BLD_push_octet_string(tmpl, OSSL_PKEY_PARAM_priv_key, key->privkey, key->keylen))
      goto err;
    selection |= 1;
  }
  params = OSSL_PARAM_BLD_to_param(tmpl);
  rv = importer(to_keydata, selection, params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  OSSL_PARAM_free(params);
  return rv;
}

c_fn static int ecx_generic_import_from(const OSSL_PARAM * params, void * vpctx, int keytype) {
  EVP_PKEY_CTX * pctx = vpctx;
  EVP_PKEY * pkey = EVP_PKEY_CTX_get0_pkey(pctx);
  ECX_KEY * ecx = ossl_ecx_key_new(pctx->libctx, (((keytype) == 1034 || (keytype) == 1087) ? ((keytype) == 1034 ? ECX_KEY_TYPE_X25519 : ECX_KEY_TYPE_ED25519) : ((keytype) == 1035 ? ECX_KEY_TYPE_X448 : ECX_KEY_TYPE_ED448)), 0, pctx->propquery);
  const OSSL_PARAM * pub = OSSL_PARAM_locate_const(params, "pub");
  const OSSL_PARAM * priv = OSSL_PARAM_locate_const(params, "priv");
  if (ecx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_meth.c", 395, __func__), ERR_set_error)((5), ((16 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!ossl_ecx_key_fromdata(ecx, pub, priv, 1) || !EVP_PKEY_assign(pkey, keytype, ecx)) {
    ossl_ecx_key_free(ecx);
    return 0;
  }
  return 1;
}

c_fn static int ecx_pkey_copy(EVP_PKEY * to, EVP_PKEY * from) {
  ECX_KEY * ecx = from->pkey.ecx;
  ECX_KEY * dupkey = ((void *)0);
  int ret;
  if (ecx != ((void *)0)) {
    dupkey = ossl_ecx_key_dup(ecx, ((1 | 2) | (4 | 128)));
    if (dupkey == ((void *)0))
      return 0;
  }
  ret = EVP_PKEY_assign(to, from->type, dupkey);
  if (!ret)
    ossl_ecx_key_free(dupkey);
  return ret;
}

c_fn static int x25519_import_from(const OSSL_PARAM * params, void * vpctx) {
  return ecx_generic_import_from(params, vpctx, 1034);
}

c_global const EVP_PKEY_ASN1_METHOD ossl_ecx25519_asn1_meth = {
  1034, 1034, 0, "X25519", "OpenSSL X25519 algorithm", ecx_pub_decode, ecx_pub_encode, ecx_pub_cmp,
  ecx_pub_print, ((void *)0), ecx_priv_encode, ecx_priv_print, ecx_size, ecx_bits, ecx_security_bits, 0,
  0, 0, 0, ecx_cmp_parameters, 0, 0, ecx_free, ecx_ctrl,
  ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0),
  ecx_set_priv_key, ecx_set_pub_key, ecx_get_priv_key, ecx_get_pub_key, ecx_pkey_dirty_cnt, ecx_pkey_export_to, x25519_import_from, ecx_pkey_copy,
  ecx_priv_decode_ex
};

c_fn static int x448_import_from(const OSSL_PARAM * params, void * vpctx) {
  return ecx_generic_import_from(params, vpctx, 1035);
}

c_global const EVP_PKEY_ASN1_METHOD ossl_ecx448_asn1_meth = {
  1035, 1035, 0, "X448", "OpenSSL X448 algorithm", ecx_pub_decode, ecx_pub_encode, ecx_pub_cmp,
  ecx_pub_print, ((void *)0), ecx_priv_encode, ecx_priv_print, ecx_size, ecx_bits, ecx_security_bits, 0,
  0, 0, 0, ecx_cmp_parameters, 0, 0, ecx_free, ecx_ctrl,
  ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0),
  ecx_set_priv_key, ecx_set_pub_key, ecx_get_priv_key, ecx_get_pub_key, ecx_pkey_dirty_cnt, ecx_pkey_export_to, x448_import_from, ecx_pkey_copy,
  ecx_priv_decode_ex
};

c_fn static int ecd_size25519(const EVP_PKEY * pkey) {
  return 64;
}

c_fn static int ecd_size448(const EVP_PKEY * pkey) {
  return 114;
}

c_fn static int ecd_item_verify(EVP_MD_CTX * ctx, const ASN1_ITEM * it, const void * asn, const X509_ALGOR * sigalg, const ASN1_BIT_STRING * str, EVP_PKEY * pkey) {
  const ASN1_OBJECT * obj;
  int ptype;
  int nid;
  X509_ALGOR_get0(&obj, &ptype, ((void *)0), sigalg);
  nid = OBJ_obj2nid(obj);
  if ((nid != 1087 && nid != 1088) || ptype != -1) {
    (ERR_new(), ERR_set_debug("crypto/ec/ecx_meth.c", 554, __func__), ERR_set_error)((16), (102), ((void *)0));
    return 0;
  }
  if (!EVP_DigestVerifyInit(ctx, ((void *)0), ((void *)0), ((void *)0), pkey))
    return 0;
  return 2;
}

c_fn static int ecd_item_sign(X509_ALGOR * alg1, X509_ALGOR * alg2, int nid) {
  (void)X509_ALGOR_set0(alg1, OBJ_nid2obj(nid), -1, ((void *)0));
  if (alg2 != ((void *)0))
    (void)X509_ALGOR_set0(alg2, OBJ_nid2obj(nid), -1, ((void *)0));
  return 3;
}

c_fn static int ecd_item_sign25519(EVP_MD_CTX * ctx, const ASN1_ITEM * it, const void * asn, X509_ALGOR * alg1, X509_ALGOR * alg2, ASN1_BIT_STRING * str) {
  return ecd_item_sign(alg1, alg2, 1087);
}

c_fn static int ecd_sig_info_set25519(X509_SIG_INFO * siginf, const X509_ALGOR * alg, const ASN1_STRING * sig) {
  X509_SIG_INFO_set(siginf, 0, 1087, 128, 2);
  return 1;
}

c_fn static int ecd_item_sign448(EVP_MD_CTX * ctx, const ASN1_ITEM * it, const void * asn, X509_ALGOR * alg1, X509_ALGOR * alg2, ASN1_BIT_STRING * str) {
  return ecd_item_sign(alg1, alg2, 1088);
}

c_fn static int ecd_sig_info_set448(X509_SIG_INFO * siginf, const X509_ALGOR * alg, const ASN1_STRING * sig) {
  X509_SIG_INFO_set(siginf, 0, 1088, 224, 2);
  return 1;
}

c_fn static int ed25519_import_from(const OSSL_PARAM * params, void * vpctx) {
  return ecx_generic_import_from(params, vpctx, 1087);
}

c_global const EVP_PKEY_ASN1_METHOD ossl_ed25519_asn1_meth = {
  1087, 1087, 0, "ED25519", "OpenSSL ED25519 algorithm", ecx_pub_decode, ecx_pub_encode, ecx_pub_cmp,
  ecx_pub_print, ((void *)0), ecx_priv_encode, ecx_priv_print, ecd_size25519, ecx_bits, ecx_security_bits, 0,
  0, 0, 0, ecx_cmp_parameters, 0, 0, ecx_free, ecd_ctrl,
  ((void *)0), ((void *)0), ecd_item_verify, ecd_item_sign25519, ecd_sig_info_set25519, ((void *)0), ((void *)0), ((void *)0),
  ecx_set_priv_key, ecx_set_pub_key, ecx_get_priv_key, ecx_get_pub_key, ecx_pkey_dirty_cnt, ecx_pkey_export_to, ed25519_import_from, ecx_pkey_copy,
  ecx_priv_decode_ex
};

c_fn static int ed448_import_from(const OSSL_PARAM * params, void * vpctx) {
  return ecx_generic_import_from(params, vpctx, 1088);
}

c_global const EVP_PKEY_ASN1_METHOD ossl_ed448_asn1_meth = {
  1088, 1088, 0, "ED448", "OpenSSL ED448 algorithm", ecx_pub_decode, ecx_pub_encode, ecx_pub_cmp,
  ecx_pub_print, ((void *)0), ecx_priv_encode, ecx_priv_print, ecd_size448, ecx_bits, ecx_security_bits, 0,
  0, 0, 0, ecx_cmp_parameters, 0, 0, ecx_free, ecd_ctrl,
  ((void *)0), ((void *)0), ecd_item_verify, ecd_item_sign448, ecd_sig_info_set448, ((void *)0), ((void *)0), ((void *)0),
  ecx_set_priv_key, ecx_set_pub_key, ecx_get_priv_key, ecx_get_pub_key, ecx_pkey_dirty_cnt, ecx_pkey_export_to, ed448_import_from, ecx_pkey_copy,
  ecx_priv_decode_ex
};

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcxMeth
