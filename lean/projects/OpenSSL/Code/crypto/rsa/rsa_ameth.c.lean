import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaAmeth

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_ameth.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint32_t uint32_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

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

c_typedef struct rsa_st RSA;

c_fwd struct rsa_meth_st;

c_typedef struct rsa_meth_st RSA_METHOD;

c_fwd struct rsa_pss_params_st;

c_typedef struct rsa_pss_params_st RSA_PSS_PARAMS;

c_fwd struct ec_key_st;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BIO_puts(BIO * bp, const char * buf);

c_proto int BIO_indent(BIO * b, int indent, int max);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_fwd struct ASN1_TEMPLATE_st;

c_typedef struct ASN1_TEMPLATE_st ASN1_TEMPLATE;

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

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto extern ASN1_STRING * ASN1_STRING_dup(const ASN1_STRING * a);

c_proto extern ASN1_INTEGER * ASN1_INTEGER_new(void);

c_proto int i2a_ASN1_INTEGER(BIO * bp, const ASN1_INTEGER * a);

c_proto int i2a_ASN1_OBJECT(BIO * bp, const ASN1_OBJECT * a);

c_proto int ASN1_INTEGER_set(ASN1_INTEGER * a, long v);

c_proto int ASN1_bn_print(BIO * bp, const char * number, const BIGNUM * num, unsigned char * buf, int off);

c_proto ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_OCTET_STRING * * oct);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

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

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_PKEY_CTX * EVP_MD_CTX_get_pkey_ctx(const EVP_MD_CTX * ctx);

c_proto int EVP_DigestVerifyInit(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, ENGINE * e, EVP_PKEY * pkey);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto int EVP_PKEY_get_bits(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_get_size(const EVP_PKEY * pkey);

c_proto extern int EVP_PKEY_assign(EVP_PKEY * pkey, int type, void * key);

c_proto int EVP_PKEY_CTX_get_signature_md(EVP_PKEY_CTX * ctx, const EVP_MD * * md);

c_proto int EVP_PKEY_CTX_get_params(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int EVP_PKEY_CTX_set_rsa_padding(EVP_PKEY_CTX * ctx, int pad_mode);

c_proto int EVP_PKEY_CTX_get_rsa_padding(EVP_PKEY_CTX * ctx, int * pad_mode);

c_proto int EVP_PKEY_CTX_set_rsa_pss_saltlen(EVP_PKEY_CTX * ctx, int saltlen);

c_proto int EVP_PKEY_CTX_get_rsa_pss_saltlen(EVP_PKEY_CTX * ctx, int * saltlen);

c_proto int EVP_PKEY_CTX_set_rsa_mgf1_md(EVP_PKEY_CTX * ctx, const EVP_MD * md);

c_proto int EVP_PKEY_CTX_get_rsa_mgf1_md(EVP_PKEY_CTX * ctx, const EVP_MD * * md);

c_proto extern int RSA_size(const RSA * rsa);

c_proto extern int RSA_security_bits(const RSA * rsa);

c_proto extern const BIGNUM * RSA_get0_n(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_e(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_d(const RSA * d);

c_proto extern void RSA_clear_flags(RSA * r, int flags);

c_proto extern int RSA_test_flags(const RSA * r, int flags);

c_proto extern void RSA_set_flags(RSA * r, int flags);

c_proto extern int RSA_check_key_ex(const RSA * arg0, BN_GENCB * cb);

c_proto extern void RSA_free(RSA * r);

c_proto extern int RSA_flags(const RSA * r);

c_proto extern RSA * d2i_RSAPublicKey(RSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_RSAPublicKey(const RSA * a, unsigned char * * out);

c_proto extern RSA * d2i_RSAPrivateKey(RSA * * a, const unsigned char * * in, long len);

c_proto extern int i2d_RSAPrivateKey(const RSA * a, unsigned char * * out);

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

c_proto extern RSA_PSS_PARAMS * RSA_PSS_PARAMS_new(void);

c_proto extern void RSA_PSS_PARAMS_free(RSA_PSS_PARAMS * a);

c_proto extern const ASN1_ITEM * RSA_PSS_PARAMS_it(void);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int X509_signature_dump(BIO * bp, const ASN1_STRING * sig, int indent);

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern X509_ALGOR * d2i_X509_ALGOR(X509_ALGOR * * a, const unsigned char * * in, long len);

c_proto void X509_SIG_INFO_set(X509_SIG_INFO * siginf, int mdnid, int pknid, int secbits, uint32_t flags);

c_proto int PKCS8_pkey_set0(PKCS8_PRIV_KEY_INFO * priv, ASN1_OBJECT * aobj, int version, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_set0_param(X509_PUBKEY * pub, ASN1_OBJECT * aobj, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

c_global extern const char *const OSSL_PKEY_PARAM_rsa_coefficient1;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_coefficient2;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_coefficient3;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_coefficient4;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_coefficient5;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_coefficient6;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_coefficient7;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_coefficient8;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_coefficient9;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_d;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_derive_from_pq;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_digest;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_digest_props;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_e;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent1;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent10;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent2;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent3;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent4;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent5;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent6;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent7;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent8;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_exponent9;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor1;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor10;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor2;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor3;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor4;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor5;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor6;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor7;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor8;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_factor9;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_maskgenfunc;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_mgf1_digest;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_n;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_pss_saltlen;

c_global extern const char *const OSSL_SIGNATURE_PARAM_algorithm_id;

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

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

c_proto int ossl_x509_algor_new_from_md(X509_ALGOR * * palg, const EVP_MD * md);

c_proto X509_ALGOR * ossl_x509_algor_mgf1_decode(X509_ALGOR * alg);

c_proto int ossl_x509_algor_md_to_mgf1(X509_ALGOR * * palg, const EVP_MD * mgf1md);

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

c_struct rsa_params_st {
  OSSL_PARAM * n;
  OSSL_PARAM * e;
  OSSL_PARAM * d;
  OSSL_PARAM * a;
  OSSL_PARAM * b;
  OSSL_PARAM * bits;
  OSSL_PARAM * secbits;
  OSSL_PARAM * maxsize;
  OSSL_PARAM * seccat;
  OSSL_PARAM * default_digest;
  OSSL_PARAM * mandatory_digest;
  OSSL_PARAM * digest;
  OSSL_PARAM * digest_props;
  OSSL_PARAM * maskgenfunc;
  OSSL_PARAM * mgf1_digest;
  OSSL_PARAM * pss_saltlen;
  OSSL_PARAM * derive;
  OSSL_PARAM * primes;
  struct {
    OSSL_PARAM * factors[10];
    OSSL_PARAM * exps[10];
    OSSL_PARAM * coeffs[9];
  } mp;
};

c_typedef struct rsa_params_st RSA_PARAMS;

c_struct rsa_pss_params_30_st {
  int hash_algorithm_nid;
  struct {
    int algorithm_nid;
    int hash_algorithm_nid;
  } mask_gen;
  int salt_len;
  int trailer_field;
};

c_typedef struct rsa_pss_params_30_st RSA_PSS_PARAMS_30;

c_proto int ossl_rsa_pss_params_30_set_defaults(RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_is_unrestricted(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_set_hashalg(RSA_PSS_PARAMS_30 * rsa_pss_params, int hashalg_nid);

c_proto int ossl_rsa_pss_params_30_set_maskgenhashalg(RSA_PSS_PARAMS_30 * rsa_pss_params, int maskgenhashalg_nid);

c_proto int ossl_rsa_pss_params_30_set_saltlen(RSA_PSS_PARAMS_30 * rsa_pss_params, int saltlen);

c_proto int ossl_rsa_pss_params_30_hashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_maskgenhashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_saltlen(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto RSA * ossl_rsa_new_with_ctx(OSSL_LIB_CTX * libctx);

c_proto RSA * ossl_rsa_dup(const RSA * rsa, int selection);

c_proto int ossl_rsa_todata(RSA * rsa, OSSL_PARAM_BLD * bld, OSSL_PARAM * params, int include_private);

c_proto int ossl_rsa_fromdata_parsed(RSA * rsa, const RSA_PARAMS * params, int include_private);

c_proto int ossl_rsa_pss_params_30_todata(const RSA_PSS_PARAMS_30 * pss, OSSL_PARAM_BLD * bld, OSSL_PARAM * params);

c_proto int ossl_rsa_pss_params_30_fromdata_parsed(RSA_PSS_PARAMS_30 * pss_params, int * defaults_set, const RSA_PARAMS * params, OSSL_LIB_CTX * libctx);

c_proto int ossl_rsa_pss_get_param_unverified(const RSA_PSS_PARAMS * pss, const EVP_MD * * pmd, const EVP_MD * * pmgf1md, int * psaltlen, int * ptrailerField);

c_proto RSA_PSS_PARAMS * ossl_rsa_pss_decode(const X509_ALGOR * alg);

c_proto int ossl_rsa_param_decode(RSA * rsa, const X509_ALGOR * alg);

c_proto RSA * ossl_rsa_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto ASN1_STRING * ossl_rsa_ctx_to_pss_string(EVP_PKEY_CTX * pkctx);

c_proto int ossl_rsa_pss_to_ctx(EVP_MD_CTX * ctx, EVP_PKEY_CTX * pkctx, const X509_ALGOR * sigalg, EVP_PKEY * pkey);

c_pp "__attribute__((unused))"
c_fn static int rsa_pkey_import_from_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_rsa_coefficient1 ? 1373 : s == OSSL_PKEY_PARAM_rsa_coefficient2 ? 1390 : s == OSSL_PKEY_PARAM_rsa_coefficient3 ? 1407 : s == OSSL_PKEY_PARAM_rsa_coefficient4 ? 1424 : s == OSSL_PKEY_PARAM_rsa_coefficient5 ? 1441 : s == OSSL_PKEY_PARAM_rsa_coefficient6 ? 1458 : s == OSSL_PKEY_PARAM_rsa_coefficient7 ? 1475 : s == OSSL_PKEY_PARAM_rsa_coefficient8 ? 1492 : s == OSSL_PKEY_PARAM_rsa_coefficient9 ? 1509 : s == OSSL_PKEY_PARAM_rsa_d ? 25 : s == OSSL_PKEY_PARAM_rsa_derive_from_pq ? 1015 : s == OSSL_PKEY_PARAM_rsa_e ? 191 : s == OSSL_PKEY_PARAM_rsa_exponent1 ? 2313 : s == OSSL_PKEY_PARAM_rsa_exponent10 ? 2043 : s == OSSL_PKEY_PARAM_rsa_exponent2 ? 2327 : s == OSSL_PKEY_PARAM_rsa_exponent3 ? 2341 : s == OSSL_PKEY_PARAM_rsa_exponent4 ? 2355 : s == OSSL_PKEY_PARAM_rsa_exponent5 ? 2369 : s == OSSL_PKEY_PARAM_rsa_exponent6 ? 2383 : s == OSSL_PKEY_PARAM_rsa_exponent7 ? 2397 : s == OSSL_PKEY_PARAM_rsa_exponent8 ? 2411 : s == OSSL_PKEY_PARAM_rsa_exponent9 ? 2425 : s == OSSL_PKEY_PARAM_rsa_factor1 ? 2984 : s == OSSL_PKEY_PARAM_rsa_factor10 ? 2741 : s == OSSL_PKEY_PARAM_rsa_factor2 ? 2996 : s == OSSL_PKEY_PARAM_rsa_factor3 ? 3008 : s == OSSL_PKEY_PARAM_rsa_factor4 ? 3020 : s == OSSL_PKEY_PARAM_rsa_factor5 ? 3032 : s == OSSL_PKEY_PARAM_rsa_factor6 ? 3044 : s == OSSL_PKEY_PARAM_rsa_factor7 ? 3056 : s == OSSL_PKEY_PARAM_rsa_factor8 ? 3068 : s == OSSL_PKEY_PARAM_rsa_factor9 ? 3080 : s == OSSL_PKEY_PARAM_rsa_n ? 122 : -1) {
        default:
          break;
        case 1373:
          goto ossl_pkey_param_rsa_coefficient1;
        case 1390:
          goto ossl_pkey_param_rsa_coefficient2;
        case 1407:
          goto ossl_pkey_param_rsa_coefficient3;
        case 1424:
          goto ossl_pkey_param_rsa_coefficient4;
        case 1441:
          goto ossl_pkey_param_rsa_coefficient5;
        case 1458:
          goto ossl_pkey_param_rsa_coefficient6;
        case 1475:
          goto ossl_pkey_param_rsa_coefficient7;
        case 1492:
          goto ossl_pkey_param_rsa_coefficient8;
        case 1509:
          goto ossl_pkey_param_rsa_coefficient9;
        case 25:
          goto ossl_pkey_param_rsa_d;
        case 1015:
          goto ossl_pkey_param_rsa_derive_from_pq;
        case 191:
          goto ossl_pkey_param_rsa_e;
        case 2313:
          goto ossl_pkey_param_rsa_exponent1;
        case 2043:
          goto ossl_pkey_param_rsa_exponent10;
        case 2327:
          goto ossl_pkey_param_rsa_exponent2;
        case 2341:
          goto ossl_pkey_param_rsa_exponent3;
        case 2355:
          goto ossl_pkey_param_rsa_exponent4;
        case 2369:
          goto ossl_pkey_param_rsa_exponent5;
        case 2383:
          goto ossl_pkey_param_rsa_exponent6;
        case 2397:
          goto ossl_pkey_param_rsa_exponent7;
        case 2411:
          goto ossl_pkey_param_rsa_exponent8;
        case 2425:
          goto ossl_pkey_param_rsa_exponent9;
        case 2984:
          goto ossl_pkey_param_rsa_factor1;
        case 2741:
          goto ossl_pkey_param_rsa_factor10;
        case 2996:
          goto ossl_pkey_param_rsa_factor2;
        case 3008:
          goto ossl_pkey_param_rsa_factor3;
        case 3020:
          goto ossl_pkey_param_rsa_factor4;
        case 3032:
          goto ossl_pkey_param_rsa_factor5;
        case 3044:
          goto ossl_pkey_param_rsa_factor6;
        case 3056:
          goto ossl_pkey_param_rsa_factor7;
        case 3068:
          goto ossl_pkey_param_rsa_factor8;
        case 3080:
          goto ossl_pkey_param_rsa_factor9;
        case 122:
          goto ossl_pkey_param_rsa_n;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_rsa_d:
          if (__builtin_expect(!!(r->d != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6726, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->d = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_rsa_e:
          if (__builtin_expect(!!(r->e != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6741, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->e = (OSSL_PARAM *)p;
        }
      break;
      case 'n':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_rsa_n:
          if (__builtin_expect(!!(r->n != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6756, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->n = (OSSL_PARAM *)p;
        }
      break;
      case 'r':
        switch (s[1]) {
        default:
          break;
        case 's':
          switch (s[2]) {
          default:
            break;
          case 'a':
            switch (s[3]) {
            default:
              break;
            case '-':
              switch (s[4]) {
              default:
                break;
              case 'c':
                switch (s[5]) {
                default:
                  break;
                case 'o':
                  switch (s[6]) {
                  default:
                    break;
                  case 'e':
                    switch (s[7]) {
                    default:
                      break;
                    case 'f':
                      switch (s[8]) {
                      default:
                        break;
                      case 'f':
                        switch (s[9]) {
                        default:
                          break;
                        case 'i':
                          switch (s[10]) {
                          default:
                            break;
                          case 'c':
                            switch (s[11]) {
                            default:
                              break;
                            case 'i':
                              switch (s[12]) {
                              default:
                                break;
                              case 'e':
                                switch (s[13]) {
                                default:
                                  break;
                                case 'n':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case 't':
                                    switch (s[15]) {
                                    default:
                                      break;
                                    case '1':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient1:
                                        if (__builtin_expect(!!(r->mp.coeffs[0] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6831, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[0] = (OSSL_PARAM *)p;
                                      }
                                    break;
                                    case '2':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient2:
                                        if (__builtin_expect(!!(r->mp.coeffs[1] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6847, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[1] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '3':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient3:
                                        if (__builtin_expect(!!(r->mp.coeffs[2] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6865, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[2] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '4':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient4:
                                        if (__builtin_expect(!!(r->mp.coeffs[3] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6883, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[3] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '5':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient5:
                                        if (__builtin_expect(!!(r->mp.coeffs[4] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6901, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[4] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '6':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient6:
                                        if (__builtin_expect(!!(r->mp.coeffs[5] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6919, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[5] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '7':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient7:
                                        if (__builtin_expect(!!(r->mp.coeffs[6] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6937, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[6] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '8':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient8:
                                        if (__builtin_expect(!!(r->mp.coeffs[7] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6955, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[7] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '9':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient9:
                                        if (__builtin_expect(!!(r->mp.coeffs[8] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6973, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[8] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    }
                                  break;
                                  }
                                break;
                                }
                              break;
                              }
                            break;
                            }
                          break;
                          }
                        break;
                        }
                      break;
                      }
                    break;
                    }
                  break;
                  }
                break;
                }
              break;
              case 'd':
                if (__builtin_expect(!!(strcmp("erive-from-pq", s + 5) == 0), 1)) {
                  ossl_pkey_param_rsa_derive_from_pq:
                  if (__builtin_expect(!!(r->derive != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7009, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->derive = (OSSL_PARAM *)p;
                }
              break;
              case 'e':
                switch (s[5]) {
                default:
                  break;
                case 'x':
                  switch (s[6]) {
                  default:
                    break;
                  case 'p':
                    switch (s[7]) {
                    default:
                      break;
                    case 'o':
                      switch (s[8]) {
                      default:
                        break;
                      case 'n':
                        switch (s[9]) {
                        default:
                          break;
                        case 'e':
                          switch (s[10]) {
                          default:
                            break;
                          case 'n':
                            switch (s[11]) {
                            default:
                              break;
                            case 't':
                              switch (s[12]) {
                              default:
                                break;
                              case '1':
                                switch (s[13]) {
                                default:
                                  break;
                                case '0':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case '\x00':
                                    ossl_pkey_param_rsa_exponent10:
                                    if (__builtin_expect(!!(r->mp.exps[9] != ((void *)0)), 0)) {
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7061, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7074, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[0] = (OSSL_PARAM *)p;
                                }
                              break;
                              case '2':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent2:
                                  if (__builtin_expect(!!(r->mp.exps[1] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7089, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[1] = (OSSL_PARAM *)p;
                                }
                              break;
                              case '3':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent3:
                                  if (__builtin_expect(!!(r->mp.exps[2] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7105, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[2] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '4':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent4:
                                  if (__builtin_expect(!!(r->mp.exps[3] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7123, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[3] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '5':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent5:
                                  if (__builtin_expect(!!(r->mp.exps[4] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7141, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[4] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '6':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent6:
                                  if (__builtin_expect(!!(r->mp.exps[5] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7159, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[5] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '7':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent7:
                                  if (__builtin_expect(!!(r->mp.exps[6] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7177, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[6] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '8':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent8:
                                  if (__builtin_expect(!!(r->mp.exps[7] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7195, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[7] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '9':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent9:
                                  if (__builtin_expect(!!(r->mp.exps[8] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7213, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[8] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              }
                            break;
                            }
                          break;
                          }
                        break;
                        }
                      break;
                      }
                    break;
                    }
                  break;
                  }
                break;
                }
              break;
              case 'f':
                switch (s[5]) {
                default:
                  break;
                case 'a':
                  switch (s[6]) {
                  default:
                    break;
                  case 'c':
                    switch (s[7]) {
                    default:
                      break;
                    case 't':
                      switch (s[8]) {
                      default:
                        break;
                      case 'o':
                        switch (s[9]) {
                        default:
                          break;
                        case 'r':
                          switch (s[10]) {
                          default:
                            break;
                          case '1':
                            switch (s[11]) {
                            default:
                              break;
                            case '0':
                              switch (s[12]) {
                              default:
                                break;
                              case '\x00':
                                ossl_pkey_param_rsa_factor10:
                                if (__builtin_expect(!!(r->mp.factors[9] != ((void *)0)), 0)) {
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7275, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7288, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[0] = (OSSL_PARAM *)p;
                            }
                          break;
                          case '2':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor2:
                              if (__builtin_expect(!!(r->mp.factors[1] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7303, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[1] = (OSSL_PARAM *)p;
                            }
                          break;
                          case '3':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor3:
                              if (__builtin_expect(!!(r->mp.factors[2] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7319, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[2] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '4':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor4:
                              if (__builtin_expect(!!(r->mp.factors[3] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7337, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[3] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '5':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor5:
                              if (__builtin_expect(!!(r->mp.factors[4] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7355, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[4] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '6':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor6:
                              if (__builtin_expect(!!(r->mp.factors[5] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7373, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[5] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '7':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor7:
                              if (__builtin_expect(!!(r->mp.factors[6] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7391, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[6] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '8':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor8:
                              if (__builtin_expect(!!(r->mp.factors[7] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7409, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[7] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '9':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor9:
                              if (__builtin_expect(!!(r->mp.factors[8] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7427, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[8] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          }
                        break;
                        }
                      break;
                      }
                    break;
                    }
                  break;
                  }
                break;
                }
              break;
              }
            break;
            }
          break;
          }
        break;
        }
      break;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static int rsa_pss_pkey_import_from_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_rsa_coefficient1 ? 1373 : s == OSSL_PKEY_PARAM_rsa_coefficient2 ? 1390 : s == OSSL_PKEY_PARAM_rsa_coefficient3 ? 1407 : s == OSSL_PKEY_PARAM_rsa_coefficient4 ? 1424 : s == OSSL_PKEY_PARAM_rsa_coefficient5 ? 1441 : s == OSSL_PKEY_PARAM_rsa_coefficient6 ? 1458 : s == OSSL_PKEY_PARAM_rsa_coefficient7 ? 1475 : s == OSSL_PKEY_PARAM_rsa_coefficient8 ? 1492 : s == OSSL_PKEY_PARAM_rsa_coefficient9 ? 1509 : s == OSSL_PKEY_PARAM_rsa_d ? 25 : s == OSSL_PKEY_PARAM_rsa_derive_from_pq ? 1015 : s == OSSL_PKEY_PARAM_rsa_digest ? 1366 : s == OSSL_PKEY_PARAM_rsa_digest_props ? 1599 : s == OSSL_PKEY_PARAM_rsa_e ? 191 : s == OSSL_PKEY_PARAM_rsa_exponent1 ? 2313 : s == OSSL_PKEY_PARAM_rsa_exponent10 ? 2043 : s == OSSL_PKEY_PARAM_rsa_exponent2 ? 2327 : s == OSSL_PKEY_PARAM_rsa_exponent3 ? 2341 : s == OSSL_PKEY_PARAM_rsa_exponent4 ? 2355 : s == OSSL_PKEY_PARAM_rsa_exponent5 ? 2369 : s == OSSL_PKEY_PARAM_rsa_exponent6 ? 2383 : s == OSSL_PKEY_PARAM_rsa_exponent7 ? 2397 : s == OSSL_PKEY_PARAM_rsa_exponent8 ? 2411 : s == OSSL_PKEY_PARAM_rsa_exponent9 ? 2425 : s == OSSL_PKEY_PARAM_rsa_factor1 ? 2984 : s == OSSL_PKEY_PARAM_rsa_factor10 ? 2741 : s == OSSL_PKEY_PARAM_rsa_factor2 ? 2996 : s == OSSL_PKEY_PARAM_rsa_factor3 ? 3008 : s == OSSL_PKEY_PARAM_rsa_factor4 ? 3020 : s == OSSL_PKEY_PARAM_rsa_factor5 ? 3032 : s == OSSL_PKEY_PARAM_rsa_factor6 ? 3044 : s == OSSL_PKEY_PARAM_rsa_factor7 ? 3056 : s == OSSL_PKEY_PARAM_rsa_factor8 ? 3068 : s == OSSL_PKEY_PARAM_rsa_factor9 ? 3080 : s == OSSL_PKEY_PARAM_rsa_maskgenfunc ? 4071 : s == OSSL_PKEY_PARAM_rsa_mgf1_digest ? 2780 : s == OSSL_PKEY_PARAM_rsa_n ? 122 : s == OSSL_PKEY_PARAM_rsa_pss_saltlen ? 3770 : -1) {
        default:
          break;
        case 1373:
          goto ossl_pkey_param_rsa_coefficient1;
        case 1390:
          goto ossl_pkey_param_rsa_coefficient2;
        case 1407:
          goto ossl_pkey_param_rsa_coefficient3;
        case 1424:
          goto ossl_pkey_param_rsa_coefficient4;
        case 1441:
          goto ossl_pkey_param_rsa_coefficient5;
        case 1458:
          goto ossl_pkey_param_rsa_coefficient6;
        case 1475:
          goto ossl_pkey_param_rsa_coefficient7;
        case 1492:
          goto ossl_pkey_param_rsa_coefficient8;
        case 1509:
          goto ossl_pkey_param_rsa_coefficient9;
        case 25:
          goto ossl_pkey_param_rsa_d;
        case 1015:
          goto ossl_pkey_param_rsa_derive_from_pq;
        case 1366:
          goto ossl_pkey_param_rsa_digest;
        case 1599:
          goto ossl_pkey_param_rsa_digest_props;
        case 191:
          goto ossl_pkey_param_rsa_e;
        case 2313:
          goto ossl_pkey_param_rsa_exponent1;
        case 2043:
          goto ossl_pkey_param_rsa_exponent10;
        case 2327:
          goto ossl_pkey_param_rsa_exponent2;
        case 2341:
          goto ossl_pkey_param_rsa_exponent3;
        case 2355:
          goto ossl_pkey_param_rsa_exponent4;
        case 2369:
          goto ossl_pkey_param_rsa_exponent5;
        case 2383:
          goto ossl_pkey_param_rsa_exponent6;
        case 2397:
          goto ossl_pkey_param_rsa_exponent7;
        case 2411:
          goto ossl_pkey_param_rsa_exponent8;
        case 2425:
          goto ossl_pkey_param_rsa_exponent9;
        case 2984:
          goto ossl_pkey_param_rsa_factor1;
        case 2741:
          goto ossl_pkey_param_rsa_factor10;
        case 2996:
          goto ossl_pkey_param_rsa_factor2;
        case 3008:
          goto ossl_pkey_param_rsa_factor3;
        case 3020:
          goto ossl_pkey_param_rsa_factor4;
        case 3032:
          goto ossl_pkey_param_rsa_factor5;
        case 3044:
          goto ossl_pkey_param_rsa_factor6;
        case 3056:
          goto ossl_pkey_param_rsa_factor7;
        case 3068:
          goto ossl_pkey_param_rsa_factor8;
        case 3080:
          goto ossl_pkey_param_rsa_factor9;
        case 4071:
          goto ossl_pkey_param_rsa_maskgenfunc;
        case 2780:
          goto ossl_pkey_param_rsa_mgf1_digest;
        case 122:
          goto ossl_pkey_param_rsa_n;
        case 3770:
          goto ossl_pkey_param_rsa_pss_saltlen;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case 'i':
          if (__builtin_expect(!!(strcmp("gest", s + 2) == 0), 1)) {
            ossl_pkey_param_rsa_digest:
            if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7884, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->digest = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_rsa_d:
          if (__builtin_expect(!!(r->d != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7895, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->d = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_rsa_e:
          if (__builtin_expect(!!(r->e != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7910, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->e = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'g':
          switch (s[2]) {
          default:
            break;
          case 'f':
            switch (s[3]) {
            default:
              break;
            case '1':
              if (__builtin_expect(!!(strcmp("-digest", s + 4) == 0), 1)) {
                ossl_pkey_param_rsa_mgf1_digest:
                if (__builtin_expect(!!(r->mgf1_digest != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7934, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->mgf1_digest = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_pkey_param_rsa_maskgenfunc:
              if (__builtin_expect(!!(r->maskgenfunc != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7945, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->maskgenfunc = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'n':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_rsa_n:
          if (__builtin_expect(!!(r->n != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7962, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->n = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_digest_props:
          if (__builtin_expect(!!(r->digest_props != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 7974, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest_props = (OSSL_PARAM *)p;
        }
      break;
      case 'r':
        switch (s[1]) {
        default:
          break;
        case 's':
          switch (s[2]) {
          default:
            break;
          case 'a':
            switch (s[3]) {
            default:
              break;
            case '-':
              switch (s[4]) {
              default:
                break;
              case 'c':
                switch (s[5]) {
                default:
                  break;
                case 'o':
                  switch (s[6]) {
                  default:
                    break;
                  case 'e':
                    switch (s[7]) {
                    default:
                      break;
                    case 'f':
                      switch (s[8]) {
                      default:
                        break;
                      case 'f':
                        switch (s[9]) {
                        default:
                          break;
                        case 'i':
                          switch (s[10]) {
                          default:
                            break;
                          case 'c':
                            switch (s[11]) {
                            default:
                              break;
                            case 'i':
                              switch (s[12]) {
                              default:
                                break;
                              case 'e':
                                switch (s[13]) {
                                default:
                                  break;
                                case 'n':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case 't':
                                    switch (s[15]) {
                                    default:
                                      break;
                                    case '1':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient1:
                                        if (__builtin_expect(!!(r->mp.coeffs[0] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8049, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[0] = (OSSL_PARAM *)p;
                                      }
                                    break;
                                    case '2':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient2:
                                        if (__builtin_expect(!!(r->mp.coeffs[1] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8065, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[1] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '3':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient3:
                                        if (__builtin_expect(!!(r->mp.coeffs[2] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8083, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[2] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '4':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient4:
                                        if (__builtin_expect(!!(r->mp.coeffs[3] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8101, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[3] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '5':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient5:
                                        if (__builtin_expect(!!(r->mp.coeffs[4] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8119, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[4] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '6':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient6:
                                        if (__builtin_expect(!!(r->mp.coeffs[5] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8137, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[5] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '7':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient7:
                                        if (__builtin_expect(!!(r->mp.coeffs[6] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8155, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[6] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '8':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient8:
                                        if (__builtin_expect(!!(r->mp.coeffs[7] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8173, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[7] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    case '9':
                                      switch (s[16]) {
                                      default:
                                        break;
                                      case '\x00':
                                        ossl_pkey_param_rsa_coefficient9:
                                        if (__builtin_expect(!!(r->mp.coeffs[8] != ((void *)0)), 0)) {
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8191, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                          return 0;
                                        }
                                      r->mp.coeffs[8] = (OSSL_PARAM *)p;
                                      break;
                                      }
                                    break;
                                    }
                                  break;
                                  }
                                break;
                                }
                              break;
                              }
                            break;
                            }
                          break;
                          }
                        break;
                        }
                      break;
                      }
                    break;
                    }
                  break;
                  }
                break;
                }
              break;
              case 'd':
                if (__builtin_expect(!!(strcmp("erive-from-pq", s + 5) == 0), 1)) {
                  ossl_pkey_param_rsa_derive_from_pq:
                  if (__builtin_expect(!!(r->derive != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8227, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->derive = (OSSL_PARAM *)p;
                }
              break;
              case 'e':
                switch (s[5]) {
                default:
                  break;
                case 'x':
                  switch (s[6]) {
                  default:
                    break;
                  case 'p':
                    switch (s[7]) {
                    default:
                      break;
                    case 'o':
                      switch (s[8]) {
                      default:
                        break;
                      case 'n':
                        switch (s[9]) {
                        default:
                          break;
                        case 'e':
                          switch (s[10]) {
                          default:
                            break;
                          case 'n':
                            switch (s[11]) {
                            default:
                              break;
                            case 't':
                              switch (s[12]) {
                              default:
                                break;
                              case '1':
                                switch (s[13]) {
                                default:
                                  break;
                                case '0':
                                  switch (s[14]) {
                                  default:
                                    break;
                                  case '\x00':
                                    ossl_pkey_param_rsa_exponent10:
                                    if (__builtin_expect(!!(r->mp.exps[9] != ((void *)0)), 0)) {
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8279, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8292, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[0] = (OSSL_PARAM *)p;
                                }
                              break;
                              case '2':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent2:
                                  if (__builtin_expect(!!(r->mp.exps[1] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8307, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[1] = (OSSL_PARAM *)p;
                                }
                              break;
                              case '3':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent3:
                                  if (__builtin_expect(!!(r->mp.exps[2] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8323, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[2] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '4':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent4:
                                  if (__builtin_expect(!!(r->mp.exps[3] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8341, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[3] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '5':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent5:
                                  if (__builtin_expect(!!(r->mp.exps[4] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8359, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[4] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '6':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent6:
                                  if (__builtin_expect(!!(r->mp.exps[5] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8377, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[5] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '7':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent7:
                                  if (__builtin_expect(!!(r->mp.exps[6] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8395, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[6] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '8':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent8:
                                  if (__builtin_expect(!!(r->mp.exps[7] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8413, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[7] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              case '9':
                                switch (s[13]) {
                                default:
                                  break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent9:
                                  if (__builtin_expect(!!(r->mp.exps[8] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8431, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                    return 0;
                                  }
                                r->mp.exps[8] = (OSSL_PARAM *)p;
                                break;
                                }
                              break;
                              }
                            break;
                            }
                          break;
                          }
                        break;
                        }
                      break;
                      }
                    break;
                    }
                  break;
                  }
                break;
                }
              break;
              case 'f':
                switch (s[5]) {
                default:
                  break;
                case 'a':
                  switch (s[6]) {
                  default:
                    break;
                  case 'c':
                    switch (s[7]) {
                    default:
                      break;
                    case 't':
                      switch (s[8]) {
                      default:
                        break;
                      case 'o':
                        switch (s[9]) {
                        default:
                          break;
                        case 'r':
                          switch (s[10]) {
                          default:
                            break;
                          case '1':
                            switch (s[11]) {
                            default:
                              break;
                            case '0':
                              switch (s[12]) {
                              default:
                                break;
                              case '\x00':
                                ossl_pkey_param_rsa_factor10:
                                if (__builtin_expect(!!(r->mp.factors[9] != ((void *)0)), 0)) {
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8493, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8506, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[0] = (OSSL_PARAM *)p;
                            }
                          break;
                          case '2':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor2:
                              if (__builtin_expect(!!(r->mp.factors[1] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8521, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[1] = (OSSL_PARAM *)p;
                            }
                          break;
                          case '3':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor3:
                              if (__builtin_expect(!!(r->mp.factors[2] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8537, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[2] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '4':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor4:
                              if (__builtin_expect(!!(r->mp.factors[3] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8555, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[3] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '5':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor5:
                              if (__builtin_expect(!!(r->mp.factors[4] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8573, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[4] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '6':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor6:
                              if (__builtin_expect(!!(r->mp.factors[5] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8591, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[5] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '7':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor7:
                              if (__builtin_expect(!!(r->mp.factors[6] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8609, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[6] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '8':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor8:
                              if (__builtin_expect(!!(r->mp.factors[7] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8627, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[7] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          case '9':
                            switch (s[11]) {
                            default:
                              break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor9:
                              if (__builtin_expect(!!(r->mp.factors[8] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8645, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->mp.factors[8] = (OSSL_PARAM *)p;
                            break;
                            }
                          break;
                          }
                        break;
                        }
                      break;
                      }
                    break;
                    }
                  break;
                  }
                break;
                }
              break;
              }
            break;
            }
          break;
          }
        break;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("altlen", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_pss_saltlen:
          if (__builtin_expect(!!(r->pss_saltlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 8679, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pss_saltlen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_struct rsa_prime_info_st {
  BIGNUM * r;
  BIGNUM * d;
  BIGNUM * t;
  BIGNUM * pp;
  BN_MONT_CTX * m;
};

c_typedef struct rsa_prime_info_st RSA_PRIME_INFO;

c_fwd struct stack_st_RSA_PRIME_INFO;

c_pp "__attribute__((unused))"
c_fn static inline int sk_RSA_PRIME_INFO_num(const struct stack_st_RSA_PRIME_INFO * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline RSA_PRIME_INFO * sk_RSA_PRIME_INFO_value(const struct stack_st_RSA_PRIME_INFO * sk, int idx) {
  return (RSA_PRIME_INFO *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_struct rsa_st {
  int dummy_zero;
  OSSL_LIB_CTX * libctx;
  int32_t version;
  const RSA_METHOD * meth;
  BIGNUM * n;
  BIGNUM * e;
  BIGNUM * d;
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * dmp1;
  BIGNUM * dmq1;
  BIGNUM * iqmp;
  RSA_PSS_PARAMS_30 pss_params;
  RSA_PSS_PARAMS * pss;
  struct stack_st_RSA_PRIME_INFO * prime_infos;
  CRYPTO_EX_DATA ex_data;
  CRYPTO_REF_COUNT references;
  int flags;
  BN_MONT_CTX * _method_mod_n;
  BN_MONT_CTX * _method_mod_p;
  BN_MONT_CTX * _method_mod_q;
  void * blindings_sa;
  CRYPTO_RWLOCK * lock;
  int dirty_cnt;
};

c_struct rsa_meth_st {
  char * name;
  int (*rsa_pub_enc)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_pub_dec)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_priv_enc)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_priv_dec)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_mod_exp)(BIGNUM *, const BIGNUM *, RSA *, BN_CTX *);
  int (*bn_mod_exp)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(RSA *);
  int (*finish)(RSA *);
  int flags;
  char * app_data;
  int (*rsa_sign)(int, const unsigned char *, unsigned int, unsigned char *, unsigned int *, const RSA *);
  int (*rsa_verify)(int, const unsigned char *, unsigned int, const unsigned char *, unsigned int, const RSA *);
  int (*rsa_keygen)(RSA *, int, BIGNUM *, BN_GENCB *);
  int (*rsa_multi_prime_keygen)(RSA *, int, int, BIGNUM *, BN_GENCB *);
};

c_proto RSA_PSS_PARAMS * ossl_rsa_pss_params_create(const EVP_MD * sigmd, const EVP_MD * mgf1md, int saltlen);

c_proto int ossl_rsa_pss_get_param(const RSA_PSS_PARAMS * pss, const EVP_MD * * pmd, const EVP_MD * * pmgf1md, int * psaltlen);

c_fn static int rsa_param_encode(const EVP_PKEY * pkey, ASN1_STRING * * pstr, int * pstrtype) {
  const RSA * rsa = pkey->pkey.rsa;
  *pstr = ((void *)0);
  if (RSA_test_flags(rsa, 61440) != 4096) {
    *pstrtype = 5;
    return 1;
  }
  if (rsa->pss == ((void *)0)) {
    *pstrtype = -1;
    return 1;
  }
  if (ASN1_item_pack(rsa->pss, (RSA_PSS_PARAMS_it()), pstr) == ((void *)0))
    return 0;
  *pstrtype = 16;
  return 1;
}

c_fn static int rsa_pub_encode(X509_PUBKEY * pk, const EVP_PKEY * pkey) {
  unsigned char * penc = ((void *)0);
  int penclen;
  ASN1_STRING * str;
  int strtype;
  if (!rsa_param_encode(pkey, &str, &strtype))
    return 0;
  penclen = i2d_RSAPublicKey(pkey->pkey.rsa, &penc);
  if (penclen <= 0) {
    ASN1_STRING_free(str);
    return 0;
  }
  if (X509_PUBKEY_set0_param(pk, OBJ_nid2obj(pkey->ameth->pkey_id), strtype, str, penc, penclen))
    return 1;
  CRYPTO_free(penc, "crypto/rsa/rsa_ameth.c", 72);
  ASN1_STRING_free(str);
  return 0;
}

c_fn static int rsa_pub_decode(EVP_PKEY * pkey, const X509_PUBKEY * pubkey) {
  const unsigned char * p;
  int pklen;
  X509_ALGOR * alg;
  RSA * rsa = ((void *)0);
  if (!X509_PUBKEY_get0_param(((void *)0), &p, &pklen, &alg, pubkey))
    return 0;
  if ((rsa = d2i_RSAPublicKey(((void *)0), &p, pklen)) == ((void *)0))
    return 0;
  if (!ossl_rsa_param_decode(rsa, alg)) {
    RSA_free(rsa);
    return 0;
  }
  RSA_clear_flags(rsa, 61440);
  switch (pkey->ameth->pkey_id) {
  case 6:
    RSA_set_flags(rsa, 0);
  break;
  case 912:
    RSA_set_flags(rsa, 4096);
  break;
  default:
    break;
  }
  if (!EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, rsa)) {
    RSA_free(rsa);
    return 0;
  }
  return 1;
}

c_fn static int rsa_pub_cmp(const EVP_PKEY * a, const EVP_PKEY * b) {
  if (((RSA_flags(a->pkey.rsa) & 1)) || (RSA_flags(b->pkey.rsa) & 1)) {
    return 1;
  }
  if (BN_cmp(b->pkey.rsa->n, a->pkey.rsa->n) != 0 || BN_cmp(b->pkey.rsa->e, a->pkey.rsa->e) != 0)
    return 0;
  return 1;
}

c_fn static int old_rsa_priv_decode(EVP_PKEY * pkey, const unsigned char * * pder, int derlen) {
  RSA * rsa;
  if ((rsa = d2i_RSAPrivateKey(((void *)0), pder, derlen)) == ((void *)0))
    return 0;
  EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, rsa);
  return 1;
}

c_fn static int old_rsa_priv_encode(const EVP_PKEY * pkey, unsigned char * * pder) {
  return i2d_RSAPrivateKey(pkey->pkey.rsa, pder);
}

c_fn static int rsa_priv_encode(PKCS8_PRIV_KEY_INFO * p8, const EVP_PKEY * pkey) {
  unsigned char * rk = ((void *)0);
  int rklen;
  ASN1_STRING * str;
  int strtype;
  if (!rsa_param_encode(pkey, &str, &strtype))
    return 0;
  rklen = i2d_RSAPrivateKey(pkey->pkey.rsa, &rk);
  if (rklen <= 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 158, __func__), ERR_set_error)((4), ((13 | (2 << 18L))), ((void *)0));
    ASN1_STRING_free(str);
    return 0;
  }
  if (!PKCS8_pkey_set0(p8, OBJ_nid2obj(pkey->ameth->pkey_id), 0, strtype, str, rk, rklen)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 165, __func__), ERR_set_error)((4), ((13 | (2 << 18L))), ((void *)0));
    ASN1_STRING_free(str);
    CRYPTO_clear_free(rk, rklen, "crypto/rsa/rsa_ameth.c", 167);
    return 0;
  }
  return 1;
}

c_fn static int rsa_priv_decode(EVP_PKEY * pkey, const PKCS8_PRIV_KEY_INFO * p8) {
  int ret = 0;
  RSA * rsa = ossl_rsa_key_from_pkcs8(p8, ((void *)0), ((void *)0));
  if (rsa != ((void *)0)) {
    ret = 1;
    EVP_PKEY_assign(pkey, pkey->ameth->pkey_id, rsa);
  }
  return ret;
}

c_fn static int int_rsa_size(const EVP_PKEY * pkey) {
  return RSA_size(pkey->pkey.rsa);
}

c_fn static int rsa_bits(const EVP_PKEY * pkey) {
  return BN_num_bits(pkey->pkey.rsa->n);
}

c_fn static int rsa_security_bits(const EVP_PKEY * pkey) {
  return RSA_security_bits(pkey->pkey.rsa);
}

c_fn static void int_rsa_free(EVP_PKEY * pkey) {
  RSA_free(pkey->pkey.rsa);
}

c_fn static int rsa_pss_param_print(BIO * bp, int pss_key, RSA_PSS_PARAMS * pss, int indent) {
  int rv = 0;
  X509_ALGOR * maskHash = ((void *)0);
  if (!BIO_indent(bp, indent, 128))
    goto err;
  if (pss_key) {
    if (pss == ((void *)0)) {
      if (BIO_puts(bp, "No PSS parameter restrictions\x0a") <= 0)
        return 0;
      return 1;
    } else {
      if (BIO_puts(bp, "PSS parameter restrictions:") <= 0)
        return 0;
    }
  } else
    if (pss == ((void *)0)) {
      if (BIO_puts(bp, "(INVALID PSS PARAMETERS)\x0a") <= 0)
        return 0;
      return 1;
    }
  if (BIO_puts(bp, "\x0a") <= 0)
    goto err;
  if (pss_key)
    indent += 2;
  if (!BIO_indent(bp, indent, 128))
    goto err;
  if (BIO_puts(bp, "Hash Algorithm: ") <= 0)
    goto err;
  if (pss->hashAlgorithm) {
    if (i2a_ASN1_OBJECT(bp, pss->hashAlgorithm->algorithm) <= 0)
      goto err;
  } else
    if (BIO_puts(bp, "sha1 (default)") <= 0) {
      goto err;
    }
  if (BIO_puts(bp, "\x0a") <= 0)
    goto err;
  if (!BIO_indent(bp, indent, 128))
    goto err;
  if (BIO_puts(bp, "Mask Algorithm: ") <= 0)
    goto err;
  if (pss->maskGenAlgorithm) {
    if (i2a_ASN1_OBJECT(bp, pss->maskGenAlgorithm->algorithm) <= 0)
      goto err;
    if (BIO_puts(bp, " with ") <= 0)
      goto err;
    maskHash = ossl_x509_algor_mgf1_decode(pss->maskGenAlgorithm);
    if (maskHash != ((void *)0)) {
      if (i2a_ASN1_OBJECT(bp, maskHash->algorithm) <= 0)
        goto err;
    } else
      if (BIO_puts(bp, "INVALID") <= 0) {
        goto err;
      }
  } else
    if (BIO_puts(bp, "mgf1 with sha1 (default)") <= 0) {
      goto err;
    }
  BIO_puts(bp, "\x0a");
  if (!BIO_indent(bp, indent, 128))
    goto err;
  if (BIO_printf(bp, "%s Salt Length: 0x", pss_key ? "Minimum" : "") <= 0)
    goto err;
  if (pss->saltLength) {
    if (i2a_ASN1_INTEGER(bp, pss->saltLength) <= 0)
      goto err;
  } else
    if (BIO_puts(bp, "14 (default)") <= 0) {
      goto err;
    }
  BIO_puts(bp, "\x0a");
  if (!BIO_indent(bp, indent, 128))
    goto err;
  if (BIO_puts(bp, "Trailer Field: 0x") <= 0)
    goto err;
  if (pss->trailerField) {
    if (i2a_ASN1_INTEGER(bp, pss->trailerField) <= 0)
      goto err;
  } else
    if (BIO_puts(bp, "01 (default)") <= 0) {
      goto err;
    }
  BIO_puts(bp, "\x0a");
  rv = 1;
  err:
  X509_ALGOR_free(maskHash);
  return rv;
}

c_fn static int pkey_rsa_print(BIO * bp, const EVP_PKEY * pkey, int off, int priv) {
  const RSA * x = pkey->pkey.rsa;
  char * str;
  const char * s;
  int ret = 0;
  int mod_len = 0;
  int ex_primes;
  if (x->n != ((void *)0))
    mod_len = BN_num_bits(x->n);
  ex_primes = sk_RSA_PRIME_INFO_num(x->prime_infos);
  if (!BIO_indent(bp, off, 128))
    goto err;
  if (BIO_printf(bp, "%s ", (pkey->ameth->pkey_id == 912) ? "RSA-PSS" : "RSA") <= 0)
    goto err;
  if (priv && x->d) {
    if (BIO_printf(bp, "Private-Key: (%d bit, %d primes)\x0a", mod_len, ex_primes <= 0 ? 2 : ex_primes + 2) <= 0)
      goto err;
    str = "modulus:";
    s = "publicExponent:";
  } else {
    if (BIO_printf(bp, "Public-Key: (%d bit)\x0a", mod_len) <= 0)
      goto err;
    str = "Modulus:";
    s = "Exponent:";
  }
  if (!ASN1_bn_print(bp, str, x->n, ((void *)0), off))
    goto err;
  if (!ASN1_bn_print(bp, s, x->e, ((void *)0), off))
    goto err;
  if (priv) {
    int i;
    if (!ASN1_bn_print(bp, "privateExponent:", x->d, ((void *)0), off))
      goto err;
    if (!ASN1_bn_print(bp, "prime1:", x->p, ((void *)0), off))
      goto err;
    if (!ASN1_bn_print(bp, "prime2:", x->q, ((void *)0), off))
      goto err;
    if (!ASN1_bn_print(bp, "exponent1:", x->dmp1, ((void *)0), off))
      goto err;
    if (!ASN1_bn_print(bp, "exponent2:", x->dmq1, ((void *)0), off))
      goto err;
    if (!ASN1_bn_print(bp, "coefficient:", x->iqmp, ((void *)0), off))
      goto err;
    for (i = 0; i < sk_RSA_PRIME_INFO_num(x->prime_infos); i++) {
      BIGNUM * bn = ((void *)0);
      RSA_PRIME_INFO * pinfo;
      int j;
      pinfo = sk_RSA_PRIME_INFO_value(x->prime_infos, i);
      for (j = 0; j < 3; j++) {
        if (!BIO_indent(bp, off, 128))
          goto err;
        switch (j) {
        case 0:
          if (BIO_printf(bp, "prime%d:", i + 3) <= 0)
            goto err;
        bn = pinfo->r;
        break;
        case 1:
          if (BIO_printf(bp, "exponent%d:", i + 3) <= 0)
            goto err;
        bn = pinfo->d;
        break;
        case 2:
          if (BIO_printf(bp, "coefficient%d:", i + 3) <= 0)
            goto err;
        bn = pinfo->t;
        break;
        default:
          break;
        }
        if (!ASN1_bn_print(bp, "", bn, ((void *)0), off))
          goto err;
      }
    }
  }
  if ((pkey->ameth->pkey_id == 912) && !rsa_pss_param_print(bp, 1, x->pss, off))
    goto err;
  ret = 1;
  err:
  return ret;
}

c_fn static int rsa_pub_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return pkey_rsa_print(bp, pkey, indent, 0);
}

c_fn static int rsa_priv_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return pkey_rsa_print(bp, pkey, indent, 1);
}

c_fn static int rsa_sig_print(BIO * bp, const X509_ALGOR * sigalg, const ASN1_STRING * sig, int indent, ASN1_PCTX * pctx) {
  if (OBJ_obj2nid(sigalg->algorithm) == 912) {
    int rv;
    RSA_PSS_PARAMS * pss = ossl_rsa_pss_decode(sigalg);
    rv = rsa_pss_param_print(bp, 0, pss, indent);
    RSA_PSS_PARAMS_free(pss);
    if (!rv)
      return 0;
  } else
    if (BIO_puts(bp, "\x0a") <= 0) {
      return 0;
    }
  if (sig)
    return X509_signature_dump(bp, sig, indent);
  return 1;
}

c_fn static int rsa_pkey_ctrl(EVP_PKEY * pkey, int op, long arg1, void * arg2) {
  const EVP_MD * md;
  const EVP_MD * mgf1md;
  int min_saltlen;
  switch (op) {
  case 3:
    if (pkey->pkey.rsa->pss != ((void *)0)) {
      if (!ossl_rsa_pss_get_param(pkey->pkey.rsa->pss, &md, &mgf1md, &min_saltlen)) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 432, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      *(int *)arg2 = EVP_MD_get_type(md);
      return 2;
    }
  *(int *)arg2 = 672;
  return 1;
  default:
    return -2;
  }
}

c_fn static RSA_PSS_PARAMS * rsa_ctx_to_pss(EVP_PKEY_CTX * pkctx) {
  const EVP_MD * sigmd;
  const EVP_MD * mgf1md;
  EVP_PKEY * pk = EVP_PKEY_CTX_get0_pkey(pkctx);
  int saltlen;
  int saltlenMax = -1;
  int md_size;
  if (EVP_PKEY_CTX_get_signature_md(pkctx, &sigmd) <= 0)
    return ((void *)0);
  md_size = EVP_MD_get_size(sigmd);
  if (md_size <= 0)
    return ((void *)0);
  if (EVP_PKEY_CTX_get_rsa_mgf1_md(pkctx, &mgf1md) <= 0)
    return ((void *)0);
  if (EVP_PKEY_CTX_get_rsa_pss_saltlen(pkctx, &saltlen) <= 0)
    return ((void *)0);
  if (saltlen == -1) {
    saltlen = md_size;
  } else
    if (saltlen == -4) {
      saltlen = -3;
      saltlenMax = md_size;
    }
  if (saltlen == -3 || saltlen == -2) {
    saltlen = EVP_PKEY_get_size(pk) - md_size - 2;
    if ((EVP_PKEY_get_bits(pk) & 7) == 1)
      saltlen.-;
    if (saltlen < 0)
      return ((void *)0);
    if (saltlenMax >= 0 && saltlen > saltlenMax)
      saltlen = saltlenMax;
  }
  return ossl_rsa_pss_params_create(sigmd, mgf1md, saltlen);
}

c_fn RSA_PSS_PARAMS * ossl_rsa_pss_params_create(const EVP_MD * sigmd, const EVP_MD * mgf1md, int saltlen) {
  RSA_PSS_PARAMS * pss = RSA_PSS_PARAMS_new();
  if (pss == ((void *)0))
    goto err;
  if (saltlen != 20) {
    pss->saltLength = ASN1_INTEGER_new();
    if (pss->saltLength == ((void *)0))
      goto err;
    if (!ASN1_INTEGER_set(pss->saltLength, saltlen))
      goto err;
  }
  if (!ossl_x509_algor_new_from_md(&pss->hashAlgorithm, sigmd))
    goto err;
  if (mgf1md == ((void *)0))
    mgf1md = sigmd;
  if (!ossl_x509_algor_md_to_mgf1(&pss->maskGenAlgorithm, mgf1md))
    goto err;
  if (!ossl_x509_algor_new_from_md(&pss->maskHash, mgf1md))
    goto err;
  return pss;
  err:
  RSA_PSS_PARAMS_free(pss);
  return ((void *)0);
}

c_fn ASN1_STRING * ossl_rsa_ctx_to_pss_string(EVP_PKEY_CTX * pkctx) {
  RSA_PSS_PARAMS * pss = rsa_ctx_to_pss(pkctx);
  ASN1_STRING * os;
  if (pss == ((void *)0))
    return ((void *)0);
  os = ASN1_item_pack(pss, (RSA_PSS_PARAMS_it()), ((void *)0));
  RSA_PSS_PARAMS_free(pss);
  return os;
}

c_fn int ossl_rsa_pss_to_ctx(EVP_MD_CTX * ctx, EVP_PKEY_CTX * pkctx, const X509_ALGOR * sigalg, EVP_PKEY * pkey) {
  int rv = -1;
  int saltlen;
  const EVP_MD * mgf1md = ((void *)0);
  const EVP_MD * md = ((void *)0);
  RSA_PSS_PARAMS * pss;
  if (OBJ_obj2nid(sigalg->algorithm) != 912) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 552, __func__), ERR_set_error)((4), (155), ((void *)0));
    return -1;
  }
  pss = ossl_rsa_pss_decode(sigalg);
  if (!ossl_rsa_pss_get_param(pss, &md, &mgf1md, &saltlen)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 559, __func__), ERR_set_error)((4), (149), ((void *)0));
    goto err;
  }
  if (pkey) {
    if (!EVP_DigestVerifyInit(ctx, &pkctx, md, ((void *)0), pkey))
      goto err;
  } else {
    const EVP_MD * checkmd;
    if (EVP_PKEY_CTX_get_signature_md(pkctx, &checkmd) <= 0)
      goto err;
    if (EVP_MD_get_type(md) != EVP_MD_get_type(checkmd)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 572, __func__), ERR_set_error)((4), (158), ((void *)0));
      goto err;
    }
  }
  if (EVP_PKEY_CTX_set_rsa_padding(pkctx, 6) <= 0)
    goto err;
  if (EVP_PKEY_CTX_set_rsa_pss_saltlen(pkctx, saltlen) <= 0)
    goto err;
  if (EVP_PKEY_CTX_set_rsa_mgf1_md(pkctx, mgf1md) <= 0)
    goto err;
  rv = 1;
  err:
  RSA_PSS_PARAMS_free(pss);
  return rv;
}

c_fn static int rsa_pss_verify_param(const EVP_MD * * pmd, const EVP_MD * * pmgf1md, int * psaltlen, int * ptrailerField) {
  if (psaltlen != ((void *)0) && *psaltlen < 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 597, __func__), ERR_set_error)((4), (150), ((void *)0));
    return 0;
  }
  if (ptrailerField != ((void *)0) && *ptrailerField != 1) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 605, __func__), ERR_set_error)((4), (139), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ossl_rsa_pss_get_param(const RSA_PSS_PARAMS * pss, const EVP_MD * * pmd, const EVP_MD * * pmgf1md, int * psaltlen) {
  int trailerField = 0;
  return ossl_rsa_pss_get_param_unverified(pss, pmd, pmgf1md, psaltlen, &trailerField) && rsa_pss_verify_param(pmd, pmgf1md, psaltlen, &trailerField);
}

c_fn static int rsa_item_verify(EVP_MD_CTX * ctx, const ASN1_ITEM * it, const void * asn, const X509_ALGOR * sigalg, const ASN1_BIT_STRING * sig, EVP_PKEY * pkey) {
  if (OBJ_obj2nid(sigalg->algorithm) != 912) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 640, __func__), ERR_set_error)((4), (155), ((void *)0));
    return -1;
  }
  if (ossl_rsa_pss_to_ctx(ctx, ((void *)0), sigalg, pkey) > 0) {
    return 2;
  }
  return -1;
}

c_fn static int rsa_item_sign(EVP_MD_CTX * ctx, const ASN1_ITEM * it, const void * asn, X509_ALGOR * alg1, X509_ALGOR * alg2, ASN1_BIT_STRING * sig) {
  int pad_mode;
  EVP_PKEY_CTX * pkctx = EVP_MD_CTX_get_pkey_ctx(ctx);
  if (pkctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 658, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (EVP_PKEY_CTX_get_rsa_padding(pkctx, &pad_mode) <= 0)
    return 0;
  if (pad_mode == 1)
    return 2;
  if (pad_mode == 6) {
    unsigned char aid[128];
    size_t aid_len = 0;
    OSSL_PARAM params[2];
    if ((pkctx)->keymgmt == ((void *)0)) {
      ASN1_STRING * os1 = ((void *)0);
      os1 = ossl_rsa_ctx_to_pss_string(pkctx);
      if (os1 == ((void *)0))
        return 0;
      if (alg2 != ((void *)0)) {
        ASN1_STRING * os2 = ASN1_STRING_dup(os1);
        if (os2 == ((void *)0)) {
          ASN1_STRING_free(os1);
          return 0;
        }
        if (!X509_ALGOR_set0(alg2, OBJ_nid2obj(912), 16, os2)) {
          ASN1_STRING_free(os1);
          ASN1_STRING_free(os2);
          return 0;
        }
      }
      if (!X509_ALGOR_set0(alg1, OBJ_nid2obj(912), 16, os1)) {
        ASN1_STRING_free(os1);
        return 0;
      }
      return 3;
    }
    params[0] = OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_algorithm_id, aid, (sizeof((aid))));
    params[1] = OSSL_PARAM_construct_end();
    if (EVP_PKEY_CTX_get_params(pkctx, params) <= 0)
      return 0;
    if ((aid_len = params[0].return_size) == 0)
      return 0;
    if (alg1 != ((void *)0)) {
      const unsigned char * pp = aid;
      if (d2i_X509_ALGOR(&alg1, &pp, (long)aid_len) == ((void *)0))
        return 0;
    }
    if (alg2 != ((void *)0)) {
      const unsigned char * pp = aid;
      if (d2i_X509_ALGOR(&alg2, &pp, (long)aid_len) == ((void *)0))
        return 0;
    }
    return 3;
  }
  return 2;
}

c_fn static int rsa_sig_info_set(X509_SIG_INFO * siginf, const X509_ALGOR * sigalg, const ASN1_STRING * sig) {
  int rv = 0;
  int mdnid;
  int saltlen;
  int md_size;
  uint32_t flags;
  const EVP_MD * mgf1md = ((void *)0);
  const EVP_MD * md = ((void *)0);
  RSA_PSS_PARAMS * pss;
  int secbits;
  if (OBJ_obj2nid(sigalg->algorithm) != 912)
    return 0;
  pss = ossl_rsa_pss_decode(sigalg);
  if (!ossl_rsa_pss_get_param(pss, &md, &mgf1md, &saltlen))
    goto err;
  md_size = EVP_MD_get_size(md);
  if (md_size <= 0)
    goto err;
  mdnid = EVP_MD_get_type(md);
  if ((mdnid == 672 || mdnid == 673 || mdnid == 674) && mdnid == EVP_MD_get_type(mgf1md) && saltlen == md_size)
    flags = 2;
  else
    flags = 0;
  secbits = md_size * 4;
  if (mdnid == 64)
    secbits = 64;
  else
    if (mdnid == 114)
      secbits = 68;
    else
      if (mdnid == 4)
        secbits = 39;
  X509_SIG_INFO_set(siginf, mdnid, 912, secbits, flags);
  rv = 1;
  err:
  RSA_PSS_PARAMS_free(pss);
  return rv;
}

c_fn static int rsa_pkey_check(const EVP_PKEY * pkey) {
  return RSA_check_key_ex(pkey->pkey.rsa, ((void *)0));
}

c_fn static size_t rsa_pkey_dirty_cnt(const EVP_PKEY * pkey) {
  return pkey->pkey.rsa->dirty_cnt;
}

c_fn static int rsa_int_export_to(const EVP_PKEY * from, int rsa_type, void * to_keydata, OSSL_FUNC_keymgmt_import_fn * importer, OSSL_LIB_CTX * libctx, const char * propq) {
  RSA * rsa = from->pkey.rsa;
  OSSL_PARAM_BLD * tmpl = OSSL_PARAM_BLD_new();
  OSSL_PARAM * params = ((void *)0);
  int selection = 0;
  int rv = 0;
  if (tmpl == ((void *)0))
    return 0;
  if (RSA_get0_n(rsa) == ((void *)0) || RSA_get0_e(rsa) == ((void *)0))
    goto err;
  if (!ossl_rsa_todata(rsa, tmpl, ((void *)0), 1))
    goto err;
  selection |= 2;
  if (RSA_get0_d(rsa) != ((void *)0))
    selection |= 1;
  if (rsa->pss != ((void *)0)) {
    const EVP_MD * md = ((void *)0);
    const EVP_MD * mgf1md = ((void *)0);
    int md_nid;
    int mgf1md_nid;
    int saltlen;
    int trailerfield;
    RSA_PSS_PARAMS_30 pss_params;
    if (!ossl_rsa_pss_get_param_unverified(rsa->pss, &md, &mgf1md, &saltlen, &trailerfield))
      goto err;
    md_nid = EVP_MD_get_type(md);
    mgf1md_nid = EVP_MD_get_type(mgf1md);
    if (!ossl_rsa_pss_params_30_set_defaults(&pss_params) || !ossl_rsa_pss_params_30_set_hashalg(&pss_params, md_nid) || !ossl_rsa_pss_params_30_set_maskgenhashalg(&pss_params, mgf1md_nid) || !ossl_rsa_pss_params_30_set_saltlen(&pss_params, saltlen) || !ossl_rsa_pss_params_30_todata(&pss_params, tmpl, ((void *)0)))
      goto err;
    selection |= 128;
  }
  if ((params = OSSL_PARAM_BLD_to_param(tmpl)) == ((void *)0))
    goto err;
  rv = importer(to_keydata, selection, params);
  err:
  OSSL_PARAM_free(params);
  OSSL_PARAM_BLD_free(tmpl);
  return rv;
}

c_fn static int rsa_int_import_from(const RSA_PARAMS * p, EVP_PKEY_CTX * pctx, int rsa_type) {
  EVP_PKEY * pkey = EVP_PKEY_CTX_get0_pkey(pctx);
  RSA * rsa = ossl_rsa_new_with_ctx(pctx->libctx);
  RSA_PSS_PARAMS_30 rsa_pss_params = { 0 };
  int pss_defaults_set = 0;
  int ok = 0;
  if (rsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_ameth.c", 865, __func__), ERR_set_error)((5), ((4 | (2 << 18L))), ((void *)0));
    return 0;
  }
  RSA_clear_flags(rsa, 61440);
  RSA_set_flags(rsa, rsa_type);
  if (!ossl_rsa_pss_params_30_fromdata_parsed(&rsa_pss_params, &pss_defaults_set, p, pctx->libctx))
    goto err;
  switch (rsa_type) {
  case 0:
    if (!ossl_rsa_pss_params_30_is_unrestricted(&rsa_pss_params))
      goto err;
  break;
  case 4096:
    if (!ossl_rsa_pss_params_30_is_unrestricted(&rsa_pss_params)) {
      int mdnid = ossl_rsa_pss_params_30_hashalg(&rsa_pss_params);
      int mgf1mdnid = ossl_rsa_pss_params_30_maskgenhashalg(&rsa_pss_params);
      int saltlen = ossl_rsa_pss_params_30_saltlen(&rsa_pss_params);
      const EVP_MD * md = EVP_get_digestbyname(OBJ_nid2sn(mdnid));
      const EVP_MD * mgf1md = EVP_get_digestbyname(OBJ_nid2sn(mgf1mdnid));
      if ((rsa->pss = ossl_rsa_pss_params_create(md, mgf1md, saltlen)) == ((void *)0))
        goto err;
    }
  break;
  default:
    goto err;
  }
  if (!ossl_rsa_fromdata_parsed(rsa, p, 1))
    goto err;
  switch (rsa_type) {
  case 0:
    ok = EVP_PKEY_assign((pkey), 6, (rsa));
  break;
  case 4096:
    ok = EVP_PKEY_assign(pkey, 912, rsa);
  break;
  }
  err:
  if (!ok)
    RSA_free(rsa);
  return ok;
}

c_fn static int rsa_pkey_export_to(const EVP_PKEY * from, void * to_keydata, OSSL_FUNC_keymgmt_import_fn * importer, OSSL_LIB_CTX * libctx, const char * propq) {
  return rsa_int_export_to(from, 0, to_keydata, importer, libctx, propq);
}

c_fn static int rsa_pss_pkey_export_to(const EVP_PKEY * from, void * to_keydata, OSSL_FUNC_keymgmt_import_fn * importer, OSSL_LIB_CTX * libctx, const char * propq) {
  return rsa_int_export_to(from, 4096, to_keydata, importer, libctx, propq);
}

c_fn static int rsa_pkey_import_from(const OSSL_PARAM * params, void * vpctx) {
  EVP_PKEY_CTX * pctx = vpctx;
  RSA_PARAMS p;
  if (pctx == ((void *)0) || !rsa_pkey_import_from_decoder(params, &p))
    return 0;
  return rsa_int_import_from(&p, pctx, 0);
}

c_fn static int rsa_pss_pkey_import_from(const OSSL_PARAM * params, void * vpctx) {
  EVP_PKEY_CTX * pctx = vpctx;
  RSA_PARAMS p;
  if (pctx == ((void *)0) || !rsa_pss_pkey_import_from_decoder(params, &p))
    return 0;
  return rsa_int_import_from(&p, pctx, 4096);
}

c_fn static int rsa_pkey_copy(EVP_PKEY * to, EVP_PKEY * from) {
  RSA * rsa = from->pkey.rsa;
  RSA * dupkey = ((void *)0);
  int ret;
  if (rsa != ((void *)0)) {
    dupkey = ossl_rsa_dup(rsa, ((1 | 2) | (4 | 128)));
    if (dupkey == ((void *)0))
      return 0;
  }
  ret = EVP_PKEY_assign(to, from->type, dupkey);
  if (!ret)
    RSA_free(dupkey);
  return ret;
}

c_global const EVP_PKEY_ASN1_METHOD ossl_rsa_asn1_meths[2] = { {
    6, 6, 4, "RSA", "OpenSSL RSA method", rsa_pub_decode, rsa_pub_encode, rsa_pub_cmp,
    rsa_pub_print, rsa_priv_decode, rsa_priv_encode, rsa_priv_print, int_rsa_size, rsa_bits, rsa_security_bits, 0,
    0, 0, 0, 0, 0, rsa_sig_print, int_rsa_free, rsa_pkey_ctrl,
    old_rsa_priv_decode, old_rsa_priv_encode, rsa_item_verify, rsa_item_sign, rsa_sig_info_set, rsa_pkey_check, 0, 0,
    0, 0, 0, 0, rsa_pkey_dirty_cnt, rsa_pkey_export_to, rsa_pkey_import_from, rsa_pkey_copy
  }, { 19, 6, 1 } };

c_global const EVP_PKEY_ASN1_METHOD ossl_rsa_pss_asn1_meth = {
  912, 912, 4, "RSA-PSS", "OpenSSL RSA-PSS method", rsa_pub_decode, rsa_pub_encode, rsa_pub_cmp,
  rsa_pub_print, rsa_priv_decode, rsa_priv_encode, rsa_priv_print, int_rsa_size, rsa_bits, rsa_security_bits, 0,
  0, 0, 0, 0, 0, rsa_sig_print, int_rsa_free, rsa_pkey_ctrl,
  0, 0, rsa_item_verify, rsa_item_sign, rsa_sig_info_set, rsa_pkey_check, 0, 0,
  0, 0, 0, 0, rsa_pkey_dirty_cnt, rsa_pss_pkey_export_to, rsa_pss_pkey_import_from, rsa_pkey_copy
};

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaAmeth
