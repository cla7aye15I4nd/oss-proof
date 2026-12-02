import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcAmeth

open C99

c_tu_begin sourceTU "crypto/ec/ec_ameth.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint32_t uint32_t;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BIO_indent(BIO * b, int indent, int max);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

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

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto int ASN1_buf_print(BIO * bp, const unsigned char * buf, size_t buflen, int off);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto void OSSL_PARAM_free(OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto size_t OBJ_length(const ASN1_OBJECT * obj);

c_proto int EVP_PKEY_get_id(const EVP_PKEY * pkey);

c_proto int EVP_PKEY_set_type(EVP_PKEY * pkey, int type);

c_proto extern int EVP_PKEY_assign(EVP_PKEY * pkey, int type, void * key);

c_proto extern const struct ec_key_st * EVP_PKEY_get0_EC_KEY(const EVP_PKEY * pkey);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto void EC_GROUP_free(EC_GROUP * group);

c_proto EC_GROUP * EC_GROUP_dup(const EC_GROUP * src);

c_proto int EC_GROUP_order_bits(const EC_GROUP * group);

c_proto int EC_GROUP_security_bits(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_asn1_flag(const EC_GROUP * group);

c_proto int EC_GROUP_check(const EC_GROUP * group, BN_CTX * ctx);

c_proto int EC_GROUP_cmp(const EC_GROUP * a, const EC_GROUP * b, BN_CTX * ctx);

c_proto size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto int EC_POINT_cmp(const EC_GROUP * group, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx);

c_proto extern int ECPKParameters_print(BIO * bp, const EC_GROUP * x, int off);

c_proto extern EC_KEY * EC_KEY_new_ex(OSSL_LIB_CTX * ctx, const char * propq);

c_proto extern EC_KEY * EC_KEY_new(void);

c_proto extern int EC_KEY_get_flags(const EC_KEY * key);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern EC_KEY * EC_KEY_dup(const EC_KEY * src);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern int EC_KEY_set_group(EC_KEY * key, const EC_GROUP * group);

c_proto extern const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_proto extern unsigned int EC_KEY_get_enc_flags(const EC_KEY * key);

c_proto extern void EC_KEY_set_enc_flags(EC_KEY * eckey, unsigned int flags);

c_proto extern point_conversion_form_t EC_KEY_get_conv_form(const EC_KEY * key);

c_proto extern int EC_KEY_check_key(const EC_KEY * key);

c_proto extern size_t EC_KEY_key2buf(const EC_KEY * key, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto extern int EC_KEY_oct2key(EC_KEY * key, const unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto extern size_t EC_KEY_priv2buf(const EC_KEY * eckey, unsigned char * * pbuf);

c_proto extern EC_KEY * d2i_ECPrivateKey(EC_KEY * * key, const unsigned char * * in, long len);

c_proto extern int i2d_ECPrivateKey(const EC_KEY * key, unsigned char * * out);

c_proto extern EC_KEY * d2i_ECParameters(EC_KEY * * key, const unsigned char * * in, long len);

c_proto extern int i2d_ECParameters(const EC_KEY * key, unsigned char * * out);

c_proto extern EC_KEY * o2i_ECPublicKey(EC_KEY * * key, const unsigned char * * in, long len);

c_proto extern int i2o_ECPublicKey(const EC_KEY * key, unsigned char * * out);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_proto extern int ECDSA_size(const EC_KEY * eckey);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int PKCS8_pkey_set0(PKCS8_PRIV_KEY_INFO * priv, ASN1_OBJECT * aobj, int version, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_set0_param(X509_PUBKEY * pub, ASN1_OBJECT * aobj, int ptype, void * pval, unsigned char * penc, int penclen);

c_proto int X509_PUBKEY_get0_param(ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, X509_ALGOR * * pa, const X509_PUBKEY * pub);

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

c_proto EC_KEY * evp_pkey_get0_EC_KEY_int(const EVP_PKEY * pkey);

c_struct ec_params_st {
  OSSL_PARAM * group_name;
  OSSL_PARAM * encoding;
  OSSL_PARAM * pt_format;
  OSSL_PARAM * field_type;
  OSSL_PARAM * p;
  OSSL_PARAM * a;
  OSSL_PARAM * b;
  OSSL_PARAM * generator;
  OSSL_PARAM * order;
  OSSL_PARAM * cofactor;
  OSSL_PARAM * seed;
  OSSL_PARAM * decoded;
  OSSL_PARAM * pub;
  OSSL_PARAM * priv;
  OSSL_PARAM * pub_x;
  OSSL_PARAM * pub_y;
  OSSL_PARAM * encoded_pub;
  OSSL_PARAM * use_cofactor;
  OSSL_PARAM * include_public;
  OSSL_PARAM * group_check;
  OSSL_PARAM * bits;
  OSSL_PARAM * field_degree;
  OSSL_PARAM * secbits;
  OSSL_PARAM * maxsize;
  OSSL_PARAM * seccat;
  OSSL_PARAM * default_digest;
  OSSL_PARAM * char2_m;
  OSSL_PARAM * char2_type;
  OSSL_PARAM * char2_tp;
  OSSL_PARAM * char2_k1;
  OSSL_PARAM * char2_k2;
  OSSL_PARAM * char2_k3;
  OSSL_PARAM * dhkem_ikm;
};

c_typedef struct ec_params_st EC_PARAMS;

c_proto int ossl_ec_group_todata(const EC_GROUP * group, OSSL_PARAM_BLD * tmpl, OSSL_PARAM * params, OSSL_LIB_CTX * libctx, const char * propq, BN_CTX * bnctx, unsigned char * * genbuf);

c_proto int ossl_ec_group_fromdata_parsed(EC_KEY * ec, const EC_PARAMS * params);

c_proto int ossl_ec_key_fromdata_parsed(EC_KEY * ecx, const EC_PARAMS * params, int include_private);

c_proto int ossl_ec_key_otherparams_fromdata_parsed(EC_KEY * ec, const EC_PARAMS * params);

c_proto EC_KEY * ossl_ec_key_param_from_x509_algor(const X509_ALGOR * palg, OSSL_LIB_CTX * libctx, const char * propq);

c_proto EC_KEY * ossl_ec_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_global extern const char *const OSSL_PKEY_PARAM_ec_a;

c_global extern const char *const OSSL_PKEY_PARAM_ec_b;

c_global extern const char *const OSSL_PKEY_PARAM_ec_cofactor;

c_global extern const char *const OSSL_PKEY_PARAM_ec_decoded_from_explicit_params;

c_global extern const char *const OSSL_PKEY_PARAM_ec_encoding;

c_global extern const char *const OSSL_PKEY_PARAM_ec_field_type;

c_global extern const char *const OSSL_PKEY_PARAM_ec_generator;

c_global extern const char *const OSSL_PKEY_PARAM_ec_group_check_type;

c_global extern const char *const OSSL_PKEY_PARAM_ec_include_public;

c_global extern const char *const OSSL_PKEY_PARAM_ec_order;

c_global extern const char *const OSSL_PKEY_PARAM_ec_p;

c_global extern const char *const OSSL_PKEY_PARAM_ec_point_conversion_format;

c_global extern const char *const OSSL_PKEY_PARAM_ec_seed;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_PKEY_PARAM_pub_key;

c_global extern const char *const OSSL_PKEY_PARAM_use_cofactor_ecdh;

c_pp "__attribute__((unused))"
c_fn static int ec_pkey_import_from_decoder(const OSSL_PARAM * p, struct ec_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_ec_a ? 1981 : s == OSSL_PKEY_PARAM_ec_b ? 3999 : s == OSSL_PKEY_PARAM_ec_cofactor ? 3627 : s == OSSL_PKEY_PARAM_ec_decoded_from_explicit_params ? 283 : s == OSSL_PKEY_PARAM_ec_encoding ? 1568 : s == OSSL_PKEY_PARAM_ec_field_type ? 3270 : s == OSSL_PKEY_PARAM_ec_generator ? 736 : s == OSSL_PKEY_PARAM_ec_group_check_type ? 2960 : s == OSSL_PKEY_PARAM_ec_include_public ? 2028 : s == OSSL_PKEY_PARAM_ec_order ? 3965 : s == OSSL_PKEY_PARAM_ec_p ? 3987 : s == OSSL_PKEY_PARAM_ec_point_conversion_format ? 2715 : s == OSSL_PKEY_PARAM_ec_seed ? 953 : s == OSSL_PKEY_PARAM_group_name ? 3983 : s == OSSL_PKEY_PARAM_priv_key ? 4042 : s == OSSL_PKEY_PARAM_pub_key ? 4055 : s == OSSL_PKEY_PARAM_use_cofactor_ecdh ? 1164 : -1) {
        default:
          break;
        case 1981:
          goto ossl_pkey_param_ec_a;
        case 3999:
          goto ossl_pkey_param_ec_b;
        case 3627:
          goto ossl_pkey_param_ec_cofactor;
        case 283:
          goto ossl_pkey_param_ec_decoded_from_explicit_params;
        case 1568:
          goto ossl_pkey_param_ec_encoding;
        case 3270:
          goto ossl_pkey_param_ec_field_type;
        case 736:
          goto ossl_pkey_param_ec_generator;
        case 2960:
          goto ossl_pkey_param_ec_group_check_type;
        case 2028:
          goto ossl_pkey_param_ec_include_public;
        case 3965:
          goto ossl_pkey_param_ec_order;
        case 3987:
          goto ossl_pkey_param_ec_p;
        case 2715:
          goto ossl_pkey_param_ec_point_conversion_format;
        case 953:
          goto ossl_pkey_param_ec_seed;
        case 3983:
          goto ossl_pkey_param_group_name;
        case 4042:
          goto ossl_pkey_param_priv_key;
        case 4055:
          goto ossl_pkey_param_pub_key;
        case 1164:
          goto ossl_pkey_param_use_cofactor_ecdh;
        }
      switch (s[0]) {
      default:
        break;
      case 'a':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_ec_a:
          if (__builtin_expect(!!(r->a != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3845, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->a = (OSSL_PARAM *)p;
        }
      break;
      case 'b':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_ec_b:
          if (__builtin_expect(!!(r->b != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3860, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->b = (OSSL_PARAM *)p;
        }
      break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ofactor", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_cofactor:
          if (__builtin_expect(!!(r->cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3872, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->cofactor = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("ecoded-from-explicit", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_decoded_from_explicit_params:
          if (__builtin_expect(!!(r->decoded != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3884, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->decoded = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ncoding", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_encoding:
          if (__builtin_expect(!!(r->encoding != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3896, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->encoding = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("ield-type", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_field_type:
          if (__builtin_expect(!!(r->field_type != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3908, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->field_type = (OSSL_PARAM *)p;
        }
      break;
      case 'g':
        switch (s[1]) {
        default:
          break;
        case 'e':
          if (__builtin_expect(!!(strcmp("nerator", s + 2) == 0), 1)) {
            ossl_pkey_param_ec_generator:
            if (__builtin_expect(!!(r->generator != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3924, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->generator = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'o':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'p':
                switch (s[5]) {
                default:
                  break;
                case '-':
                  if (__builtin_expect(!!(strcmp("check", s + 6) == 0), 1)) {
                    ossl_pkey_param_ec_group_check_type:
                    if (__builtin_expect(!!(r->group_check != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3952, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                    r->group_check = (OSSL_PARAM *)p;
                  }
                break;
                case '\x00':
                  ossl_pkey_param_group_name:
                  if (__builtin_expect(!!(r->group_name != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3963, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->group_name = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'i':
        if (__builtin_expect(!!(strcmp("nclude-public", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_include_public:
          if (__builtin_expect(!!(r->include_public != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3979, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->include_public = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("rder", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_order:
          if (__builtin_expect(!!(r->order != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 3991, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->order = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'o':
          if (__builtin_expect(!!(strcmp("int-format", s + 2) == 0), 1)) {
            ossl_pkey_param_ec_point_conversion_format:
            if (__builtin_expect(!!(r->pt_format != ((void *)0)), 0)) {
              continue;
            }
            r->pt_format = (OSSL_PARAM *)p;
          }
        break;
        case 'r':
          if (__builtin_expect(!!(strcmp("iv", s + 2) == 0), 1)) {
            ossl_pkey_param_priv_key:
            if (__builtin_expect(!!(r->priv != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4017, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->priv = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_pkey_param_pub_key:
            if (__builtin_expect(!!(r->pub != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4029, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pub = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_ec_p:
          if (__builtin_expect(!!(r->p != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4040, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->p = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("eed", s + 1) == 0), 1)) {
          ossl_pkey_param_ec_seed:
          if (__builtin_expect(!!(r->seed != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4052, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->seed = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("se-cofactor-flag", s + 1) == 0), 1)) {
          ossl_pkey_param_use_cofactor_ecdh:
          if (__builtin_expect(!!(r->use_cofactor != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/ec_params.h", 4064, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->use_cofactor = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_struct x509_sig_info_st {
  int mdnid;
  int pknid;
  int secbits;
  uint32_t flags;
};

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_proto int ossl_x509_PUBKEY_get0_libctx(OSSL_LIB_CTX * * plibctx, const char * * ppropq, const X509_PUBKEY * key);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int OSSL_PARAM_BLD_push_int(OSSL_PARAM_BLD * bld, const char * key, int val);

c_proto int OSSL_PARAM_BLD_push_BN_pad(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn, size_t sz);

c_proto int OSSL_PARAM_BLD_push_octet_string(OSSL_PARAM_BLD * bld, const char * key, const void * buf, size_t bsize);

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

c_fn static int eckey_param2type(int * pptype, void * * ppval, const EC_KEY * ec_key) {
  const EC_GROUP * group;
  int nid;
  if (ec_key == ((void *)0) || (group = EC_KEY_get0_group(ec_key)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 36, __func__), ERR_set_error)((16), (124), ((void *)0));
    return 0;
  }
  if (EC_GROUP_get_asn1_flag(group) && (nid = EC_GROUP_get_curve_name(group))) {
    ASN1_OBJECT * asn1obj = OBJ_nid2obj(nid);
    if (asn1obj == ((void *)0) || OBJ_length(asn1obj) == 0) {
      (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 46, __func__), ERR_set_error)((16), (167), ((void *)0));
      return 0;
    }
    *ppval = asn1obj;
    *pptype = 6;
  } else {
    ASN1_STRING * pstr = ((void *)0);
    pstr = ASN1_STRING_new();
    if (pstr == ((void *)0))
      return 0;
    pstr->length = i2d_ECParameters(ec_key, &pstr->data);
    if (pstr->length <= 0) {
      ASN1_STRING_free(pstr);
      (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 60, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
      return 0;
    }
    *ppval = pstr;
    *pptype = 16;
  }
  return 1;
}

c_fn static int eckey_pub_encode(X509_PUBKEY * pk, const EVP_PKEY * pkey) {
  const EC_KEY * ec_key = pkey->pkey.ec;
  void * pval = ((void *)0);
  int ptype;
  unsigned char * penc = ((void *)0);
  unsigned char * p;
  int penclen;
  if (!eckey_param2type(&ptype, &pval, ec_key)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 78, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    return 0;
  }
  penclen = i2o_ECPublicKey(ec_key, ((void *)0));
  if (penclen <= 0)
    goto err;
  penc = CRYPTO_malloc(penclen, "crypto/ec/ec_ameth.c", 84);
  if (penc == ((void *)0))
    goto err;
  p = penc;
  penclen = i2o_ECPublicKey(ec_key, &p);
  if (penclen <= 0)
    goto err;
  if (X509_PUBKEY_set0_param(pk, OBJ_nid2obj(408), ptype, pval, penc, penclen))
    return 1;
  err:
  if (ptype == 16)
    ASN1_STRING_free(pval);
  CRYPTO_free(penc, "crypto/ec/ec_ameth.c", 97);
  return 0;
}

c_fn static int eckey_pub_decode(EVP_PKEY * pkey, const X509_PUBKEY * pubkey) {
  const unsigned char * p = ((void *)0);
  int pklen;
  EC_KEY * eckey = ((void *)0);
  X509_ALGOR * palg;
  OSSL_LIB_CTX * libctx = ((void *)0);
  const char * propq = ((void *)0);
  if (!ossl_x509_PUBKEY_get0_libctx(&libctx, &propq, pubkey) || !X509_PUBKEY_get0_param(((void *)0), &p, &pklen, &palg, pubkey))
    return 0;
  eckey = ossl_ec_key_param_from_x509_algor(palg, libctx, propq);
  if (!eckey)
    return 0;
  if (!o2i_ECPublicKey(&eckey, &p, pklen)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 120, __func__), ERR_set_error)((16), (142), ((void *)0));
    goto ecerr;
  }
  EVP_PKEY_assign((pkey), 408, (eckey));
  return 1;
  ecerr:
  EC_KEY_free(eckey);
  return 0;
}

c_fn static int eckey_pub_cmp(const EVP_PKEY * a, const EVP_PKEY * b) {
  int r;
  const EC_GROUP * group = EC_KEY_get0_group(b->pkey.ec);
  const EC_POINT * pa = EC_KEY_get0_public_key(a->pkey.ec);
  const EC_POINT * pb = EC_KEY_get0_public_key(b->pkey.ec);
  if (group == ((void *)0) || pa == ((void *)0) || pb == ((void *)0))
    return -2;
  r = EC_POINT_cmp(group, pa, pb, ((void *)0));
  if (r == 0)
    return 1;
  if (r == 1)
    return 0;
  return -2;
}

c_fn static int eckey_priv_decode_ex(EVP_PKEY * pkey, const PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * libctx, const char * propq) {
  int ret = 0;
  EC_KEY * eckey = ossl_ec_key_from_pkcs8(p8, libctx, propq);
  if (eckey != ((void *)0)) {
    ret = 1;
    EVP_PKEY_assign((pkey), 408, (eckey));
  }
  return ret;
}

c_fn static int eckey_priv_encode(PKCS8_PRIV_KEY_INFO * p8, const EVP_PKEY * pkey) {
  EC_KEY ec_key = *(pkey->pkey.ec);
  unsigned char * ep = ((void *)0);
  int eplen;
  int ptype;
  void * pval;
  unsigned int old_flags;
  if (!eckey_param2type(&ptype, &pval, &ec_key)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 172, __func__), ERR_set_error)((16), (142), ((void *)0));
    return 0;
  }
  old_flags = EC_KEY_get_enc_flags(&ec_key);
  EC_KEY_set_enc_flags(&ec_key, old_flags | 1);
  eplen = i2d_ECPrivateKey(&ec_key, &ep);
  if (eplen <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 187, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!PKCS8_pkey_set0(p8, OBJ_nid2obj(408), 0, ptype, pval, ep, eplen)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 193, __func__), ERR_set_error)((16), ((13 | (2 << 18L))), ((void *)0));
    CRYPTO_clear_free(ep, eplen, "crypto/ec/ec_ameth.c", 194);
    goto err;
  }
  return 1;
  err:
  if (ptype == 16)
    ASN1_STRING_free(pval);
  return 0;
}

c_fn static int int_ec_size(const EVP_PKEY * pkey) {
  return ECDSA_size(pkey->pkey.ec);
}

c_fn static int ec_bits(const EVP_PKEY * pkey) {
  return EC_GROUP_order_bits(EC_KEY_get0_group(pkey->pkey.ec));
}

c_fn static int ec_security_bits(const EVP_PKEY * pkey) {
  return EC_GROUP_security_bits(EC_KEY_get0_group(pkey->pkey.ec));
}

c_fn static int ec_missing_parameters(const EVP_PKEY * pkey) {
  if (pkey->pkey.ec == ((void *)0) || EC_KEY_get0_group(pkey->pkey.ec) == ((void *)0))
    return 1;
  return 0;
}

c_fn static int ec_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from) {
  EC_GROUP * group = EC_GROUP_dup(EC_KEY_get0_group(from->pkey.ec));
  if (group == ((void *)0))
    return 0;
  if (to->pkey.ec == ((void *)0)) {
    to->pkey.ec = EC_KEY_new();
    if (to->pkey.ec == ((void *)0))
      goto err;
  }
  if (EC_KEY_set_group(to->pkey.ec, group) == 0)
    goto err;
  EC_GROUP_free(group);
  return 1;
  err:
  EC_GROUP_free(group);
  return 0;
}

c_fn static int ec_cmp_parameters(const EVP_PKEY * a, const EVP_PKEY * b) {
  const EC_GROUP * group_a = EC_KEY_get0_group(a->pkey.ec);
  const EC_GROUP * group_b = EC_KEY_get0_group(b->pkey.ec);
  if (group_a == ((void *)0) || group_b == ((void *)0))
    return -2;
  if (EC_GROUP_cmp(group_a, group_b, ((void *)0)))
    return 0;
  else
    return 1;
}

c_fn static void int_ec_free(EVP_PKEY * pkey) {
  EC_KEY_free(pkey->pkey.ec);
}

c_typedef enum { EC_KEY_PRINT_PRIVATE, EC_KEY_PRINT_PUBLIC, EC_KEY_PRINT_PARAM } ec_print_t;

c_fn static int do_EC_KEY_print(BIO * bp, const EC_KEY * x, int off, ec_print_t ktype) {
  const char * ecstr;
  unsigned char * priv = ((void *)0);
  unsigned char * pub = ((void *)0);
  size_t privlen = 0;
  size_t publen = 0;
  int ret = 0;
  const EC_GROUP * group;
  if (x == ((void *)0) || (group = EC_KEY_get0_group(x)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 281, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ktype != EC_KEY_PRINT_PARAM && EC_KEY_get0_public_key(x) != ((void *)0)) {
    publen = EC_KEY_key2buf(x, EC_KEY_get_conv_form(x), &pub, ((void *)0));
    if (publen == 0)
      goto err;
  }
  if (ktype == EC_KEY_PRINT_PRIVATE && EC_KEY_get0_private_key(x) != ((void *)0)) {
    privlen = EC_KEY_priv2buf(x, &priv);
    if (privlen == 0)
      goto err;
  }
  if (ktype == EC_KEY_PRINT_PRIVATE)
    ecstr = "Private-Key";
  else
    if (ktype == EC_KEY_PRINT_PUBLIC)
      ecstr = "Public-Key";
    else
      ecstr = "ECDSA-Parameters";
  if (!BIO_indent(bp, off, 128))
    goto err;
  if (BIO_printf(bp, "%s: (%d bit)\x0a", ecstr, EC_GROUP_order_bits(group)) <= 0)
    goto err;
  if (privlen != 0) {
    if (BIO_printf(bp, "%*spriv:\x0a", off, "") <= 0)
      goto err;
    if (ASN1_buf_print(bp, priv, privlen, off + 4) == 0)
      goto err;
  }
  if (publen != 0) {
    if (BIO_printf(bp, "%*spub:\x0a", off, "") <= 0)
      goto err;
    if (ASN1_buf_print(bp, pub, publen, off + 4) == 0)
      goto err;
  }
  if (!ECPKParameters_print(bp, group, off))
    goto err;
  ret = 1;
  err:
  if (!ret)
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 330, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
  CRYPTO_clear_free(priv, privlen, "crypto/ec/ec_ameth.c", 331);
  CRYPTO_free(pub, "crypto/ec/ec_ameth.c", 332);
  return ret;
}

c_fn static int eckey_param_decode(EVP_PKEY * pkey, const unsigned char * * pder, int derlen) {
  EC_KEY * eckey;
  if ((eckey = d2i_ECParameters(((void *)0), pder, derlen)) == ((void *)0))
    return 0;
  EVP_PKEY_assign((pkey), 408, (eckey));
  return 1;
}

c_fn static int eckey_param_encode(const EVP_PKEY * pkey, unsigned char * * pder) {
  return i2d_ECParameters(pkey->pkey.ec, pder);
}

c_fn static int eckey_param_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return do_EC_KEY_print(bp, pkey->pkey.ec, indent, EC_KEY_PRINT_PARAM);
}

c_fn static int eckey_pub_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return do_EC_KEY_print(bp, pkey->pkey.ec, indent, EC_KEY_PRINT_PUBLIC);
}

c_fn static int eckey_priv_print(BIO * bp, const EVP_PKEY * pkey, int indent, ASN1_PCTX * ctx) {
  return do_EC_KEY_print(bp, pkey->pkey.ec, indent, EC_KEY_PRINT_PRIVATE);
}

c_fn static int old_ec_priv_decode(EVP_PKEY * pkey, const unsigned char * * pder, int derlen) {
  EC_KEY * ec;
  if ((ec = d2i_ECPrivateKey(((void *)0), pder, derlen)) == ((void *)0))
    return 0;
  EVP_PKEY_assign((pkey), 408, (ec));
  return 1;
}

c_fn static int old_ec_priv_encode(const EVP_PKEY * pkey, unsigned char * * pder) {
  return i2d_ECPrivateKey(pkey->pkey.ec, pder);
}

c_fn static int ec_pkey_ctrl(EVP_PKEY * pkey, int op, long arg1, void * arg2) {
  switch (op) {
  case 3:
    if (EVP_PKEY_get_id(pkey) == 1172) {
      *(int *)arg2 = 1143;
      return 2;
    }
  *(int *)arg2 = 672;
  return 1;
  case 9:
    if (!__builtin_expect(!!((((pkey)->type != 0 && (pkey)->keymgmt == ((void *)0))) != 0), 1))
      return 0;
  return EC_KEY_oct2key(evp_pkey_get0_EC_KEY_int(pkey), arg2, arg1, ((void *)0));
  case 10:
    return (int)EC_KEY_key2buf(EVP_PKEY_get0_EC_KEY(pkey), POINT_CONVERSION_UNCOMPRESSED, arg2, ((void *)0));
  default:
    return -2;
  }
}

c_fn static int ec_pkey_check(const EVP_PKEY * pkey) {
  EC_KEY * eckey = pkey->pkey.ec;
  if (eckey->priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 419, __func__), ERR_set_error)((16), (125), ((void *)0));
    return 0;
  }
  return EC_KEY_check_key(eckey);
}

c_fn static int ec_pkey_public_check(const EVP_PKEY * pkey) {
  EC_KEY * eckey = pkey->pkey.ec;
  return EC_KEY_check_key(eckey);
}

c_fn static int ec_pkey_param_check(const EVP_PKEY * pkey) {
  EC_KEY * eckey = pkey->pkey.ec;
  if (eckey->group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 448, __func__), ERR_set_error)((16), (124), ((void *)0));
    return 0;
  }
  return EC_GROUP_check(eckey->group, ((void *)0));
}

c_fn static size_t ec_pkey_dirty_cnt(const EVP_PKEY * pkey) {
  return pkey->pkey.ec->dirty_cnt;
}

c_fn static int ec_pkey_export_to(const EVP_PKEY * from, void * to_keydata, OSSL_FUNC_keymgmt_import_fn * importer, OSSL_LIB_CTX * libctx, const char * propq) {
  const EC_KEY * eckey = ((void *)0);
  const EC_GROUP * ecg = ((void *)0);
  unsigned char * pub_key_buf = ((void *)0);
  unsigned char * gen_buf = ((void *)0);
  size_t pub_key_buflen;
  OSSL_PARAM_BLD * tmpl;
  OSSL_PARAM * params = ((void *)0);
  const BIGNUM * priv_key = ((void *)0);
  const EC_POINT * pub_point = ((void *)0);
  int selection = 0;
  int rv = 0;
  BN_CTX * bnctx = ((void *)0);
  if (from == ((void *)0) || (eckey = from->pkey.ec) == ((void *)0) || (ecg = EC_KEY_get0_group(eckey)) == ((void *)0))
    return 0;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    return 0;
  bnctx = BN_CTX_new_ex(libctx);
  if (bnctx == ((void *)0))
    goto err;
  BN_CTX_start(bnctx);
  if (!ossl_ec_group_todata(ecg, tmpl, ((void *)0), libctx, propq, bnctx, &gen_buf))
    goto err;
  selection |= 4;
  priv_key = EC_KEY_get0_private_key(eckey);
  pub_point = EC_KEY_get0_public_key(eckey);
  if (pub_point != ((void *)0)) {
    point_conversion_form_t format = EC_KEY_get_conv_form(eckey);
    if ((pub_key_buflen = EC_POINT_point2buf(ecg, pub_point, format, &pub_key_buf, bnctx)) == 0 || !OSSL_PARAM_BLD_push_octet_string(tmpl, OSSL_PKEY_PARAM_pub_key, pub_key_buf, pub_key_buflen))
      goto err;
    selection |= 2;
  }
  if (priv_key != ((void *)0)) {
    size_t sz;
    int ecbits;
    int ecdh_cofactor_mode;
    ecbits = EC_GROUP_order_bits(ecg);
    if (ecbits <= 0)
      goto err;
    sz = (ecbits + 7) / 8;
    if (!OSSL_PARAM_BLD_push_BN_pad(tmpl, OSSL_PKEY_PARAM_priv_key, priv_key, sz))
      goto err;
    selection |= 1;
    ecdh_cofactor_mode = (EC_KEY_get_flags(eckey) & 4096) ? 1 : 0;
    if (!OSSL_PARAM_BLD_push_int(tmpl, OSSL_PKEY_PARAM_use_cofactor_ecdh, ecdh_cofactor_mode))
      goto err;
    selection |= 128;
  }
  params = OSSL_PARAM_BLD_to_param(tmpl);
  rv = importer(to_keydata, selection, params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  OSSL_PARAM_free(params);
  CRYPTO_free(pub_key_buf, "crypto/ec/ec_ameth.c", 590);
  CRYPTO_free(gen_buf, "crypto/ec/ec_ameth.c", 591);
  BN_CTX_end(bnctx);
  BN_CTX_free(bnctx);
  return rv;
}

c_fn static int ec_pkey_import_from(const OSSL_PARAM * params, void * vpctx) {
  EVP_PKEY_CTX * pctx = vpctx;
  EVP_PKEY * pkey = EVP_PKEY_CTX_get0_pkey(pctx);
  EC_KEY * ec = EC_KEY_new_ex(pctx->libctx, pctx->propquery);
  EC_PARAMS p;
  if (ec == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_ameth.c", 605, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!ec_pkey_import_from_decoder(params, &p)) {
    EC_KEY_free(ec);
    return 0;
  }
  if (!ossl_ec_group_fromdata_parsed(ec, &p) || !ossl_ec_key_otherparams_fromdata_parsed(ec, &p) || !ossl_ec_key_fromdata_parsed(ec, &p, 1) || !EVP_PKEY_assign((pkey), 408, (ec))) {
    EC_KEY_free(ec);
    return 0;
  }
  return 1;
}

c_fn static int ec_pkey_copy(EVP_PKEY * to, EVP_PKEY * from) {
  EC_KEY * eckey = from->pkey.ec;
  EC_KEY * dupkey = ((void *)0);
  int ret;
  if (eckey != ((void *)0)) {
    dupkey = EC_KEY_dup(eckey);
    if (dupkey == ((void *)0))
      return 0;
  } else {
    return EVP_PKEY_set_type(to, from->type);
  }
  ret = EVP_PKEY_assign((to), 408, (dupkey));
  if (!ret)
    EC_KEY_free(dupkey);
  return ret;
}

c_global const EVP_PKEY_ASN1_METHOD ossl_eckey_asn1_meth = {
  408, 408, 0, "EC", "OpenSSL EC algorithm", eckey_pub_decode, eckey_pub_encode, eckey_pub_cmp,
  eckey_pub_print, ((void *)0), eckey_priv_encode, eckey_priv_print, int_ec_size, ec_bits, ec_security_bits, eckey_param_decode,
  eckey_param_encode, ec_missing_parameters, ec_copy_parameters, ec_cmp_parameters, eckey_param_print, 0, int_ec_free, ec_pkey_ctrl,
  old_ec_priv_decode, old_ec_priv_encode, 0, 0, 0, ec_pkey_check, ec_pkey_public_check, ec_pkey_param_check,
  0, 0, 0, 0, ec_pkey_dirty_cnt, ec_pkey_export_to, ec_pkey_import_from, ec_pkey_copy,
  eckey_priv_decode_ex
};

c_global const EVP_PKEY_ASN1_METHOD ossl_sm2_asn1_meth = { 1172, 408, 1 };

c_fn int EC_KEY_print(BIO * bp, const EC_KEY * x, int off) {
  int private = EC_KEY_get0_private_key(x) != ((void *)0);
  return do_EC_KEY_print(bp, x, off, private ? EC_KEY_PRINT_PRIVATE : EC_KEY_PRINT_PUBLIC);
}

c_fn int ECParameters_print(BIO * bp, const EC_KEY * x) {
  return do_EC_KEY_print(bp, x, 4, EC_KEY_PRINT_PARAM);
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcAmeth
