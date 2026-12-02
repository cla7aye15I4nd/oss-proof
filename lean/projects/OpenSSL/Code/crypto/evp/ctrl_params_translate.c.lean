import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.CtrlParamsTranslate

open C99

c_tu_begin sourceTU "crypto/evp/ctrl_params_translate.c"


c_typedef unsigned long size_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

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

c_typedef struct dh_st DH;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_item_st;

c_typedef struct ossl_item_st OSSL_ITEM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_item_st {
  unsigned int id;
  void * ptr;
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef void CRYPTO_RWLOCK;

c_proto size_t OPENSSL_strlcat(char * dst, const char * src, size_t siz);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_bn2nativepad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto extern int DH_get_nid(const DH * dh);

c_proto extern const BIGNUM * DH_get0_p(const DH * dh);

c_proto extern const BIGNUM * DH_get0_q(const DH * dh);

c_proto extern const BIGNUM * DH_get0_g(const DH * dh);

c_proto extern const BIGNUM * DH_get0_priv_key(const DH * dh);

c_proto extern const BIGNUM * DH_get0_pub_key(const DH * dh);

c_proto extern const BIGNUM * DSA_get0_p(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_q(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_g(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_pub_key(const DSA * d);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_proto const char * OSSL_EC_curve_nid2name(int nid);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_BN(const char * key, unsigned char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_ptr(const char * key, char * * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_ptr(const char * key, void * * buf, size_t bsize);

c_proto int OSSL_PARAM_allocate_from_text(OSSL_PARAM * to, const OSSL_PARAM * paramdefs, const char * key, const char * value, size_t value_n, int * found);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

c_proto int OSSL_PARAM_set_BN(OSSL_PARAM * p, const BIGNUM * val);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_proto int OSSL_PARAM_get_octet_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_ptr(OSSL_PARAM * p, const void * val, size_t used_len);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_degree(const EC_GROUP * group);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto extern int EC_KEY_decoded_from_explicit_params(const EC_KEY * key);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_proto extern int RSA_get_multi_prime_extra_count(const RSA * r);

c_proto extern int RSA_get0_multi_prime_factors(const RSA * r, const BIGNUM * * primes);

c_proto extern int RSA_get0_multi_prime_crt_params(const RSA * r, const BIGNUM * * exps, const BIGNUM * * coeffs);

c_proto extern const BIGNUM * RSA_get0_n(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_e(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_d(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_p(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_q(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_dmp1(const RSA * r);

c_proto extern const BIGNUM * RSA_get0_dmq1(const RSA * r);

c_proto extern const BIGNUM * RSA_get0_iqmp(const RSA * r);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_strtoint(const char * str, char * * endptr, int base, int * result);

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

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_proto const char * OBJ_nid2sn(int n);

c_proto ASN1_OBJECT * OBJ_txt2obj(const char * s, int no_name);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int OBJ_sn2nid(const char * s);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_PKEY_get_base_id(const EVP_PKEY * pkey);

c_proto extern const struct rsa_st * EVP_PKEY_get0_RSA(const EVP_PKEY * pkey);

c_proto extern const struct dsa_st * EVP_PKEY_get0_DSA(const EVP_PKEY * pkey);

c_proto extern const struct dh_st * EVP_PKEY_get0_DH(const EVP_PKEY * pkey);

c_proto extern const struct ec_key_st * EVP_PKEY_get0_EC_KEY(const EVP_PKEY * pkey);

c_proto const OSSL_PARAM * EVP_PKEY_CTX_settable_params(const EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_ctrl(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, int p1, void * p2);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_fwd struct dh_named_group_st;

c_typedef struct dh_named_group_st DH_NAMED_GROUP;

c_proto const DH_NAMED_GROUP * ossl_ffc_uid_to_dh_named_group(int uid);

c_proto const char * ossl_ffc_named_group_get_name(const DH_NAMED_GROUP * arg0);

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

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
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

c_fwd struct stack_st_X509_ATTRIBUTE;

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

c_proto const EVP_CIPHER * evp_get_cipherbyname_ex(OSSL_LIB_CTX * libctx, const char * name);

c_proto const EVP_MD * evp_get_digestbyname_ex(OSSL_LIB_CTX * libctx, const char * name);

c_proto int evp_pkey_ctx_set_params_strict(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto int evp_pkey_ctx_get_params_strict(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto const char * ossl_dh_gen_type_id2name(int id);

c_proto size_t ossl_dh_key2buf(const DH * dh, unsigned char * * pbuf, size_t size, int alloc);

c_proto OSSL_LIB_CTX * ossl_ec_key_get_libctx(const EC_KEY * eckey);

c_fwd struct translation_ctx_st;

c_fwd struct translation_st;

c_enum state {
  PKEY,
  PRE_CTRL_TO_PARAMS,
  POST_CTRL_TO_PARAMS,
  CLEANUP_CTRL_TO_PARAMS,
  PRE_CTRL_STR_TO_PARAMS,
  POST_CTRL_STR_TO_PARAMS,
  CLEANUP_CTRL_STR_TO_PARAMS,
  PRE_PARAMS_TO_CTRL,
  POST_PARAMS_TO_CTRL,
  CLEANUP_PARAMS_TO_CTRL
};

c_enum action { OSSL_ACTION_NONE = 0, OSSL_ACTION_GET = 1, OSSL_ACTION_SET = 2 };

c_typedef_fn int fixup_args_fn(enum state, const struct translation_st *, struct translation_ctx_st *);

c_typedef_fn int cleanup_args_fn(enum state, const struct translation_st *, struct translation_ctx_st *);

c_struct translation_ctx_st {
  EVP_PKEY_CTX * pctx;
  enum action action_type;
  int ctrl_cmd;
  const char * ctrl_str;
  int ishex;
  int p1;
  void * p2;
  size_t sz;
  OSSL_PARAM * params;
  void * orig_p2;
  char name_buf[50];
  void * allocated_buf;
  void * bufp;
  size_t buflen;
};

c_struct translation_st {
  enum action action_type;
  int keytype1;
  int keytype2;
  int optype;
  int ctrl_num;
  const char * ctrl_str;
  const char * ctrl_hexstr;
  const char * param_key;
  unsigned int param_data_type;
  fixup_args_fn * fixup_args;
};

c_fn static int default_check(enum state state, const struct translation_st * translation, const struct translation_ctx_st * ctx) {
  switch (state) {
  default:
    break;
  case PRE_CTRL_TO_PARAMS:
    if (!__builtin_expect(!!((translation != ((void *)0)) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 307, __func__), ERR_set_error)((6), (147), ((void *)0));
      return -2;
    }
  if (!__builtin_expect(!!((translation->param_key != 0) != 0), 1) || !__builtin_expect(!!((translation->param_data_type != 0) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 312, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  break;
  case PRE_CTRL_STR_TO_PARAMS:
    if (translation != ((void *)0)) {
      if (!__builtin_expect(!!((translation->action_type != OSSL_ACTION_GET) != 0), 1)) {
        (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 325, __func__), ERR_set_error)((6), (147), ((void *)0));
        return -2;
      }
      if (!__builtin_expect(!!((translation->param_key != ((void *)0)) != 0), 1) || !__builtin_expect(!!((translation->param_data_type != 0) != 0), 1)) {
        (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 330, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
    }
  break;
  case PRE_PARAMS_TO_CTRL:
  case POST_PARAMS_TO_CTRL:
    if (!__builtin_expect(!!((translation != ((void *)0)) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 338, __func__), ERR_set_error)((6), (147), ((void *)0));
      return -2;
    }
  if (!__builtin_expect(!!((translation->ctrl_num != 0) != 0), 1) || !__builtin_expect(!!((translation->param_data_type != 0) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 343, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  }
  return 1;
}

c_fn static int default_fixup_args(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  switch (state) {
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 408, __func__), ERR_set_error)(6, (257 | ((1 << 18L) | (2 << 18L))), "[action:%d, state:%d]", ctx->action_type, state);
  return 0;
  case PRE_CTRL_TO_PARAMS:
    if (ctx->action_type == OSSL_ACTION_NONE) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 425, __func__), ERR_set_error)(6, (268 | (2 << 18L)), "[action:%d, state:%d]", ctx->action_type, state);
      return 0;
    }
  if (translation->optype != 0) {
    if (((((ctx->pctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0) && ctx->pctx->op.sig.algctx == ((void *)0)) || ((((ctx->pctx)->operation & ((1 << 11))) != 0) && ctx->pctx->op.kex.algctx == ((void *)0)) || ((((ctx->pctx)->operation & ((1 << 9) | (1 << 10))) != 0) && ctx->pctx->op.ciph.algctx == ((void *)0)) || ((((ctx->pctx)->operation & ((1 << 12) | (1 << 13))) != 0) && ctx->pctx->op.encap.algctx == ((void *)0)) || ((((ctx->pctx)->operation & ((1 << 1) | (1 << 2))) != 0) && ctx->pctx->op.keymgmt.genctx == ((void *)0)) || ((((ctx->pctx)->operation & ((1 << 3))) != 0) && ctx->pctx->op.keymgmt.genctx == ((void *)0))) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 447, __func__), ERR_set_error)((6), (147), ((void *)0));
      return -2;
    }
  }
  switch (translation->param_data_type) {
  case 1:
    *ctx->params = OSSL_PARAM_construct_int(translation->param_key, &ctx->p1);
  break;
  case 2:
    if (ctx->p2 != ((void *)0)) {
      if (ctx->action_type == OSSL_ACTION_SET) {
        ctx->buflen = ((BN_num_bits(ctx->p2) + 7) / 8);
        if ((ctx->allocated_buf = CRYPTO_malloc(ctx->buflen, "crypto/evp/ctrl_params_translate.c", 474)) == ((void *)0))
          return 0;
        if (BN_bn2nativepad(ctx->p2, ctx->allocated_buf, (int)ctx->buflen) < 0) {
          CRYPTO_free(ctx->allocated_buf, "crypto/evp/ctrl_params_translate.c", 481);
          ctx->allocated_buf = ((void *)0);
          return 0;
        }
        *ctx->params = OSSL_PARAM_construct_BN(translation->param_key, ctx->allocated_buf, ctx->buflen);
      } else {
        (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 493, __func__), ERR_set_error)(6, (268 | (2 << 18L)), "[action:%d, state:%d] trying to get a BIGNUM via ctrl call", ctx->action_type, state);
        return 0;
      }
    } else {
      *ctx->params = OSSL_PARAM_construct_uint(translation->param_key, (unsigned int *)&ctx->p1);
    }
  break;
  case 4:
    *ctx->params = OSSL_PARAM_construct_utf8_string(translation->param_key, ctx->p2, (size_t)ctx->p1);
  break;
  case 6:
    *ctx->params = OSSL_PARAM_construct_utf8_ptr(translation->param_key, ctx->p2, (size_t)ctx->p1);
  break;
  case 5:
    *ctx->params = OSSL_PARAM_construct_octet_string(translation->param_key, ctx->p2, (size_t)ctx->p1);
  break;
  case 7:
    *ctx->params = OSSL_PARAM_construct_octet_ptr(translation->param_key, ctx->p2, (size_t)ctx->p1);
  break;
  }
  break;
  case POST_CTRL_TO_PARAMS:
    if (ctx->action_type == OSSL_ACTION_GET) {
      switch (translation->param_data_type) {
      case 4:
      case 6:
      case 5:
      case 7:
        ctx->p1 = (int)ctx->params[0].return_size;
      break;
      }
    }
  break;
  case PRE_CTRL_STR_TO_PARAMS:
    {
      const char * tmp_ctrl_str = ctx->ctrl_str;
      const char * orig_ctrl_str = ctx->ctrl_str;
      const char * orig_value = ctx->p2;
      const OSSL_PARAM * settable = ((void *)0);
      int exists = 0;
      if (ctx->action_type != OSSL_ACTION_SET) {
        (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 556, __func__), ERR_set_error)(6, 147, "[action:%d, state:%d] only setting allowed", ctx->action_type, state);
        return 0;
      }
      if (translation != ((void *)0)) {
        tmp_ctrl_str = ctx->ctrl_str = translation->param_key;
        if (ctx->ishex) {
          strcpy(ctx->name_buf, "hex");
          if (OPENSSL_strlcat(ctx->name_buf, tmp_ctrl_str, (sizeof((ctx->name_buf)))) <= 3) {
            (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 574, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            return -1;
          }
          tmp_ctrl_str = ctx->name_buf;
        }
      }
      settable = EVP_PKEY_CTX_settable_params(ctx->pctx);
      if (!OSSL_PARAM_allocate_from_text(ctx->params, settable, tmp_ctrl_str, ctx->p2, strlen(ctx->p2), &exists)) {
        if (!exists) {
          (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 587, __func__), ERR_set_error)(6, 147, "[action:%d, state:%d] name=%s, value=%s", ctx->action_type, state, orig_ctrl_str, orig_value);
          return -2;
        }
        return 0;
      }
      ctx->allocated_buf = ctx->params->data;
      ctx->buflen = ctx->params->data_size;
    }
  break;
  case POST_CTRL_STR_TO_PARAMS:
    break;
  case PKEY:
  case POST_PARAMS_TO_CTRL:
    ret = ctx->p1;
  case PRE_PARAMS_TO_CTRL:
    {
      if (state == PRE_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_SET) {
        switch (translation->param_data_type) {
        case 1:
          return OSSL_PARAM_get_int(ctx->params, &ctx->p1);
        case 2:
          if (ctx->p2 != ((void *)0)) {
            if (!OSSL_PARAM_get_BN(ctx->params, ctx->p2))
              return 0;
          } else {
            if (!OSSL_PARAM_get_uint(ctx->params, (unsigned int *)&ctx->p1))
              return 0;
          }
        return 1;
        case 4:
          return OSSL_PARAM_get_utf8_string(ctx->params, ctx->p2, ctx->sz);
        case 5:
          return OSSL_PARAM_get_octet_string(ctx->params, &ctx->p2, ctx->sz, (size_t *)&ctx->p1);
        case 7:
          return OSSL_PARAM_get_octet_ptr(ctx->params, ctx->p2, &ctx->sz);
        default:
          (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 650, __func__), ERR_set_error)(6, (268 | (2 << 18L)), "[action:%d, state:%d] unknown OSSL_PARAM data type %d", ctx->action_type, state, translation->param_data_type);
        return 0;
        }
      } else
        if ((state == POST_PARAMS_TO_CTRL || state == PKEY) && ctx->action_type == OSSL_ACTION_GET) {
          unsigned int param_data_type = translation->param_data_type;
          size_t size = (size_t)ctx->p1;
          if (state == PKEY)
            size = ctx->sz;
          if (param_data_type == 0) {
            if (!__builtin_expect(!!((translation->fixup_args != ((void *)0)) != 0), 1)) {
              (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 668, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
              return 0;
            }
            param_data_type = ctx->params->data_type;
          }
          switch (param_data_type) {
          case 1:
            return OSSL_PARAM_set_int(ctx->params, ctx->p1);
          case 2:
            if (ctx->p2 != ((void *)0)) {
              return OSSL_PARAM_set_BN(ctx->params, ctx->p2);
            } else {
              return OSSL_PARAM_set_uint(ctx->params, (unsigned int)ctx->p1);
            }
          return 0;
          case 4:
            return OSSL_PARAM_set_utf8_string(ctx->params, ctx->p2);
          case 5:
            return OSSL_PARAM_set_octet_string(ctx->params, ctx->p2, size);
          case 7:
            return OSSL_PARAM_set_octet_ptr(ctx->params, *(void * *)ctx->p2, size);
          default:
            (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 696, __func__), ERR_set_error)(6, (268 | (2 << 18L)), "[action:%d, state:%d] unsupported OSSL_PARAM data type %d", ctx->action_type, state, translation->param_data_type);
          return 0;
          }
        } else
          if (state == PRE_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_GET) {
            if (translation->param_data_type == 7)
              ctx->p2 = &ctx->bufp;
          }
    }
  break;
  }
  return ret;
}

c_fn static int cleanup_translation_ctx(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (ctx->allocated_buf != ((void *)0))
    CRYPTO_free(ctx->allocated_buf, "crypto/evp/ctrl_params_translate.c", 720);
  ctx->allocated_buf = ((void *)0);
  return 1;
}

c_fn static const char * get_cipher_name(void * cipher) {
  return EVP_CIPHER_get0_name(cipher);
}

c_fn static const char * get_md_name(void * md) {
  return EVP_MD_get0_name(md);
}

c_fn static const void * get_cipher_by_name(OSSL_LIB_CTX * libctx, const char * name) {
  return evp_get_cipherbyname_ex(libctx, name);
}

c_fn static const void * get_md_by_name(OSSL_LIB_CTX * libctx, const char * name) {
  return evp_get_digestbyname_ex(libctx, name);
}

c_fn static int fix_cipher_md(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx, const char * (*get_name)(void *), const void * (*get_algo_by_name)(OSSL_LIB_CTX *, const char *)) {
  int ret = 1;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (state == PRE_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_GET) {
    ctx->orig_p2 = ctx->p2;
    ctx->p2 = ctx->name_buf;
    ctx->p1 = (sizeof((ctx->name_buf)));
  } else
    if (state == PRE_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_SET) {
      ctx->p2 = (char *)(ctx->p2 == ((void *)0) ? OBJ_nid2sn(ctx->p1) : get_name(ctx->p2));
      ctx->p1 = (int)strlen(ctx->p2);
    } else
      if (state == POST_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_GET) {
        ctx->p2 = (ctx->p2 == ((void *)0) ? "" : (char *)get_name(ctx->p2));
        ctx->p1 = (int)strlen(ctx->p2);
      }
  if ((ret = default_fixup_args(state, translation, ctx)) <= 0)
    return ret;
  if (state == POST_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_GET) {
    *(void * *)ctx->orig_p2 = (void *)get_algo_by_name(ctx->pctx->libctx, ctx->p2);
    ctx->p1 = 1;
  } else
    if (state == PRE_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_SET) {
      ctx->p2 = (void *)get_algo_by_name(ctx->pctx->libctx, ctx->p2);
      ctx->p1 = 0;
    }
  return ret;
}

c_fn static int fix_cipher(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  return fix_cipher_md(state, translation, ctx, get_cipher_name, get_cipher_by_name);
}

c_fn static int fix_md(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  return fix_cipher_md(state, translation, ctx, get_md_name, get_md_by_name);
}

c_fn static int fix_distid_len(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  int ret = default_fixup_args(state, translation, ctx);
  if (ret > 0) {
    ret = 0;
    if ((state == POST_CTRL_TO_PARAMS || state == POST_CTRL_STR_TO_PARAMS) && ctx->action_type == OSSL_ACTION_GET) {
      *(size_t *)ctx->p2 = ctx->sz;
      ret = 1;
    }
  }
  return ret;
}

c_struct kdf_type_map_st {
  int kdf_type_num;
  const char * kdf_type_str;
};

c_fn static int fix_kdf_type(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx, const struct kdf_type_map_st * kdf_type_map) {
  int ret = 0;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (state == PRE_CTRL_TO_PARAMS) {
    if (!__builtin_expect(!!((ctx->action_type == OSSL_ACTION_NONE) != 0), 1))
      return 0;
    if (ctx->p1 == -2) {
      ctx->p2 = ctx->name_buf;
      ctx->p1 = (sizeof((ctx->name_buf)));
      ctx->action_type = OSSL_ACTION_GET;
    } else {
      ctx->action_type = OSSL_ACTION_SET;
    }
  }
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if ((state == PRE_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_SET) || (state == POST_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_GET)) {
    ret = -2;
    for (; kdf_type_map->kdf_type_str != ((void *)0); kdf_type_map++)
      if (ctx->p1 == kdf_type_map->kdf_type_num) {
        ctx->p2 = (char *)kdf_type_map->kdf_type_str;
        ret = 1;
        break;
      }
    if (ret <= 0)
      goto end;
    ctx->p1 = (int)strlen(ctx->p2);
  }
  if ((ret = default_fixup_args(state, translation, ctx)) <= 0)
    return ret;
  if ((state == POST_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_GET) || (state == PRE_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_SET)) {
    ctx->p1 = ret = -1;
    for (; kdf_type_map->kdf_type_str != ((void *)0); kdf_type_map++)
      if (OPENSSL_strcasecmp(ctx->p2, kdf_type_map->kdf_type_str) == 0) {
        ctx->p1 = kdf_type_map->kdf_type_num;
        ret = 1;
        break;
      }
    ctx->p2 = ((void *)0);
  } else
    if (state == PRE_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_GET) {
      ctx->p1 = -2;
    }
  end:
  return ret;
}

c_fn static int fix_dh_kdf_type(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  static const struct kdf_type_map_st kdf_type_map[3] = { { 1, "" }, { 2, "X942KDF-ASN1" }, { 0, ((void *)0) } };
  return fix_kdf_type(state, translation, ctx, kdf_type_map);
}

c_fn static int fix_ec_kdf_type(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  static const struct kdf_type_map_st kdf_type_map[3] = { { 1, "" }, { 2, "X963KDF" }, { 0, ((void *)0) } };
  return fix_kdf_type(state, translation, ctx, kdf_type_map);
}

c_fn static int fix_oid(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if ((state == PRE_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_SET) || (state == POST_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_GET)) {
    OBJ_obj2txt(ctx->name_buf, (sizeof((ctx->name_buf))), ctx->p2, 0);
    ctx->p2 = (char *)ctx->name_buf;
    ctx->p1 = 0;
  }
  if ((ret = default_fixup_args(state, translation, ctx)) <= 0)
    return ret;
  if ((state == PRE_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_SET) || (state == POST_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_GET)) {
    ctx->p2 = (ASN1_OBJECT *)OBJ_txt2obj(ctx->p2, 0);
  }
  return ret;
}

c_fn static int fix_dh_nid(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (ctx->action_type != OSSL_ACTION_SET)
    return 0;
  if (state == PRE_CTRL_TO_PARAMS) {
    if ((ctx->p2 = (char *)ossl_ffc_named_group_get_name(ossl_ffc_uid_to_dh_named_group(ctx->p1))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1014, __func__), ERR_set_error)((6), (222), ((void *)0));
      return 0;
    }
    ctx->p1 = 0;
  }
  return default_fixup_args(state, translation, ctx);
}

c_fn static int fix_dh_nid5114(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (ctx->action_type != OSSL_ACTION_SET)
    return 0;
  switch (state) {
  case PRE_CTRL_TO_PARAMS:
    if ((ctx->p2 = (char *)ossl_ffc_named_group_get_name(ossl_ffc_uid_to_dh_named_group(ctx->p1))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1040, __func__), ERR_set_error)((6), (222), ((void *)0));
      return 0;
    }
  ctx->p1 = 0;
  break;
  case PRE_CTRL_STR_TO_PARAMS:
    if (ctx->p2 == ((void *)0))
      return 0;
  {
    int uid;
    if (!ossl_strtoint(ctx->p2, ((void *)0), 10, &uid)) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1054, __func__), ERR_set_error)((6), (222), ((void *)0));
      return 0;
    }
    ctx->p2 = (char *)ossl_ffc_named_group_get_name(ossl_ffc_uid_to_dh_named_group(uid));
    if (ctx->p2 == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1060, __func__), ERR_set_error)((6), (222), ((void *)0));
      return 0;
    }
  }
  ctx->p1 = 0;
  break;
  default:
    break;
  }
  return default_fixup_args(state, translation, ctx);
}

c_fn static int fix_dh_paramgen_type(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (ctx->action_type != OSSL_ACTION_SET)
    return 0;
  if (state == PRE_CTRL_STR_TO_PARAMS) {
    int id;
    if (!ossl_strtoint(ctx->p2, ((void *)0), 10, &id)) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1093, __func__), ERR_set_error)((6), (222), ((void *)0));
      return 0;
    }
    ctx->p2 = (char *)ossl_dh_gen_type_id2name(id);
    if (ctx->p2 == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1098, __func__), ERR_set_error)((6), (222), ((void *)0));
      return 0;
    }
    ctx->p1 = (int)strlen(ctx->p2);
  }
  return default_fixup_args(state, translation, ctx);
}

c_fn static int fix_ec_param_enc(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (ctx->action_type != OSSL_ACTION_SET)
    return 0;
  if (state == PRE_CTRL_TO_PARAMS) {
    switch (ctx->p1) {
    case 0:
      ctx->p2 = "explicit";
    break;
    case 1:
      ctx->p2 = "named_curve";
    break;
    default:
      ret = -2;
    goto end;
    }
    ctx->p1 = 0;
  }
  if ((ret = default_fixup_args(state, translation, ctx)) <= 0)
    return ret;
  if (state == PRE_PARAMS_TO_CTRL) {
    if (strcmp(ctx->p2, "explicit") == 0)
      ctx->p1 = 0;
    else
      if (strcmp(ctx->p2, "named_curve") == 0)
        ctx->p1 = 1;
      else
        ctx->p1 = ret = -2;
    ctx->p2 = ((void *)0);
  }
  end:
  if (ret == -2)
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1151, __func__), ERR_set_error)((6), (147), ((void *)0));
  return ret;
}

c_fn static int fix_ec_paramgen_curve_nid(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  char * p2 = ((void *)0);
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (ctx->action_type != OSSL_ACTION_SET)
    return 0;
  if (state == PRE_CTRL_TO_PARAMS) {
    ctx->p2 = (char *)OBJ_nid2sn(ctx->p1);
    ctx->p1 = 0;
  } else
    if (state == PRE_PARAMS_TO_CTRL) {
      p2 = ctx->name_buf;
      ctx->p2 = &p2;
      ctx->sz = (sizeof((ctx->name_buf)));
    }
  if ((ret = default_fixup_args(state, translation, ctx)) <= 0)
    return ret;
  if (state == PRE_PARAMS_TO_CTRL) {
    ctx->p1 = OBJ_sn2nid(p2);
    ctx->p2 = ((void *)0);
  }
  return ret;
}

c_fn static int fix_ecdh_cofactor(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  int ret = 0;
  if (state == PRE_CTRL_TO_PARAMS) {
    if (!__builtin_expect(!!((ctx->action_type == OSSL_ACTION_NONE) != 0), 1))
      return 0;
    if (ctx->p1 == -2)
      ctx->action_type = OSSL_ACTION_GET;
    else
      ctx->action_type = OSSL_ACTION_SET;
  } else
    if (state == PRE_CTRL_STR_TO_PARAMS) {
      ctx->action_type = OSSL_ACTION_SET;
    } else
      if (state == PRE_PARAMS_TO_CTRL) {
        if (!__builtin_expect(!!((ctx->action_type != OSSL_ACTION_NONE) != 0), 1))
          return 0;
      } else
        if (state == POST_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_NONE) {
          ctx->action_type = OSSL_ACTION_GET;
        }
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (state == PRE_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_SET) {
    if (ctx->p1 < -1 || ctx->p1 > 1) {
      return -2;
    }
  }
  if ((ret = default_fixup_args(state, translation, ctx)) <= 0)
    return ret;
  if (state == POST_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_GET) {
    if (ctx->p1 < 0 || ctx->p1 > 1) {
      ctx->p1 = ret = -1;
    }
  } else
    if (state == PRE_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_GET) {
      ctx->p1 = -2;
    } else
      if (state == POST_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_GET) {
        ctx->p1 = ret;
      }
  return ret;
}

c_fn static int fix_rsa_padding_mode(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  static const OSSL_ITEM str_value_map[7] = { { 1, "pkcs1" }, { 3, "none" }, { 4, "oaep" }, { 4, "oeap" }, { 5, "x931" }, { 6, "pss" }, { 7, ((void *)0) } };
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (state == PRE_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_GET) {
    ctx->orig_p2 = ctx->p2;
    ctx->p2 = ctx->name_buf;
    ctx->p1 = (sizeof((ctx->name_buf)));
  } else
    if (state == PRE_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_SET) {
      ctx->params[0] = OSSL_PARAM_construct_int(translation->param_key, &ctx->p1);
      return 1;
    } else
      if (state == POST_PARAMS_TO_CTRL && ctx->action_type == OSSL_ACTION_GET) {
        size_t i;
        switch (ctx->params->data_type) {
        case 1:
          return OSSL_PARAM_get_int(ctx->params, &ctx->p1);
        case 2:
          return OSSL_PARAM_get_uint(ctx->params, (unsigned int *)&ctx->p1);
        default:
          break;
        }
        for (i = 0; i < ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0])))); i++) {
          if (ctx->p1 == (int)str_value_map[i].id)
            break;
        }
        if (i == ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0]))))) {
          (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1344, __func__), ERR_set_error)(4, 118, "[action:%d, state:%d] padding number %d", ctx->action_type, state, ctx->p1);
          return -2;
        }
        if (str_value_map[i].ptr == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1354, __func__), ERR_set_error)((6), (147), ((void *)0));
          return -2;
        }
        ctx->p2 = str_value_map[i].ptr;
        ctx->p1 = (int)strlen(ctx->p2);
      }
  if ((ret = default_fixup_args(state, translation, ctx)) <= 0)
    return ret;
  if ((ctx->action_type == OSSL_ACTION_SET && state == PRE_PARAMS_TO_CTRL) || (ctx->action_type == OSSL_ACTION_GET && state == POST_CTRL_TO_PARAMS)) {
    size_t i;
    for (i = 0; i < ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0])))); i++) {
      if (strcmp(ctx->p2, str_value_map[i].ptr) == 0)
        break;
    }
    if (i == ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0]))))) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1374, __func__), ERR_set_error)(4, 118, "[action:%d, state:%d] padding name %s", ctx->action_type, state, (const char *)ctx->p2);
      ctx->p1 = ret = -2;
    } else
      if (state == POST_CTRL_TO_PARAMS) {
        *(int *)ctx->orig_p2 = str_value_map[i].id;
      } else {
        ctx->p1 = str_value_map[i].id;
      }
    ctx->p2 = ((void *)0);
  }
  return ret;
}

c_fn static int fix_rsa_pss_saltlen(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  static const OSSL_ITEM str_value_map[3] = { { (unsigned int)-1, "digest" }, { (unsigned int)-3, "max" }, { (unsigned int)-2, "auto" } };
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if (state == PRE_CTRL_TO_PARAMS && ctx->action_type == OSSL_ACTION_GET) {
    ctx->orig_p2 = ctx->p2;
    ctx->p2 = ctx->name_buf;
    ctx->p1 = (sizeof((ctx->name_buf)));
  } else
    if ((ctx->action_type == OSSL_ACTION_SET && state == PRE_CTRL_TO_PARAMS) || (ctx->action_type == OSSL_ACTION_GET && state == POST_PARAMS_TO_CTRL)) {
      size_t i;
      for (i = 0; i < ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0])))); i++) {
        if (ctx->p1 == (int)str_value_map[i].id)
          break;
      }
      if (i == ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0]))))) {
        snprintf(ctx->name_buf, (sizeof((ctx->name_buf))), "%d", ctx->p1);
      } else {
        strncpy(ctx->name_buf, str_value_map[i].ptr, (sizeof((ctx->name_buf))) - 1);
        ctx->name_buf[(sizeof((ctx->name_buf))) - 1] = '\x00';
      }
      ctx->p2 = ctx->name_buf;
      ctx->p1 = (int)strlen(ctx->p2);
    }
  if ((ret = default_fixup_args(state, translation, ctx)) <= 0)
    return ret;
  if ((ctx->action_type == OSSL_ACTION_SET && state == PRE_PARAMS_TO_CTRL) || (ctx->action_type == OSSL_ACTION_GET && state == POST_CTRL_TO_PARAMS)) {
    size_t i;
    int val;
    for (i = 0; i < ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0])))); i++) {
      if (strcmp(ctx->p2, str_value_map[i].ptr) == 0)
        break;
    }
    if (i == ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0]))))) {
      if (!ossl_strtoint(ctx->p2, ((void *)0), 10, &val)) {
        (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1455, __func__), ERR_set_error)((6), (222), ((void *)0));
        return 0;
      }
    } else {
      val = (int)str_value_map[i].id;
    }
    if (state == POST_CTRL_TO_PARAMS) {
      *(int *)ctx->orig_p2 = val;
    } else {
      ctx->p1 = val;
    }
    ctx->p2 = ((void *)0);
  }
  return ret;
}

c_fn static int fix_hkdf_mode(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  static const OSSL_ITEM str_value_map[3] = { { 0, "EXTRACT_AND_EXPAND" }, { 1, "EXTRACT_ONLY" }, { 2, "EXPAND_ONLY" } };
  int ret;
  if ((ret = default_check(state, translation, ctx)) <= 0)
    return ret;
  if ((ctx->action_type == OSSL_ACTION_SET && state == PRE_CTRL_TO_PARAMS) || (ctx->action_type == OSSL_ACTION_GET && state == POST_PARAMS_TO_CTRL)) {
    size_t i;
    for (i = 0; i < ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0])))); i++) {
      if (ctx->p1 == (int)str_value_map[i].id)
        break;
    }
    if (i == ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0])))))
      return 0;
    ctx->p2 = str_value_map[i].ptr;
    ctx->p1 = (int)strlen(ctx->p2);
  }
  if ((ret = default_fixup_args(state, translation, ctx)) <= 0)
    return ret;
  if ((ctx->action_type == OSSL_ACTION_SET && state == PRE_PARAMS_TO_CTRL) || (ctx->action_type == OSSL_ACTION_GET && state == POST_CTRL_TO_PARAMS)) {
    size_t i;
    for (i = 0; i < ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0])))); i++) {
      if (strcmp(ctx->p2, str_value_map[i].ptr) == 0)
        break;
    }
    if (i == ((sizeof((str_value_map))) / (sizeof(((str_value_map)[0])))))
      return 0;
    if (state == POST_CTRL_TO_PARAMS)
      ret = str_value_map[i].id;
    else
      ctx->p1 = str_value_map[i].id;
    ctx->p2 = ((void *)0);
  }
  return 1;
}

c_fn static int get_payload_group_name(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  EVP_PKEY * pkey = ctx->p2;
  ctx->p2 = ((void *)0);
  switch (EVP_PKEY_get_base_id(pkey)) {
  case 28:
    {
      const DH * dh = EVP_PKEY_get0_DH(pkey);
      int uid = DH_get_nid(dh);
      if (uid != 0) {
        const DH_NAMED_GROUP * dh_group = ossl_ffc_uid_to_dh_named_group(uid);
        ctx->p2 = (char *)ossl_ffc_named_group_get_name(dh_group);
      }
    }
  break;
  case 408:
    {
      const EC_GROUP * grp = EC_KEY_get0_group(EVP_PKEY_get0_EC_KEY(pkey));
      int nid = 0;
      if (grp != ((void *)0))
        nid = EC_GROUP_get_curve_name(grp);
      if (nid != 0)
        ctx->p2 = (char *)OSSL_EC_curve_nid2name(nid);
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1570, __func__), ERR_set_error)((6), (224), ((void *)0));
  return 0;
  }
  if (ctx->p2 == ((void *)0))
    return 1;
  ctx->p1 = (int)strlen(ctx->p2);
  return default_fixup_args(state, translation, ctx);
}

c_fn static int get_payload_private_key(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  EVP_PKEY * pkey = ctx->p2;
  ctx->p2 = ((void *)0);
  if (ctx->params->data_type != 2)
    return 0;
  switch (EVP_PKEY_get_base_id(pkey)) {
  case 28:
    {
      const DH * dh = EVP_PKEY_get0_DH(pkey);
      ctx->p2 = (BIGNUM *)DH_get0_priv_key(dh);
    }
  break;
  case 408:
    {
      const EC_KEY * ec = EVP_PKEY_get0_EC_KEY(pkey);
      ctx->p2 = (BIGNUM *)EC_KEY_get0_private_key(ec);
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1611, __func__), ERR_set_error)((6), (224), ((void *)0));
  return 0;
  }
  return default_fixup_args(state, translation, ctx);
}

c_fn static int get_payload_public_key(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  EVP_PKEY * pkey = ctx->p2;
  unsigned char * buf = ((void *)0);
  int ret;
  ctx->p2 = ((void *)0);
  switch (EVP_PKEY_get_base_id(pkey)) {
  case 920:
  case 28:
    switch (ctx->params->data_type) {
    case 5:
      ctx->sz = ossl_dh_key2buf(EVP_PKEY_get0_DH(pkey), &buf, 0, 1);
    ctx->p2 = buf;
    break;
    case 2:
      ctx->p2 = (void *)DH_get0_pub_key(EVP_PKEY_get0_DH(pkey));
    break;
    default:
      return 0;
    }
  break;
  case 116:
    if (ctx->params->data_type == 2) {
      ctx->p2 = (void *)DSA_get0_pub_key(EVP_PKEY_get0_DSA(pkey));
      break;
    }
  return 0;
  case 408:
    if (ctx->params->data_type == 5) {
      const EC_KEY * eckey = EVP_PKEY_get0_EC_KEY(pkey);
      BN_CTX * bnctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(eckey));
      const EC_GROUP * ecg = EC_KEY_get0_group(eckey);
      const EC_POINT * point = EC_KEY_get0_public_key(eckey);
      if (bnctx == ((void *)0))
        return 0;
      ctx->sz = EC_POINT_point2buf(ecg, point, POINT_CONVERSION_COMPRESSED, &buf, bnctx);
      ctx->p2 = buf;
      BN_CTX_free(bnctx);
      break;
    }
  return 0;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1672, __func__), ERR_set_error)((6), (224), ((void *)0));
  return 0;
  }
  ret = default_fixup_args(state, translation, ctx);
  CRYPTO_free(buf, "crypto/evp/ctrl_params_translate.c", 1677);
  return ret;
}

c_fn static int get_payload_public_key_ec(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  EVP_PKEY * pkey = ctx->p2;
  const EC_KEY * eckey = EVP_PKEY_get0_EC_KEY(pkey);
  BN_CTX * bnctx;
  const EC_POINT * point;
  const EC_GROUP * ecg;
  BIGNUM * x = ((void *)0);
  BIGNUM * y = ((void *)0);
  int ret = 0;
  ctx->p2 = ((void *)0);
  if (eckey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1698, __func__), ERR_set_error)((6), (224), ((void *)0));
    return 0;
  }
  bnctx = BN_CTX_new_ex(ossl_ec_key_get_libctx(eckey));
  if (bnctx == ((void *)0))
    return 0;
  point = EC_KEY_get0_public_key(eckey);
  ecg = EC_KEY_get0_group(eckey);
  if (ctx->params->data_type != 2)
    goto out;
  x = BN_CTX_get(bnctx);
  y = BN_CTX_get(bnctx);
  if (y == ((void *)0))
    goto out;
  if (!EC_POINT_get_affine_coordinates(ecg, point, x, y, bnctx))
    goto out;
  if (strncmp(ctx->params->key, "qx", 2) == 0)
    ctx->p2 = x;
  else
    if (strncmp(ctx->params->key, "qy", 2) == 0)
      ctx->p2 = y;
    else
      goto out;
  ret = default_fixup_args(state, translation, ctx);
  out:
  BN_CTX_free(bnctx);
  return ret;
}

c_fn static int get_payload_bn(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx, const BIGNUM * bn) {
  if (bn == ((void *)0))
    return 0;
  if (ctx->params->data_type != 2)
    return 0;
  ctx->p2 = (BIGNUM *)bn;
  return default_fixup_args(state, translation, ctx);
}

c_fn static int get_dh_dsa_payload_p(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  const BIGNUM * bn = ((void *)0);
  EVP_PKEY * pkey = ctx->p2;
  switch (EVP_PKEY_get_base_id(pkey)) {
  case 28:
    bn = DH_get0_p(EVP_PKEY_get0_DH(pkey));
  break;
  case 116:
    bn = DSA_get0_p(EVP_PKEY_get0_DSA(pkey));
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1771, __func__), ERR_set_error)((6), (224), ((void *)0));
  }
  return get_payload_bn(state, translation, ctx, bn);
}

c_fn static int get_dh_dsa_payload_q(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  const BIGNUM * bn = ((void *)0);
  switch (EVP_PKEY_get_base_id(ctx->p2)) {
  case 28:
    bn = DH_get0_q(EVP_PKEY_get0_DH(ctx->p2));
  break;
  case 116:
    bn = DSA_get0_q(EVP_PKEY_get0_DSA(ctx->p2));
  break;
  }
  return get_payload_bn(state, translation, ctx, bn);
}

c_fn static int get_dh_dsa_payload_g(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  const BIGNUM * bn = ((void *)0);
  switch (EVP_PKEY_get_base_id(ctx->p2)) {
  case 28:
    bn = DH_get0_g(EVP_PKEY_get0_DH(ctx->p2));
  break;
  case 116:
    bn = DSA_get0_g(EVP_PKEY_get0_DSA(ctx->p2));
  break;
  }
  return get_payload_bn(state, translation, ctx, bn);
}

c_fn static int get_payload_int(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx, const int val) {
  if (ctx->params->data_type != 1)
    return 0;
  ctx->p1 = val;
  ctx->p2 = ((void *)0);
  return default_fixup_args(state, translation, ctx);
}

c_fn static int get_ec_decoded_from_explicit_params(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  int val = 0;
  EVP_PKEY * pkey = ctx->p2;
  switch (EVP_PKEY_get_base_id(pkey)) {
  case 408:
    val = EC_KEY_decoded_from_explicit_params(EVP_PKEY_get0_EC_KEY(pkey));
  if (val < 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1846, __func__), ERR_set_error)((6), (163), ((void *)0));
    return 0;
  }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1852, __func__), ERR_set_error)((6), (224), ((void *)0));
  return 0;
  }
  return get_payload_int(state, translation, ctx, val);
}

c_fn static int get_ec_field_degree(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  const EC_KEY * key;
  const EC_GROUP * group;
  EVP_PKEY * pkey = ctx->p2;
  int val = 0;
  switch (EVP_PKEY_get_base_id(pkey)) {
  case 408:
    if ((key = EVP_PKEY_get0_EC_KEY(pkey)) == ((void *)0) || (group = EC_KEY_get0_group(key)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1875, __func__), ERR_set_error)((6), (163), ((void *)0));
      return 0;
    }
  val = EC_GROUP_get_degree(group);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 1882, __func__), ERR_set_error)((6), (224), ((void *)0));
  return 0;
  }
  return get_payload_int(state, translation, ctx, val);
}

c_fn static int get_rsa_payload_n(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  const BIGNUM * bn = ((void *)0);
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  bn = RSA_get0_n(EVP_PKEY_get0_RSA(ctx->p2));
  return get_payload_bn(state, translation, ctx, bn);
}

c_fn static int get_rsa_payload_e(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  const BIGNUM * bn = ((void *)0);
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  bn = RSA_get0_e(EVP_PKEY_get0_RSA(ctx->p2));
  return get_payload_bn(state, translation, ctx, bn);
}

c_fn static int get_rsa_payload_d(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  const BIGNUM * bn = ((void *)0);
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  bn = RSA_get0_d(EVP_PKEY_get0_RSA(ctx->p2));
  return get_payload_bn(state, translation, ctx, bn);
}

c_fn static int get_rsa_payload_factor(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx, size_t factornum) {
  const RSA * r = EVP_PKEY_get0_RSA(ctx->p2);
  const BIGNUM * bn = ((void *)0);
  switch (factornum) {
  case 0:
    bn = RSA_get0_p(r);
  break;
  case 1:
    bn = RSA_get0_q(r);
  break;
  default:
    {
      size_t pnum = RSA_get_multi_prime_extra_count(r);
      const BIGNUM * factors[10];
      if (factornum - 2 < pnum && RSA_get0_multi_prime_factors(r, factors))
        bn = factors[factornum - 2];
    }
  break;
  }
  return get_payload_bn(state, translation, ctx, bn);
}

c_fn static int get_rsa_payload_exponent(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx, size_t exponentnum) {
  const RSA * r = EVP_PKEY_get0_RSA(ctx->p2);
  const BIGNUM * bn = ((void *)0);
  switch (exponentnum) {
  case 0:
    bn = RSA_get0_dmp1(r);
  break;
  case 1:
    bn = RSA_get0_dmq1(r);
  break;
  default:
    {
      size_t pnum = RSA_get_multi_prime_extra_count(r);
      const BIGNUM * exps[10];
      const BIGNUM * coeffs[10];
      if (exponentnum - 2 < pnum && RSA_get0_multi_prime_crt_params(r, exps, coeffs))
        bn = exps[exponentnum - 2];
    }
  break;
  }
  return get_payload_bn(state, translation, ctx, bn);
}

c_fn static int get_rsa_payload_coefficient(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx, size_t coefficientnum) {
  const RSA * r = EVP_PKEY_get0_RSA(ctx->p2);
  const BIGNUM * bn = ((void *)0);
  switch (coefficientnum) {
  case 0:
    bn = RSA_get0_iqmp(r);
  break;
  default:
    {
      size_t pnum = RSA_get_multi_prime_extra_count(r);
      const BIGNUM * exps[10];
      const BIGNUM * coeffs[10];
      if (coefficientnum - 1 < pnum && RSA_get0_multi_prime_crt_params(r, exps, coeffs))
        bn = coeffs[coefficientnum - 1];
    }
  break;
  }
  return get_payload_bn(state, translation, ctx, bn);
}

c_fn static int get_rsa_payload_f1(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 1 - 1);
}

c_fn static int get_rsa_payload_f2(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 2 - 1);
}

c_fn static int get_rsa_payload_f3(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 3 - 1);
}

c_fn static int get_rsa_payload_f4(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 4 - 1);
}

c_fn static int get_rsa_payload_f5(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 5 - 1);
}

c_fn static int get_rsa_payload_f6(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 6 - 1);
}

c_fn static int get_rsa_payload_f7(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 7 - 1);
}

c_fn static int get_rsa_payload_f8(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 8 - 1);
}

c_fn static int get_rsa_payload_f9(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 9 - 1);
}

c_fn static int get_rsa_payload_f10(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_factor(state, translation, ctx, 10 - 1);
}

c_fn static int get_rsa_payload_e1(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 1 - 1);
}

c_fn static int get_rsa_payload_e2(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 2 - 1);
}

c_fn static int get_rsa_payload_e3(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 3 - 1);
}

c_fn static int get_rsa_payload_e4(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 4 - 1);
}

c_fn static int get_rsa_payload_e5(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 5 - 1);
}

c_fn static int get_rsa_payload_e6(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 6 - 1);
}

c_fn static int get_rsa_payload_e7(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 7 - 1);
}

c_fn static int get_rsa_payload_e8(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 8 - 1);
}

c_fn static int get_rsa_payload_e9(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 9 - 1);
}

c_fn static int get_rsa_payload_e10(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_exponent(state, translation, ctx, 10 - 1);
}

c_fn static int get_rsa_payload_c1(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_coefficient(state, translation, ctx, 1 - 1);
}

c_fn static int get_rsa_payload_c2(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_coefficient(state, translation, ctx, 2 - 1);
}

c_fn static int get_rsa_payload_c3(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_coefficient(state, translation, ctx, 3 - 1);
}

c_fn static int get_rsa_payload_c4(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_coefficient(state, translation, ctx, 4 - 1);
}

c_fn static int get_rsa_payload_c5(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_coefficient(state, translation, ctx, 5 - 1);
}

c_fn static int get_rsa_payload_c6(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_coefficient(state, translation, ctx, 6 - 1);
}

c_fn static int get_rsa_payload_c7(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_coefficient(state, translation, ctx, 7 - 1);
}

c_fn static int get_rsa_payload_c8(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_coefficient(state, translation, ctx, 8 - 1);
}

c_fn static int get_rsa_payload_c9(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  if (EVP_PKEY_get_base_id(ctx->p2) != 6 && EVP_PKEY_get_base_id(ctx->p2) != 912)
    return 0;
  return get_rsa_payload_coefficient(state, translation, ctx, 9 - 1);
}

c_fn static int fix_group_ecx(enum state state, const struct translation_st * translation, struct translation_ctx_st * ctx) {
  const char * value = ((void *)0);
  switch (state) {
  case PRE_PARAMS_TO_CTRL:
    if (!(((ctx->pctx)->operation & ((1 << 1) | (1 << 2))) != 0))
      return 0;
  ctx->action_type = OSSL_ACTION_NONE;
  return 1;
  case POST_PARAMS_TO_CTRL:
    if (OSSL_PARAM_get_utf8_string_ptr(ctx->params, &value) == 0 || OPENSSL_strcasecmp(ctx->pctx->keytype, value) != 0) {
      (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 2094, __func__), ERR_set_error)((6), ((262 | (2 << 18L))), ((void *)0));
      ctx->p1 = 0;
      return 0;
    }
  ctx->p1 = 1;
  return 1;
  default:
    return 0;
  }
}

c_global static const struct translation_st evp_pkey_ctx_translations[86] = {
  {
    OSSL_ACTION_SET, -1, -1, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), 15, "distid", "hexdistid", "distid",
    5, ((void *)0)
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 16, "distid", "hexdistid", "distid",
    7, ((void *)0)
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 17, ((void *)0), ((void *)0), "distid",
    7, fix_distid_len
  }, {
    OSSL_ACTION_NONE, 920, 0, (1 << 11), (4096 + 6), ((void *)0), ((void *)0), "kdf-type",
    4, fix_dh_kdf_type
  }, {
    OSSL_ACTION_SET, 920, 0, (1 << 11), (4096 + 7), ((void *)0), ((void *)0), "kdf-digest",
    4, fix_md
  }, {
    OSSL_ACTION_GET, 920, 0, (1 << 11), (4096 + 8), ((void *)0), ((void *)0), "kdf-digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, 920, 0, (1 << 11), (4096 + 9), ((void *)0), ((void *)0), "kdf-outlen",
    2, ((void *)0)
  }, {
    OSSL_ACTION_GET, 920, 0, (1 << 11), (4096 + 10), ((void *)0), ((void *)0), "kdf-outlen",
    2, ((void *)0)
  },
  {
    OSSL_ACTION_SET, 920, 0, (1 << 11), (4096 + 11), ((void *)0), ((void *)0), "kdf-ukm",
    5, ((void *)0)
  }, {
    OSSL_ACTION_GET, 920, 0, (1 << 11), (4096 + 12), ((void *)0), ((void *)0), "kdf-ukm",
    7, ((void *)0)
  }, {
    OSSL_ACTION_SET, 920, 0, (1 << 11), (4096 + 13), ((void *)0), ((void *)0), "cekalg",
    4, fix_oid
  }, {
    OSSL_ACTION_GET, 920, 0, (1 << 11), (4096 + 14), ((void *)0), ((void *)0), "cekalg",
    4, fix_oid
  }, {
    OSSL_ACTION_SET, 920, 0, (1 << 1), (4096 + 5), "dh_paramgen_type", ((void *)0), "type",
    4, fix_dh_paramgen_type
  }, {
    OSSL_ACTION_SET, 920, 0, (1 << 1), (4096 + 1), "dh_paramgen_prime_len", ((void *)0), "pbits",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 920, 0, (1 << 1) | (1 << 2), (4096 + 15), "dh_param", ((void *)0), "group",
    4, ((void *)0)
  }, {
    OSSL_ACTION_SET, 920, 0, (1 << 1) | (1 << 2), (4096 + 3), "dh_rfc5114", ((void *)0), "group",
    4, fix_dh_nid5114
  },
  {
    OSSL_ACTION_SET, 28, 0, (1 << 1), (4096 + 5), "dh_paramgen_type", ((void *)0), "type",
    4, fix_dh_paramgen_type
  }, {
    OSSL_ACTION_SET, 28, 0, (1 << 1), (4096 + 1), "dh_paramgen_prime_len", ((void *)0), "pbits",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 28, 0, (1 << 1) | (1 << 2), (4096 + 15), "dh_param", ((void *)0), "group",
    4, fix_dh_nid
  }, {
    OSSL_ACTION_SET, 28, 0, (1 << 1) | (1 << 2), (4096 + 3), "dh_rfc5114", ((void *)0), "group",
    4, fix_dh_nid5114
  }, {
    OSSL_ACTION_SET, 28, 0, (1 << 1), (4096 + 2), "dh_paramgen_generator", ((void *)0), "safeprime-generator",
    1, ((void *)0)
  }, {
    OSSL_ACTION_SET, 920, 0, (1 << 1), (4096 + 4), "dh_paramgen_subprime_len", ((void *)0), "qbits",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 28, 0, (1 << 11), (4096 + 16), "dh_pad", ((void *)0), "pad",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 116, 0, (1 << 1), (4096 + 1), "dsa_paramgen_bits", ((void *)0), "pbits",
    2, ((void *)0)
  },
  {
    OSSL_ACTION_SET, 116, 0, (1 << 1), (4096 + 2), "dsa_paramgen_q_bits", ((void *)0), "qbits",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 116, 0, (1 << 1), (4096 + 3), "dsa_paramgen_md", ((void *)0), "digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, 408, 0, (1 << 1) | (1 << 2), (4096 + 2), "ec_param_enc", ((void *)0), "encoding",
    4, fix_ec_param_enc
  }, {
    OSSL_ACTION_SET, 408, 0, (1 << 1) | (1 << 2), (4096 + 1), "ec_paramgen_curve", ((void *)0), "group",
    4, fix_ec_paramgen_curve_nid
  }, {
    OSSL_ACTION_NONE, 408, 0, (1 << 11), (4096 + 3), "ecdh_cofactor_mode", ((void *)0), "ecdh-cofactor-mode",
    1, fix_ecdh_cofactor
  }, {
    OSSL_ACTION_NONE, 408, 0, (1 << 11), (4096 + 4), ((void *)0), ((void *)0), "kdf-type",
    4, fix_ec_kdf_type
  }, {
    OSSL_ACTION_SET, 408, 0, (1 << 11), (4096 + 5), "ecdh_kdf_md", ((void *)0), "kdf-digest",
    4, fix_md
  }, {
    OSSL_ACTION_GET, 408, 0, (1 << 11), (4096 + 6), ((void *)0), ((void *)0), "kdf-digest",
    4, fix_md
  },
  {
    OSSL_ACTION_SET, 408, 0, (1 << 11), (4096 + 7), ((void *)0), ((void *)0), "kdf-outlen",
    2, ((void *)0)
  }, {
    OSSL_ACTION_GET, 408, 0, (1 << 11), (4096 + 8), ((void *)0), ((void *)0), "kdf-outlen",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 408, 0, (1 << 11), (4096 + 9), ((void *)0), ((void *)0), "kdf-ukm",
    5, ((void *)0)
  }, {
    OSSL_ACTION_GET, 408, 0, (1 << 11), (4096 + 10), ((void *)0), ((void *)0), "kdf-ukm",
    7, ((void *)0)
  }, {
    OSSL_ACTION_SET, 1172, 0, (1 << 1) | (1 << 2), (4096 + 2), "ec_param_enc", ((void *)0), "encoding",
    4, fix_ec_param_enc
  }, {
    OSSL_ACTION_SET, 1172, 0, (1 << 1) | (1 << 2), (4096 + 1), "ec_paramgen_curve", ((void *)0), "group",
    4, fix_ec_paramgen_curve_nid
  }, {
    OSSL_ACTION_NONE, 1172, 0, (1 << 11), (4096 + 3), "ecdh_cofactor_mode", ((void *)0), "ecdh-cofactor-mode",
    1, fix_ecdh_cofactor
  }, {
    OSSL_ACTION_NONE, 1172, 0, (1 << 11), (4096 + 4), ((void *)0), ((void *)0), "kdf-type",
    4, fix_ec_kdf_type
  },
  {
    OSSL_ACTION_SET, 1172, 0, (1 << 11), (4096 + 5), "ecdh_kdf_md", ((void *)0), "kdf-digest",
    4, fix_md
  }, {
    OSSL_ACTION_GET, 1172, 0, (1 << 11), (4096 + 6), ((void *)0), ((void *)0), "kdf-digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, 1172, 0, (1 << 11), (4096 + 7), ((void *)0), ((void *)0), "kdf-outlen",
    2, ((void *)0)
  }, {
    OSSL_ACTION_GET, 1172, 0, (1 << 11), (4096 + 8), ((void *)0), ((void *)0), "kdf-outlen",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 1172, 0, (1 << 11), (4096 + 9), ((void *)0), ((void *)0), "kdf-ukm",
    5, ((void *)0)
  }, {
    OSSL_ACTION_GET, 1172, 0, (1 << 11), (4096 + 10), ((void *)0), ((void *)0), "kdf-ukm",
    7, ((void *)0)
  }, {
    OSSL_ACTION_SET, 6, 912, ((1 << 9) | (1 << 10)) | ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), (4096 + 1), "rsa_padding_mode", ((void *)0), "pad-mode",
    4, fix_rsa_padding_mode
  }, {
    OSSL_ACTION_GET, 6, 912, ((1 << 9) | (1 << 10)) | ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), (4096 + 6), ((void *)0), ((void *)0), "pad-mode",
    4, fix_rsa_padding_mode
  },
  {
    OSSL_ACTION_SET, 6, 912, ((1 << 9) | (1 << 10)) | ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), (4096 + 5), "rsa_mgf1_md", ((void *)0), "mgf1-digest",
    4, fix_md
  }, {
    OSSL_ACTION_GET, 6, 912, ((1 << 9) | (1 << 10)) | ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), (4096 + 8), ((void *)0), ((void *)0), "mgf1-digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, 6, 912, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), (4096 + 2), "rsa_pss_saltlen", ((void *)0), "saltlen",
    4, fix_rsa_pss_saltlen
  }, {
    OSSL_ACTION_GET, 6, 912, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), (4096 + 7), ((void *)0), ((void *)0), "saltlen",
    4, fix_rsa_pss_saltlen
  }, {
    OSSL_ACTION_SET, 6, 0, ((1 << 9) | (1 << 10)), (4096 + 9), "rsa_oaep_md", ((void *)0), "digest",
    4, fix_md
  }, {
    OSSL_ACTION_GET, 6, 0, ((1 << 9) | (1 << 10)), (4096 + 11), ((void *)0), ((void *)0), "digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, 6, 0, ((1 << 9) | (1 << 10)), (4096 + 10), ((void *)0), "rsa_oaep_label", "oaep-label",
    5, ((void *)0)
  }, {
    OSSL_ACTION_GET, 6, 0, ((1 << 9) | (1 << 10)), (4096 + 12), ((void *)0), ((void *)0), "oaep-label",
    7, ((void *)0)
  },
  {
    OSSL_ACTION_SET, 6, 0, ((1 << 9) | (1 << 10)), (4096 + 14), ((void *)0), "rsa_pkcs1_implicit_rejection", "implicit-rejection",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 912, 0, ((1 << 1) | (1 << 2)), 1, "rsa_pss_keygen_md", ((void *)0), "digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, 912, 0, ((1 << 1) | (1 << 2)), (4096 + 5), "rsa_pss_keygen_mgf1_md", ((void *)0), "mgf1-digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, 912, 0, ((1 << 1) | (1 << 2)), (4096 + 2), "rsa_pss_keygen_saltlen", ((void *)0), "saltlen",
    1, ((void *)0)
  }, {
    OSSL_ACTION_SET, 6, 912, (1 << 2), (4096 + 3), "rsa_keygen_bits", ((void *)0), "bits",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 6, 912, (1 << 2), (4096 + 4), "rsa_keygen_pubexp", ((void *)0), "e",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, 6, 912, (1 << 2), (4096 + 13), "rsa_keygen_primes", ((void *)0), "primes",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), 14, "digestsize", ((void *)0), "size",
    2, ((void *)0)
  },
  {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096), "md", ((void *)0), "digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 1), "secret", "hexsecret", "secret",
    5, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 2), "seed", "hexseed", "seed",
    5, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 3), "md", ((void *)0), "digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 4), "salt", "hexsalt", "salt",
    5, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 5), "key", "hexkey", "key",
    5, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 6), "info", "hexinfo", "info",
    5, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 7), "mode", ((void *)0), "mode",
    1, fix_hkdf_mode
  },
  {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 8), "pass", "hexpass", "pass",
    5, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 9), "salt", "hexsalt", "salt",
    5, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 10), "N", ((void *)0), "n",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 11), "r", ((void *)0), "r",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 12), "p", ((void *)0), "p",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 11), (4096 + 13), "maxmem_bytes", ((void *)0), "maxmem_bytes",
    2, ((void *)0)
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 2) | ((1 << 9) | (1 << 10)), 12, ((void *)0), ((void *)0), "cipher",
    4, fix_cipher
  }, {
    OSSL_ACTION_SET, -1, -1, (1 << 2), 6, "key", "hexkey", "priv",
    5, ((void *)0)
  },
  {
    OSSL_ACTION_SET, -1, -1, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), 1, ((void *)0), ((void *)0), "digest",
    4, fix_md
  }, {
    OSSL_ACTION_GET, -1, -1, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), 13, ((void *)0), ((void *)0), "digest",
    4, fix_md
  }, {
    OSSL_ACTION_SET, 1034, 1034, (1 << 2), -1, ((void *)0), ((void *)0), "group",
    4, fix_group_ecx
  }, {
    OSSL_ACTION_SET, 1034, 1034, (1 << 1), -1, ((void *)0), ((void *)0), "group",
    4, fix_group_ecx
  }, {
    OSSL_ACTION_SET, 1035, 1035, (1 << 2), -1, ((void *)0), ((void *)0), "group",
    4, fix_group_ecx
  }, {
    OSSL_ACTION_SET, 1035, 1035, (1 << 1), -1, ((void *)0), ((void *)0), "group",
    4, fix_group_ecx
  }
};

c_global static const struct translation_st evp_pkey_translations[42] = {
  {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "group",
    4, get_payload_group_name
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "priv",
    2, get_payload_private_key
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "pub",
    0, get_payload_public_key
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "qx",
    2, get_payload_public_key_ec
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "qy",
    2, get_payload_public_key_ec
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "p",
    2, get_dh_dsa_payload_p
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "g",
    2, get_dh_dsa_payload_g
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "q",
    2, get_dh_dsa_payload_q
  },
  {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "n",
    2, get_rsa_payload_n
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "e",
    2, get_rsa_payload_e
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "d",
    2, get_rsa_payload_d
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor1",
    2, get_rsa_payload_f1
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor2",
    2, get_rsa_payload_f2
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor3",
    2, get_rsa_payload_f3
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor4",
    2, get_rsa_payload_f4
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor5",
    2, get_rsa_payload_f5
  },
  {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor6",
    2, get_rsa_payload_f6
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor7",
    2, get_rsa_payload_f7
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor8",
    2, get_rsa_payload_f8
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor9",
    2, get_rsa_payload_f9
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-factor10",
    2, get_rsa_payload_f10
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent1",
    2, get_rsa_payload_e1
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent2",
    2, get_rsa_payload_e2
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent3",
    2, get_rsa_payload_e3
  },
  {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent4",
    2, get_rsa_payload_e4
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent5",
    2, get_rsa_payload_e5
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent6",
    2, get_rsa_payload_e6
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent7",
    2, get_rsa_payload_e7
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent8",
    2, get_rsa_payload_e8
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent9",
    2, get_rsa_payload_e9
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-exponent10",
    2, get_rsa_payload_e10
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-coefficient1",
    2, get_rsa_payload_c1
  },
  {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-coefficient2",
    2, get_rsa_payload_c2
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-coefficient3",
    2, get_rsa_payload_c3
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-coefficient4",
    2, get_rsa_payload_c4
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-coefficient5",
    2, get_rsa_payload_c5
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-coefficient6",
    2, get_rsa_payload_c6
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-coefficient7",
    2, get_rsa_payload_c7
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-coefficient8",
    2, get_rsa_payload_c8
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "rsa-coefficient9",
    2, get_rsa_payload_c9
  },
  {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "decoded-from-explicit",
    1, get_ec_decoded_from_explicit_params
  }, {
    OSSL_ACTION_GET, -1, -1, -1, 0, ((void *)0), ((void *)0), "field-degree",
    1, get_ec_field_degree
  }
};

c_fn static const struct translation_st * lookup_translation(struct translation_st * tmpl, const struct translation_st * translations, size_t translations_num) {
  size_t i;
  for (i = 0; i < translations_num; i++) {
    const struct translation_st * item = &translations[i];
    if (!__builtin_expect(!!(((item->keytype1 == -1) == (item->keytype2 == -1)) != 0), 1))
      continue;
    if (item->optype != -1 && (tmpl->optype & item->optype) == 0)
      continue;
    if (item->keytype1 != -1 && tmpl->keytype1 != item->keytype1 && tmpl->keytype2 != item->keytype2)
      continue;
    if (tmpl->ctrl_num != 0) {
      if (tmpl->ctrl_num != item->ctrl_num)
        continue;
    } else
      if (tmpl->ctrl_str != ((void *)0)) {
        const char * ctrl_str = ((void *)0);
        const char * ctrl_hexstr = ((void *)0);
        if (item->action_type != OSSL_ACTION_NONE && item->action_type != OSSL_ACTION_SET)
          continue;
        if (item->ctrl_str != ((void *)0) && OPENSSL_strcasecmp(tmpl->ctrl_str, item->ctrl_str) == 0)
          ctrl_str = tmpl->ctrl_str;
        else
          if (item->ctrl_hexstr != ((void *)0) && OPENSSL_strcasecmp(tmpl->ctrl_hexstr, item->ctrl_hexstr) == 0)
            ctrl_hexstr = tmpl->ctrl_hexstr;
          else
            continue;
        tmpl->ctrl_str = ctrl_str;
        tmpl->ctrl_hexstr = ctrl_hexstr;
      } else
        if (tmpl->param_key != ((void *)0)) {
          if ((item->action_type != OSSL_ACTION_NONE && tmpl->action_type != item->action_type) || (item->param_key != ((void *)0) && OPENSSL_strcasecmp(tmpl->param_key, item->param_key) != 0))
            continue;
        } else {
          return ((void *)0);
        }
    return item;
  }
  return ((void *)0);
}

c_fn static const struct translation_st * lookup_evp_pkey_ctx_translation(struct translation_st * tmpl) {
  return lookup_translation(tmpl, evp_pkey_ctx_translations, ((sizeof((evp_pkey_ctx_translations))) / (sizeof(((evp_pkey_ctx_translations)[0])))));
}

c_fn static const struct translation_st * lookup_evp_pkey_translation(struct translation_st * tmpl) {
  return lookup_translation(tmpl, evp_pkey_translations, ((sizeof((evp_pkey_translations))) / (sizeof(((evp_pkey_translations)[0])))));
}

c_fn int evp_pkey_ctx_ctrl_to_param(EVP_PKEY_CTX * pctx, int keytype, int optype, int cmd, int p1, void * p2) {
  struct translation_ctx_st ctx = { 0 };
  struct translation_st tmpl = { 0 };
  const struct translation_st * translation = ((void *)0);
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  int ret;
  fixup_args_fn * fixup = default_fixup_args;
  if (keytype == -1)
    keytype = pctx->legacy_keytype;
  tmpl.ctrl_num = cmd;
  tmpl.keytype1 = tmpl.keytype2 = keytype;
  tmpl.optype = optype;
  translation = lookup_evp_pkey_ctx_translation(&tmpl);
  if (translation == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/ctrl_params_translate.c", 2773, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (translation->fixup_args != ((void *)0))
    fixup = translation->fixup_args;
  ctx.action_type = translation->action_type;
  ctx.ctrl_cmd = cmd;
  ctx.p1 = p1;
  ctx.p2 = p2;
  ctx.pctx = pctx;
  ctx.params = params;
  ret = fixup(PRE_CTRL_TO_PARAMS, translation, &ctx);
  if (ret > 0) {
    switch (ctx.action_type) {
    default:
      break;
    case OSSL_ACTION_GET:
      ret = evp_pkey_ctx_get_params_strict(pctx, ctx.params);
    break;
    case OSSL_ACTION_SET:
      ret = evp_pkey_ctx_set_params_strict(pctx, ctx.params);
    break;
    }
  }
  if (ret > 0) {
    ctx.p1 = ret;
    fixup(POST_CTRL_TO_PARAMS, translation, &ctx);
    ret = ctx.p1;
  }
  cleanup_translation_ctx(POST_CTRL_TO_PARAMS, translation, &ctx);
  return ret;
}

c_fn int evp_pkey_ctx_ctrl_str_to_param(EVP_PKEY_CTX * pctx, const char * name, const char * value) {
  struct translation_ctx_st ctx = { 0 };
  struct translation_st tmpl = { 0 };
  const struct translation_st * translation = ((void *)0);
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  int keytype = pctx->legacy_keytype;
  int optype = pctx->operation == 0 ? -1 : pctx->operation;
  int ret;
  fixup_args_fn * fixup = default_fixup_args;
  tmpl.action_type = OSSL_ACTION_SET;
  tmpl.keytype1 = tmpl.keytype2 = keytype;
  tmpl.optype = optype;
  tmpl.ctrl_str = name;
  tmpl.ctrl_hexstr = name;
  translation = lookup_evp_pkey_ctx_translation(&tmpl);
  if (translation != ((void *)0)) {
    if (translation->fixup_args != ((void *)0))
      fixup = translation->fixup_args;
    ctx.action_type = translation->action_type;
    ctx.ishex = (tmpl.ctrl_hexstr != ((void *)0));
  } else {
    ctx.action_type = OSSL_ACTION_SET;
  }
  ctx.ctrl_str = name;
  ctx.p1 = (int)strlen(value);
  ctx.p2 = (char *)value;
  ctx.pctx = pctx;
  ctx.params = params;
  ret = fixup(PRE_CTRL_STR_TO_PARAMS, translation, &ctx);
  if (ret > 0) {
    switch (ctx.action_type) {
    default:
      break;
    case OSSL_ACTION_GET:
      break;
    case OSSL_ACTION_SET:
      ret = evp_pkey_ctx_set_params_strict(pctx, ctx.params);
    break;
    }
  }
  if (ret > 0)
    ret = fixup(POST_CTRL_STR_TO_PARAMS, translation, &ctx);
  cleanup_translation_ctx(CLEANUP_CTRL_STR_TO_PARAMS, translation, &ctx);
  return ret;
}

c_fn static int evp_pkey_ctx_setget_params_to_ctrl(EVP_PKEY_CTX * pctx, enum action action_type, OSSL_PARAM * params) {
  int keytype = pctx->legacy_keytype;
  int optype = pctx->operation == 0 ? -1 : pctx->operation;
  for (; params != ((void *)0) && params->key != ((void *)0); params++) {
    struct translation_ctx_st ctx = { 0 };
    struct translation_st tmpl = { 0 };
    const struct translation_st * translation = ((void *)0);
    fixup_args_fn * fixup = default_fixup_args;
    int ret;
    ctx.action_type = tmpl.action_type = action_type;
    tmpl.keytype1 = tmpl.keytype2 = keytype;
    tmpl.optype = optype;
    tmpl.param_key = params->key;
    translation = lookup_evp_pkey_ctx_translation(&tmpl);
    if (translation != ((void *)0)) {
      if (translation->fixup_args != ((void *)0))
        fixup = translation->fixup_args;
      ctx.ctrl_cmd = translation->ctrl_num;
    }
    ctx.pctx = pctx;
    ctx.params = params;
    ret = fixup(PRE_PARAMS_TO_CTRL, translation, &ctx);
    if (ret > 0 && ctx.action_type != OSSL_ACTION_NONE)
      ret = EVP_PKEY_CTX_ctrl(pctx, keytype, optype, ctx.ctrl_cmd, ctx.p1, ctx.p2);
    if (ret >= 0) {
      ctx.p1 = ret;
      fixup(POST_PARAMS_TO_CTRL, translation, &ctx);
      ret = ctx.p1;
    }
    cleanup_translation_ctx(CLEANUP_PARAMS_TO_CTRL, translation, &ctx);
    if (ret <= 0)
      return 0;
  }
  return 1;
}

c_fn int evp_pkey_ctx_set_params_to_ctrl(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  if (ctx->keymgmt != ((void *)0))
    return 0;
  return evp_pkey_ctx_setget_params_to_ctrl(ctx, OSSL_ACTION_SET, (OSSL_PARAM *)params);
}

c_fn int evp_pkey_ctx_get_params_to_ctrl(EVP_PKEY_CTX * ctx, OSSL_PARAM * params) {
  if (ctx->keymgmt != ((void *)0))
    return 0;
  return evp_pkey_ctx_setget_params_to_ctrl(ctx, OSSL_ACTION_GET, params);
}

c_fn static int evp_pkey_setget_params_to_ctrl(const EVP_PKEY * pkey, enum action action_type, OSSL_PARAM * params) {
  int ret = 1;
  for (; params != ((void *)0) && params->key != ((void *)0); params++) {
    struct translation_ctx_st ctx = { 0 };
    struct translation_st tmpl = { 0 };
    const struct translation_st * translation = ((void *)0);
    fixup_args_fn * fixup = default_fixup_args;
    tmpl.action_type = action_type;
    tmpl.param_key = params->key;
    translation = lookup_evp_pkey_translation(&tmpl);
    if (translation != ((void *)0)) {
      if (translation->fixup_args != ((void *)0))
        fixup = translation->fixup_args;
      ctx.action_type = translation->action_type;
    }
    ctx.p2 = (void *)pkey;
    ctx.params = params;
    if (translation == ((void *)0) || !__builtin_expect(!!((translation->action_type == OSSL_ACTION_GET) != 0), 1) || !__builtin_expect(!!((translation->fixup_args != ((void *)0)) != 0), 1)) {
      return -2;
    }
    ret = fixup(PKEY, translation, &ctx);
    cleanup_translation_ctx(PKEY, translation, &ctx);
  }
  return ret;
}

c_fn int evp_pkey_get_params_to_ctrl(const EVP_PKEY * pkey, OSSL_PARAM * params) {
  return evp_pkey_setget_params_to_ctrl(pkey, OSSL_ACTION_GET, params);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.CtrlParamsTranslate
