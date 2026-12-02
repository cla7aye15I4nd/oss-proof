import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2text

open C99

c_tu_begin sourceTU "providers/implementations/encode_decode/encode_key2text.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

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

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct stack_st_BIGNUM_const;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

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

c_typedef_fn int OSSL_FUNC_encoder_encode_fn(void *, OSSL_CORE_BIO *, const void *, const OSSL_PARAM *, int, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_encoder_import_object_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_encoder_free_object_fn(void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int BIO_free(BIO * a);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern const BIGNUM * DH_get0_p(const DH * dh);

c_proto extern const BIGNUM * DH_get0_priv_key(const DH * dh);

c_proto extern const BIGNUM * DH_get0_pub_key(const DH * dh);

c_proto extern long DH_get_length(const DH * dh);

c_proto const char * OBJ_nid2sn(int n);

c_struct ffc_params_st {
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * g;
  BIGNUM * j;
  unsigned char * seed;
  size_t seedlen;
  int pcounter;
  int nid;
  int gindex;
  int h;
  unsigned int flags;
  const char * mdname;
  const char * mdprops;
  int keylength;
};

c_typedef struct ffc_params_st FFC_PARAMS;

c_proto FFC_PARAMS * ossl_dh_get0_params(DH * dh);

c_proto extern const BIGNUM * DSA_get0_p(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_pub_key(const DSA * d);

c_proto extern const BIGNUM * DSA_get0_priv_key(const DSA * d);

c_proto FFC_PARAMS * ossl_dsa_get0_params(DSA * dsa);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto const EC_POINT * EC_GROUP_get0_generator(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto int EC_GROUP_security_bits(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_cofactor(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_field_type(const EC_GROUP * group);

c_proto int EC_GROUP_get_asn1_flag(const EC_GROUP * group);

c_proto point_conversion_form_t EC_GROUP_get_point_conversion_form(const EC_GROUP * arg0);

c_proto unsigned char * EC_GROUP_get0_seed(const EC_GROUP * x);

c_proto size_t EC_GROUP_get_seed_len(const EC_GROUP * arg0);

c_proto int EC_GROUP_get_curve(const EC_GROUP * group, BIGNUM * p, BIGNUM * a, BIGNUM * b, BN_CTX * ctx);

c_proto int EC_GROUP_get_degree(const EC_GROUP * group);

c_proto const char * EC_curve_nid2nist(int nid);

c_proto size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto int EC_GROUP_get_basis_type(const EC_GROUP * arg0);

c_proto extern const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key);

c_proto extern const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key);

c_proto extern const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key);

c_proto extern point_conversion_form_t EC_KEY_get_conv_form(const EC_KEY * key);

c_proto extern size_t EC_KEY_key2buf(const EC_KEY * key, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto extern size_t EC_KEY_priv2buf(const EC_KEY * eckey, unsigned char * * pbuf);

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_proto OSSL_LIB_CTX * ossl_ec_key_get_libctx(const EC_KEY * eckey);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_struct ossl_ml_kem_scalar_st {
  uint16_t c[256];
};

c_typedef struct {
  const char * algorithm_name;
  size_t prvkey_bytes;
  size_t prvalloc;
  size_t pubkey_bytes;
  size_t puballoc;
  size_t ctext_bytes;
  size_t vector_bytes;
  size_t u_vector_bytes;
  int evp_type;
  int bits;
  int rank;
  int du;
  int dv;
  int secbits;
  int security_category;
} ML_KEM_VINFO;

c_struct ossl_ml_kem_key_st {
  const ML_KEM_VINFO * vinfo;
  OSSL_LIB_CTX * libctx;
  EVP_MD * shake128_md;
  EVP_MD * shake256_md;
  EVP_MD * sha3_256_md;
  EVP_MD * sha3_512_md;
  uint8_t * rho;
  uint8_t * pkhash;
  struct ossl_ml_kem_scalar_st * t;
  struct ossl_ml_kem_scalar_st * m;
  struct ossl_ml_kem_scalar_st * s;
  uint8_t * z;
  uint8_t * d;
  int prov_flags;
  uint8_t rho_pkhash[64];
  uint8_t * seedbuf;
  uint8_t * encoded_dk;
};

c_typedef struct ossl_ml_kem_key_st ML_KEM_KEY;

c_proto extern void RSA_get0_key(const RSA * r, const BIGNUM * * n, const BIGNUM * * e, const BIGNUM * * d);

c_proto extern int RSA_test_flags(const RSA * r, int flags);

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

c_proto RSA_PSS_PARAMS_30 * ossl_rsa_get0_pss_params_30(RSA * r);

c_proto int ossl_rsa_pss_params_30_is_unrestricted(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_hashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_maskgenalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_maskgenhashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_saltlen(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_trailerfield(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto const char * ossl_rsa_mgf_nid2name(int mgf);

c_proto const char * ossl_rsa_oaeppss_nid2name(int md);

c_proto int ossl_rsa_get0_all_params(RSA * r, struct stack_st_BIGNUM_const * primes, struct stack_st_BIGNUM_const * exps, struct stack_st_BIGNUM_const * coeffs);

c_fwd struct ml_dsa_key_st;

c_typedef struct ml_dsa_key_st ML_DSA_KEY;

c_fwd struct slh_dsa_key_st;

c_typedef struct slh_dsa_key_st SLH_DSA_KEY;

c_proto int ossl_slh_dsa_key_to_text(BIO * out, const SLH_DSA_KEY * key, int selection);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto BIO * ossl_bio_new_from_core_bio(PROV_CTX * provctx, OSSL_CORE_BIO * corebio);

c_global extern const OSSL_DISPATCH ossl_dh_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_dhx_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_dsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsa_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_rsapss_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ec_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_x25519_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_x448_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ed25519_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ed448_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_sm2_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_44_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_65_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_dsa_87_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_512_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_768_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_ml_kem_1024_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_128f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_192f_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256s_keymgmt_functions[];

c_global extern const OSSL_DISPATCH ossl_slh_dsa_shake_256f_keymgmt_functions[];

c_proto int ossl_bio_print_labeled_bignum(BIO * out, const char * label, const BIGNUM * bn);

c_proto int ossl_bio_print_labeled_buf(BIO * out, const char * label, const unsigned char * buf, size_t buflen);

c_proto int ossl_bio_print_ffc_params(BIO * out, const FFC_PARAMS * ffc);

c_proto void * ossl_prov_import_key(const OSSL_DISPATCH * fns, void * provctx, int selection, const OSSL_PARAM * params);

c_proto void ossl_prov_free_key(const OSSL_DISPATCH * fns, void * key);

c_proto int ossl_ml_dsa_key_to_text(BIO * out, const ML_DSA_KEY * key, int selection);

c_proto int ossl_ml_kem_key_to_text(BIO * out, const ML_KEM_KEY * key, int selection);

c_fwd struct stack_st_BIGNUM_const;

c_typedef int (*sk_BIGNUM_const_compfunc)(const BIGNUM *const *, const BIGNUM *const *);

c_typedef void (*sk_BIGNUM_const_freefunc)(BIGNUM *);

c_typedef BIGNUM * (*sk_BIGNUM_const_copyfunc)(const BIGNUM *);

c_fn static inline void sk_BIGNUM_const_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_BIGNUM_const_freefunc freefunc = (sk_BIGNUM_const_freefunc)freefunc_arg;
  freefunc((BIGNUM *)ptr);
}

c_fn static inline void * sk_BIGNUM_const_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_BIGNUM_const_copyfunc copyfunc = (sk_BIGNUM_const_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const BIGNUM *)ptr);
}

c_fn static inline int sk_BIGNUM_const_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const BIGNUM *const *, const BIGNUM *const *) = (int (*)(const BIGNUM *const *, const BIGNUM *const *))(cmp);
  const BIGNUM *const * at = (const BIGNUM *const *)a;
  const BIGNUM *const * bt = (const BIGNUM *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_num(const struct stack_st_BIGNUM_const * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_value(const struct stack_st_BIGNUM_const * sk, int idx) {
  return (const BIGNUM *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_new(sk_BIGNUM_const_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_new_reserve(sk_BIGNUM_const_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_reserve(struct stack_st_BIGNUM_const * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_const_free(struct stack_st_BIGNUM_const * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_const_zero(struct stack_st_BIGNUM_const * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_delete(struct stack_st_BIGNUM_const * sk, int i) {
  return (const BIGNUM *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_delete_ptr(struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return (const BIGNUM *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_push(struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_unshift(struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_pop(struct stack_st_BIGNUM_const * sk) {
  return (const BIGNUM *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_shift(struct stack_st_BIGNUM_const * sk) {
  return (const BIGNUM *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_const_pop_free(struct stack_st_BIGNUM_const * sk, sk_BIGNUM_const_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  sk = (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_insert(struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline const BIGNUM * sk_BIGNUM_const_set(struct stack_st_BIGNUM_const * sk, int idx, const BIGNUM * ptr) {
  return (const BIGNUM *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_find(const struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_find_ex(const struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_find_all(const struct stack_st_BIGNUM_const * sk, const BIGNUM * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_const_sort(struct stack_st_BIGNUM_const * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_const_is_sorted(const struct stack_st_BIGNUM_const * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_dup(const struct stack_st_BIGNUM_const * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM_const * sk_BIGNUM_const_deep_copy(const struct stack_st_BIGNUM_const * sk, sk_BIGNUM_const_copyfunc copyfunc, sk_BIGNUM_const_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_const_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_const_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_const_copyfunc_thunk);
  return (struct stack_st_BIGNUM_const *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_BIGNUM_const_compfunc sk_BIGNUM_const_set_cmp_func(struct stack_st_BIGNUM_const * sk, sk_BIGNUM_const_compfunc compare) {
  return (sk_BIGNUM_const_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn static int dh_to_text(BIO * out, const void * key, int selection) {
  const DH * dh = key;
  const char * type_label = ((void *)0);
  const BIGNUM * priv_key = ((void *)0);
  const BIGNUM * pub_key = ((void *)0);
  const FFC_PARAMS * params = ((void *)0);
  const BIGNUM * p = ((void *)0);
  long length;
  if (out == ((void *)0) || dh == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 53, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    type_label = "DH Private-Key";
  else
    if ((selection & 2) != 0)
      type_label = "DH Public-Key";
    else
      if ((selection & 4) != 0)
        type_label = "DH Parameters";
  if ((selection & 1) != 0) {
    priv_key = DH_get0_priv_key(dh);
    if (priv_key == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 67, __func__), ERR_set_error)((57), (221), ((void *)0));
      return 0;
    }
  }
  if ((selection & (1 | 2)) != 0) {
    pub_key = DH_get0_pub_key(dh);
    if (pub_key == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 74, __func__), ERR_set_error)((57), (220), ((void *)0));
      return 0;
    }
  }
  if ((selection & 4) != 0) {
    params = ossl_dh_get0_params((DH *)dh);
    if (params == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 81, __func__), ERR_set_error)((57), (226), ((void *)0));
      return 0;
    }
  }
  p = DH_get0_p(dh);
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 88, __func__), ERR_set_error)((57), (158), ((void *)0));
    return 0;
  }
  if (BIO_printf(out, "%s: (%d bit)\x0a", type_label, BN_num_bits(p)) <= 0)
    return 0;
  if (priv_key != ((void *)0) && !ossl_bio_print_labeled_bignum(out, "private-key:", priv_key))
    return 0;
  if (pub_key != ((void *)0) && !ossl_bio_print_labeled_bignum(out, "public-key:", pub_key))
    return 0;
  if (params != ((void *)0) && !ossl_bio_print_ffc_params(out, params))
    return 0;
  length = DH_get_length(dh);
  if (length > 0 && BIO_printf(out, "recommended-private-length: %ld bits\x0a", length) <= 0)
    return 0;
  return 1;
}

c_fn static int dsa_to_text(BIO * out, const void * key, int selection) {
  const DSA * dsa = key;
  const char * type_label = ((void *)0);
  const BIGNUM * priv_key = ((void *)0);
  const BIGNUM * pub_key = ((void *)0);
  const FFC_PARAMS * params = ((void *)0);
  const BIGNUM * p = ((void *)0);
  if (out == ((void *)0) || dsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 126, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    type_label = "Private-Key";
  else
    if ((selection & 2) != 0)
      type_label = "Public-Key";
    else
      if ((selection & 4) != 0)
        type_label = "DSA-Parameters";
  if ((selection & 1) != 0) {
    priv_key = DSA_get0_priv_key(dsa);
    if (priv_key == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 140, __func__), ERR_set_error)((57), (221), ((void *)0));
      return 0;
    }
  }
  if ((selection & (1 | 2)) != 0) {
    pub_key = DSA_get0_pub_key(dsa);
    if (pub_key == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 147, __func__), ERR_set_error)((57), (220), ((void *)0));
      return 0;
    }
  }
  if ((selection & 4) != 0) {
    params = ossl_dsa_get0_params((DSA *)dsa);
    if (params == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 154, __func__), ERR_set_error)((57), (226), ((void *)0));
      return 0;
    }
  }
  p = DSA_get0_p(dsa);
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 161, __func__), ERR_set_error)((57), (158), ((void *)0));
    return 0;
  }
  if (BIO_printf(out, "%s: (%d bit)\x0a", type_label, BN_num_bits(p)) <= 0)
    return 0;
  if (priv_key != ((void *)0) && !ossl_bio_print_labeled_bignum(out, "priv:", priv_key))
    return 0;
  if (pub_key != ((void *)0) && !ossl_bio_print_labeled_bignum(out, "pub: ", pub_key))
    return 0;
  if (params != ((void *)0) && !ossl_bio_print_ffc_params(out, params))
    return 0;
  return 1;
}

c_fn static int ec_param_explicit_curve_to_text(BIO * out, const EC_GROUP * group, BN_CTX * ctx) {
  const char * plabel = "Prime:";
  BIGNUM * p = ((void *)0);
  BIGNUM * a = ((void *)0);
  BIGNUM * b = ((void *)0);
  p = BN_CTX_get(ctx);
  a = BN_CTX_get(ctx);
  b = BN_CTX_get(ctx);
  if (b == ((void *)0) || !EC_GROUP_get_curve(group, p, a, b, ctx))
    return 0;
  if (EC_GROUP_get_field_type(group) == 407) {
    int basis_type = EC_GROUP_get_basis_type(group);
    if (basis_type == 0 || BIO_printf(out, "Basis Type: %s\x0a", OBJ_nid2sn(basis_type)) <= 0)
      return 0;
    plabel = "Polynomial:";
  }
  return ossl_bio_print_labeled_bignum(out, plabel, p) && ossl_bio_print_labeled_bignum(out, "A:   ", a) && ossl_bio_print_labeled_bignum(out, "B:   ", b);
}

c_fn static int ec_param_explicit_gen_to_text(BIO * out, const EC_GROUP * group, BN_CTX * ctx) {
  int ret;
  size_t buflen;
  point_conversion_form_t form;
  const EC_POINT * point = ((void *)0);
  const char * glabel = ((void *)0);
  unsigned char * buf = ((void *)0);
  form = EC_GROUP_get_point_conversion_form(group);
  point = EC_GROUP_get0_generator(group);
  if (point == ((void *)0))
    return 0;
  switch (form) {
  case POINT_CONVERSION_COMPRESSED:
    glabel = "Generator (compressed):";
  break;
  case POINT_CONVERSION_UNCOMPRESSED:
    glabel = "Generator (uncompressed):";
  break;
  case POINT_CONVERSION_HYBRID:
    glabel = "Generator (hybrid):";
  break;
  default:
    return 0;
  }
  buflen = EC_POINT_point2buf(group, point, form, &buf, ctx);
  if (buflen == 0)
    return 0;
  ret = ossl_bio_print_labeled_buf(out, glabel, buf, buflen);
  CRYPTO_clear_free(buf, buflen, "providers/implementations/encode_decode/encode_key2text.c", 246);
  return ret;
}

c_fn static int ec_param_explicit_to_text(BIO * out, const EC_GROUP * group, OSSL_LIB_CTX * libctx) {
  int ret = 0;
  int tmp_nid;
  BN_CTX * ctx = ((void *)0);
  const BIGNUM * order = ((void *)0);
  const BIGNUM * cofactor = ((void *)0);
  const unsigned char * seed;
  size_t seed_len = 0;
  ctx = BN_CTX_new_ex(libctx);
  if (ctx == ((void *)0))
    return 0;
  BN_CTX_start(ctx);
  tmp_nid = EC_GROUP_get_field_type(group);
  order = EC_GROUP_get0_order(group);
  if (order == ((void *)0))
    goto err;
  seed = EC_GROUP_get0_seed(group);
  if (seed != ((void *)0))
    seed_len = EC_GROUP_get_seed_len(group);
  cofactor = EC_GROUP_get0_cofactor(group);
  if (BIO_printf(out, "Field Type: %s\x0a", OBJ_nid2sn(tmp_nid)) <= 0 || !ec_param_explicit_curve_to_text(out, group, ctx) || !ec_param_explicit_gen_to_text(out, group, ctx) || !ossl_bio_print_labeled_bignum(out, "Order: ", order) || (cofactor != ((void *)0) && !ossl_bio_print_labeled_bignum(out, "Cofactor: ", cofactor)) || (seed != ((void *)0) && !ossl_bio_print_labeled_buf(out, "Seed:", seed, seed_len)))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  return ret;
}

c_fn static int ec_param_to_text(BIO * out, const EC_GROUP * group, OSSL_LIB_CTX * libctx) {
  if (EC_GROUP_get_asn1_flag(group) & 1) {
    const char * curve_name;
    int curve_nid = EC_GROUP_get_curve_name(group);
    if (curve_nid == 0)
      return 0;
    if (BIO_printf(out, "%s: %s\x0a", "ASN1 OID", OBJ_nid2sn(curve_nid)) <= 0)
      return 0;
    curve_name = EC_curve_nid2nist(curve_nid);
    return (curve_name == ((void *)0) || BIO_printf(out, "%s: %s\x0a", "NIST CURVE", curve_name) > 0);
  } else {
    return ec_param_explicit_to_text(out, group, libctx);
  }
}

c_fn static int ec_to_text(BIO * out, const void * key, int selection) {
  const EC_KEY * ec = key;
  const char * type_label = ((void *)0);
  unsigned char * priv = ((void *)0);
  unsigned char * pub = ((void *)0);
  size_t priv_len = 0;
  size_t pub_len = 0;
  const EC_GROUP * group;
  int ret = 0;
  if (out == ((void *)0) || ec == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 324, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((group = EC_KEY_get0_group(ec)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 329, __func__), ERR_set_error)((57), (158), ((void *)0));
    return 0;
  }
  if ((selection & 1) != 0)
    type_label = "Private-Key";
  else
    if ((selection & 2) != 0)
      type_label = "Public-Key";
    else
      if ((selection & 4) != 0)
        if (EC_GROUP_get_curve_name(group) != 1172)
          type_label = "EC-Parameters";
  if ((selection & 1) != 0) {
    const BIGNUM * priv_key = EC_KEY_get0_private_key(ec);
    if (priv_key == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 345, __func__), ERR_set_error)((57), (221), ((void *)0));
      goto err;
    }
    priv_len = EC_KEY_priv2buf(ec, &priv);
    if (priv_len == 0)
      goto err;
  }
  if ((selection & (1 | 2)) != 0) {
    const EC_POINT * pub_pt = EC_KEY_get0_public_key(ec);
    if (pub_pt == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 356, __func__), ERR_set_error)((57), (220), ((void *)0));
      goto err;
    }
    pub_len = EC_KEY_key2buf(ec, EC_KEY_get_conv_form(ec), &pub, ((void *)0));
    if (pub_len == 0)
      goto err;
  }
  if (type_label != ((void *)0) && BIO_printf(out, "%s: (%d bit field, %d bit security level)\x0a", type_label, EC_GROUP_get_degree(group), EC_GROUP_security_bits(group)) <= 0)
    goto err;
  if (priv != ((void *)0) && !ossl_bio_print_labeled_buf(out, "priv:", priv, priv_len))
    goto err;
  if (pub != ((void *)0) && !ossl_bio_print_labeled_buf(out, "pub:", pub, pub_len))
    goto err;
  if ((selection & 4) != 0)
    ret = ec_param_to_text(out, group, ossl_ec_key_get_libctx(ec));
  err:
  CRYPTO_clear_free(priv, priv_len, "providers/implementations/encode_decode/encode_key2text.c", 380);
  CRYPTO_free(pub, "providers/implementations/encode_decode/encode_key2text.c", 381);
  return ret;
}

c_fn static int ecx_to_text(BIO * out, const void * key, int selection) {
  const ECX_KEY * ecx = key;
  const char * type_label = ((void *)0);
  if (out == ((void *)0) || ecx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 395, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  switch (ecx->type) {
  case ECX_KEY_TYPE_X25519:
    type_label = "X25519";
  break;
  case ECX_KEY_TYPE_X448:
    type_label = "X448";
  break;
  case ECX_KEY_TYPE_ED25519:
    type_label = "ED25519";
  break;
  case ECX_KEY_TYPE_ED448:
    type_label = "ED448";
  break;
  }
  if ((selection & 1) != 0) {
    if (ecx->privkey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 416, __func__), ERR_set_error)((57), (221), ((void *)0));
      return 0;
    }
    if (BIO_printf(out, "%s Private-Key:\x0a", type_label) <= 0)
      return 0;
    if (!ossl_bio_print_labeled_buf(out, "priv:", ecx->privkey, ecx->keylen))
      return 0;
  } else
    if ((selection & 2) != 0) {
      if (!ecx->haspubkey) {
        (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 427, __func__), ERR_set_error)((57), (220), ((void *)0));
        return 0;
      }
      if (BIO_printf(out, "%s Public-Key:\x0a", type_label) <= 0)
        return 0;
    }
  if (!ossl_bio_print_labeled_buf(out, "pub:", ecx->pubkey, ecx->keylen))
    return 0;
  return 1;
}

c_fn static int ml_kem_to_text(BIO * out, const void * vkey, int selection) {
  return ossl_ml_kem_key_to_text(out, (const ML_KEM_KEY *)vkey, selection);
}

c_fn static int slh_dsa_to_text(BIO * out, const void * key, int selection) {
  return ossl_slh_dsa_key_to_text(out, (const SLH_DSA_KEY *)key, selection);
}

c_fn static int rsa_to_text(BIO * out, const void * key, int selection) {
  const RSA * rsa = key;
  const char * type_label = "RSA key";
  const char * modulus_label = ((void *)0);
  const char * exponent_label = ((void *)0);
  const BIGNUM * rsa_d = ((void *)0);
  const BIGNUM * rsa_n = ((void *)0);
  const BIGNUM * rsa_e = ((void *)0);
  struct stack_st_BIGNUM_const * factors = ((void *)0);
  struct stack_st_BIGNUM_const * exps = ((void *)0);
  struct stack_st_BIGNUM_const * coeffs = ((void *)0);
  int primes;
  const RSA_PSS_PARAMS_30 * pss_params = ossl_rsa_get0_pss_params_30((RSA *)rsa);
  int ret = 0;
  if (out == ((void *)0) || rsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 475, __func__), ERR_set_error)((57), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  factors = sk_BIGNUM_const_new_null();
  exps = sk_BIGNUM_const_new_null();
  coeffs = sk_BIGNUM_const_new_null();
  if (factors == ((void *)0) || exps == ((void *)0) || coeffs == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 484, __func__), ERR_set_error)((57), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if ((selection & 1) != 0) {
    type_label = "Private-Key";
    modulus_label = "modulus:";
    exponent_label = "publicExponent:";
  } else
    if ((selection & 2) != 0) {
      type_label = "Public-Key";
      modulus_label = "Modulus:";
      exponent_label = "Exponent:";
    }
  RSA_get0_key(rsa, &rsa_n, &rsa_e, &rsa_d);
  ossl_rsa_get0_all_params((RSA *)rsa, factors, exps, coeffs);
  primes = sk_BIGNUM_const_num(factors);
  if ((selection & 1) != 0) {
    if (BIO_printf(out, "%s: (%d bit, %d primes)\x0a", type_label, BN_num_bits(rsa_n), primes) <= 0)
      goto err;
  } else {
    if (BIO_printf(out, "%s: (%d bit)\x0a", type_label, BN_num_bits(rsa_n)) <= 0)
      goto err;
  }
  if (!ossl_bio_print_labeled_bignum(out, modulus_label, rsa_n))
    goto err;
  if (!ossl_bio_print_labeled_bignum(out, exponent_label, rsa_e))
    goto err;
  if ((selection & 1) != 0) {
    int i;
    if (!ossl_bio_print_labeled_bignum(out, "privateExponent:", rsa_d))
      goto err;
    if (!ossl_bio_print_labeled_bignum(out, "prime1:", sk_BIGNUM_const_value(factors, 0)))
      goto err;
    if (!ossl_bio_print_labeled_bignum(out, "prime2:", sk_BIGNUM_const_value(factors, 1)))
      goto err;
    if (!ossl_bio_print_labeled_bignum(out, "exponent1:", sk_BIGNUM_const_value(exps, 0)))
      goto err;
    if (!ossl_bio_print_labeled_bignum(out, "exponent2:", sk_BIGNUM_const_value(exps, 1)))
      goto err;
    if (!ossl_bio_print_labeled_bignum(out, "coefficient:", sk_BIGNUM_const_value(coeffs, 0)))
      goto err;
    for (i = 2; i < sk_BIGNUM_const_num(factors); i++) {
      if (BIO_printf(out, "prime%d:", i + 1) <= 0)
        goto err;
      if (!ossl_bio_print_labeled_bignum(out, ((void *)0), sk_BIGNUM_const_value(factors, i)))
        goto err;
      if (BIO_printf(out, "exponent%d:", i + 1) <= 0)
        goto err;
      if (!ossl_bio_print_labeled_bignum(out, ((void *)0), sk_BIGNUM_const_value(exps, i)))
        goto err;
      if (BIO_printf(out, "coefficient%d:", i + 1) <= 0)
        goto err;
      if (!ossl_bio_print_labeled_bignum(out, ((void *)0), sk_BIGNUM_const_value(coeffs, i - 1)))
        goto err;
    }
  }
  if ((selection & 128) != 0) {
    switch (RSA_test_flags(rsa, 61440)) {
    case 0:
      if (!ossl_rsa_pss_params_30_is_unrestricted(pss_params)) {
        if (BIO_printf(out, "(INVALID PSS PARAMETERS)\x0a") <= 0)
          goto err;
      }
    break;
    case 4096:
      if (ossl_rsa_pss_params_30_is_unrestricted(pss_params)) {
        if (BIO_printf(out, "No PSS parameter restrictions\x0a") <= 0)
          goto err;
      } else {
        int hashalg_nid = ossl_rsa_pss_params_30_hashalg(pss_params);
        int maskgenalg_nid = ossl_rsa_pss_params_30_maskgenalg(pss_params);
        int maskgenhashalg_nid = ossl_rsa_pss_params_30_maskgenhashalg(pss_params);
        int saltlen = ossl_rsa_pss_params_30_saltlen(pss_params);
        int trailerfield = ossl_rsa_pss_params_30_trailerfield(pss_params);
        if (BIO_printf(out, "PSS parameter restrictions:\x0a") <= 0)
          goto err;
        if (BIO_printf(out, "  Hash Algorithm: %s%s\x0a", ossl_rsa_oaeppss_nid2name(hashalg_nid), (hashalg_nid == 64 ? " (default)" : "")) <= 0)
          goto err;
        if (BIO_printf(out, "  Mask Algorithm: %s with %s%s\x0a", ossl_rsa_mgf_nid2name(maskgenalg_nid), ossl_rsa_oaeppss_nid2name(maskgenhashalg_nid), (maskgenalg_nid == 911 && maskgenhashalg_nid == 64 ? " (default)" : "")) <= 0)
          goto err;
        if (BIO_printf(out, "  Minimum Salt Length: %d%s\x0a", saltlen, (saltlen == 20 ? " (default)" : "")) <= 0)
          goto err;
        if (BIO_printf(out, "  Trailer Field: 0x%x%s\x0a", trailerfield, (trailerfield == 1 ? " (default)" : "")) <= 0)
          goto err;
      }
    break;
    }
  }
  ret = 1;
  err:
  sk_BIGNUM_const_free(factors);
  sk_BIGNUM_const_free(exps);
  sk_BIGNUM_const_free(coeffs);
  return ret;
}

c_fn static int ml_dsa_to_text(BIO * out, const void * key, int selection) {
  return ossl_ml_dsa_key_to_text(out, (const ML_DSA_KEY *)key, selection);
}

c_fn static void * key2text_newctx(void * provctx) {
  return provctx;
}

c_fn static void key2text_freectx(void * vctx) {
}

c_fn static int key2text_encode(void * vctx, const void * key, int selection, OSSL_CORE_BIO * cout, int (*key2text)(BIO *, const void *, int), OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  BIO * out = ossl_bio_new_from_core_bio(vctx, cout);
  int ret;
  if (out == ((void *)0))
    return 0;
  ret = key2text(out, key, selection);
  BIO_free(out);
  return ret;
}

c_proto static void * dh2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dh2text_free_object(void * arg0);

c_proto static int dh2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dh2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_dh_keymgmt_functions, ctx, selection, params);
}

c_fn static void dh2text_free_object(void * key) {
  ossl_prov_free_key(ossl_dh_keymgmt_functions, key);
}

c_fn static int dh2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 709, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, dh_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_dh_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))dh2text_import_object }, { 21, (void (*)(void))dh2text_free_object }, { 11, (void (*)(void))dh2text_encode }, { 0, ((void *)0) } };

c_proto static void * dhx2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dhx2text_free_object(void * arg0);

c_proto static int dhx2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dhx2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_dhx_keymgmt_functions, ctx, selection, params);
}

c_fn static void dhx2text_free_object(void * key) {
  ossl_prov_free_key(ossl_dhx_keymgmt_functions, key);
}

c_fn static int dhx2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 710, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, dh_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_dhx_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))dhx2text_import_object }, { 21, (void (*)(void))dhx2text_free_object }, { 11, (void (*)(void))dhx2text_encode }, { 0, ((void *)0) } };

c_proto static void * dsa2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void dsa2text_free_object(void * arg0);

c_proto static int dsa2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * dsa2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_dsa_keymgmt_functions, ctx, selection, params);
}

c_fn static void dsa2text_free_object(void * key) {
  ossl_prov_free_key(ossl_dsa_keymgmt_functions, key);
}

c_fn static int dsa2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 713, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_dsa_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))dsa2text_import_object }, { 21, (void (*)(void))dsa2text_free_object }, { 11, (void (*)(void))dsa2text_encode }, { 0, ((void *)0) } };

c_proto static void * ec2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ec2text_free_object(void * arg0);

c_proto static int ec2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ec2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ec_keymgmt_functions, ctx, selection, params);
}

c_fn static void ec2text_free_object(void * key) {
  ossl_prov_free_key(ossl_ec_keymgmt_functions, key);
}

c_fn static int ec2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 716, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ec_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_ec_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))ec2text_import_object }, { 21, (void (*)(void))ec2text_free_object }, { 11, (void (*)(void))ec2text_encode }, { 0, ((void *)0) } };

c_proto static void * sm22text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void sm22text_free_object(void * arg0);

c_proto static int sm22text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * sm22text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_sm2_keymgmt_functions, ctx, selection, params);
}

c_fn static void sm22text_free_object(void * key) {
  ossl_prov_free_key(ossl_sm2_keymgmt_functions, key);
}

c_fn static int sm22text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 718, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ec_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_sm2_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))sm22text_import_object }, { 21, (void (*)(void))sm22text_free_object }, { 11, (void (*)(void))sm22text_encode }, { 0, ((void *)0) } };

c_proto static void * ed255192text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed255192text_free_object(void * arg0);

c_proto static int ed255192text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed255192text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ed25519_keymgmt_functions, ctx, selection, params);
}

c_fn static void ed255192text_free_object(void * key) {
  ossl_prov_free_key(ossl_ed25519_keymgmt_functions, key);
}

c_fn static int ed255192text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 721, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ecx_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_ed25519_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))ed255192text_import_object }, { 21, (void (*)(void))ed255192text_free_object }, { 11, (void (*)(void))ed255192text_encode }, { 0, ((void *)0) } };

c_proto static void * ed4482text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ed4482text_free_object(void * arg0);

c_proto static int ed4482text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ed4482text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ed448_keymgmt_functions, ctx, selection, params);
}

c_fn static void ed4482text_free_object(void * key) {
  ossl_prov_free_key(ossl_ed448_keymgmt_functions, key);
}

c_fn static int ed4482text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 722, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ecx_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_ed448_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))ed4482text_import_object }, { 21, (void (*)(void))ed4482text_free_object }, { 11, (void (*)(void))ed4482text_encode }, { 0, ((void *)0) } };

c_proto static void * x255192text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x255192text_free_object(void * arg0);

c_proto static int x255192text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x255192text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_x25519_keymgmt_functions, ctx, selection, params);
}

c_fn static void x255192text_free_object(void * key) {
  ossl_prov_free_key(ossl_x25519_keymgmt_functions, key);
}

c_fn static int x255192text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 723, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ecx_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_x25519_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))x255192text_import_object }, { 21, (void (*)(void))x255192text_free_object }, { 11, (void (*)(void))x255192text_encode }, { 0, ((void *)0) } };

c_proto static void * x4482text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void x4482text_free_object(void * arg0);

c_proto static int x4482text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * x4482text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_x448_keymgmt_functions, ctx, selection, params);
}

c_fn static void x4482text_free_object(void * key) {
  ossl_prov_free_key(ossl_x448_keymgmt_functions, key);
}

c_fn static int x4482text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 724, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ecx_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_x448_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))x4482text_import_object }, { 21, (void (*)(void))x4482text_free_object }, { 11, (void (*)(void))x4482text_encode }, { 0, ((void *)0) } };

c_proto static void * ml_kem_5122text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_5122text_free_object(void * arg0);

c_proto static int ml_kem_5122text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_5122text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ml_kem_512_keymgmt_functions, ctx, selection, params);
}

c_fn static void ml_kem_5122text_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_512_keymgmt_functions, key);
}

c_fn static int ml_kem_5122text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 728, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ml_kem_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_ml_kem_512_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))ml_kem_5122text_import_object }, { 21, (void (*)(void))ml_kem_5122text_free_object }, { 11, (void (*)(void))ml_kem_5122text_encode }, { 0, ((void *)0) } };

c_proto static void * ml_kem_7682text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_7682text_free_object(void * arg0);

c_proto static int ml_kem_7682text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_7682text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ml_kem_768_keymgmt_functions, ctx, selection, params);
}

c_fn static void ml_kem_7682text_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_768_keymgmt_functions, key);
}

c_fn static int ml_kem_7682text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 729, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ml_kem_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_ml_kem_768_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))ml_kem_7682text_import_object }, { 21, (void (*)(void))ml_kem_7682text_free_object }, { 11, (void (*)(void))ml_kem_7682text_encode }, { 0, ((void *)0) } };

c_proto static void * ml_kem_10242text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_kem_10242text_free_object(void * arg0);

c_proto static int ml_kem_10242text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_kem_10242text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ml_kem_1024_keymgmt_functions, ctx, selection, params);
}

c_fn static void ml_kem_10242text_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_kem_1024_keymgmt_functions, key);
}

c_fn static int ml_kem_10242text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 730, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ml_kem_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_ml_kem_1024_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))ml_kem_10242text_import_object }, { 21, (void (*)(void))ml_kem_10242text_free_object }, { 11, (void (*)(void))ml_kem_10242text_encode }, { 0, ((void *)0) } };

c_proto static void * rsa2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsa2text_free_object(void * arg0);

c_proto static int rsa2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsa2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_rsa_keymgmt_functions, ctx, selection, params);
}

c_fn static void rsa2text_free_object(void * key) {
  ossl_prov_free_key(ossl_rsa_keymgmt_functions, key);
}

c_fn static int rsa2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 732, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, rsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_rsa_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))rsa2text_import_object }, { 21, (void (*)(void))rsa2text_free_object }, { 11, (void (*)(void))rsa2text_encode }, { 0, ((void *)0) } };

c_proto static void * rsapss2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void rsapss2text_free_object(void * arg0);

c_proto static int rsapss2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * rsapss2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_rsapss_keymgmt_functions, ctx, selection, params);
}

c_fn static void rsapss2text_free_object(void * key) {
  ossl_prov_free_key(ossl_rsapss_keymgmt_functions, key);
}

c_fn static int rsapss2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 733, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, rsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_rsapss_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))rsapss2text_import_object }, { 21, (void (*)(void))rsapss2text_free_object }, { 11, (void (*)(void))rsapss2text_encode }, { 0, ((void *)0) } };

c_proto static void * ml_dsa_442text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_442text_free_object(void * arg0);

c_proto static int ml_dsa_442text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_442text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ml_dsa_44_keymgmt_functions, ctx, selection, params);
}

c_fn static void ml_dsa_442text_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_44_keymgmt_functions, key);
}

c_fn static int ml_dsa_442text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 736, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ml_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_ml_dsa_44_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))ml_dsa_442text_import_object }, { 21, (void (*)(void))ml_dsa_442text_free_object }, { 11, (void (*)(void))ml_dsa_442text_encode }, { 0, ((void *)0) } };

c_proto static void * ml_dsa_652text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_652text_free_object(void * arg0);

c_proto static int ml_dsa_652text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_652text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ml_dsa_65_keymgmt_functions, ctx, selection, params);
}

c_fn static void ml_dsa_652text_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_65_keymgmt_functions, key);
}

c_fn static int ml_dsa_652text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 737, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ml_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_ml_dsa_65_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))ml_dsa_652text_import_object }, { 21, (void (*)(void))ml_dsa_652text_free_object }, { 11, (void (*)(void))ml_dsa_652text_encode }, { 0, ((void *)0) } };

c_proto static void * ml_dsa_872text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void ml_dsa_872text_free_object(void * arg0);

c_proto static int ml_dsa_872text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * ml_dsa_872text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_ml_dsa_87_keymgmt_functions, ctx, selection, params);
}

c_fn static void ml_dsa_872text_free_object(void * key) {
  ossl_prov_free_key(ossl_ml_dsa_87_keymgmt_functions, key);
}

c_fn static int ml_dsa_872text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 738, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, ml_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_ml_dsa_87_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))ml_dsa_872text_import_object }, { 21, (void (*)(void))ml_dsa_872text_free_object }, { 11, (void (*)(void))ml_dsa_872text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_sha2_128s2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128s2text_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128s2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128s2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_sha2_128s2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128s2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 742, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128s_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_sha2_128s2text_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128s2text_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128s2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_sha2_128f2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_128f2text_free_object(void * arg0);

c_proto static int slh_dsa_sha2_128f2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_128f2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_sha2_128f2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_128f2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 743, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_128f_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_sha2_128f2text_import_object }, { 21, (void (*)(void))slh_dsa_sha2_128f2text_free_object }, { 11, (void (*)(void))slh_dsa_sha2_128f2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_sha2_192s2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192s2text_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192s2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192s2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_sha2_192s2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192s2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 744, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192s_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_sha2_192s2text_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192s2text_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192s2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_sha2_192f2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_192f2text_free_object(void * arg0);

c_proto static int slh_dsa_sha2_192f2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_192f2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_sha2_192f2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_192f2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 745, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_192f_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_sha2_192f2text_import_object }, { 21, (void (*)(void))slh_dsa_sha2_192f2text_free_object }, { 11, (void (*)(void))slh_dsa_sha2_192f2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_sha2_256s2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256s2text_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256s2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256s2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_sha2_256s2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256s2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 746, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256s_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_sha2_256s2text_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256s2text_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256s2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_sha2_256f2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_sha2_256f2text_free_object(void * arg0);

c_proto static int slh_dsa_sha2_256f2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_sha2_256f2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_sha2_256f2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_sha2_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_sha2_256f2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 747, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_sha2_256f_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_sha2_256f2text_import_object }, { 21, (void (*)(void))slh_dsa_sha2_256f2text_free_object }, { 11, (void (*)(void))slh_dsa_sha2_256f2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_shake_128s2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128s2text_free_object(void * arg0);

c_proto static int slh_dsa_shake_128s2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128s2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_shake_128s_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_shake_128s2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128s2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 748, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128s_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_shake_128s2text_import_object }, { 21, (void (*)(void))slh_dsa_shake_128s2text_free_object }, { 11, (void (*)(void))slh_dsa_shake_128s2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_shake_128f2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_128f2text_free_object(void * arg0);

c_proto static int slh_dsa_shake_128f2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_128f2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_shake_128f_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_shake_128f2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_128f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_128f2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 749, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_128f_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_shake_128f2text_import_object }, { 21, (void (*)(void))slh_dsa_shake_128f2text_free_object }, { 11, (void (*)(void))slh_dsa_shake_128f2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_shake_192s2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192s2text_free_object(void * arg0);

c_proto static int slh_dsa_shake_192s2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192s2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_shake_192s_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_shake_192s2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192s2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 750, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192s_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_shake_192s2text_import_object }, { 21, (void (*)(void))slh_dsa_shake_192s2text_free_object }, { 11, (void (*)(void))slh_dsa_shake_192s2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_shake_192f2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_192f2text_free_object(void * arg0);

c_proto static int slh_dsa_shake_192f2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_192f2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_shake_192f_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_shake_192f2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_192f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_192f2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 751, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_192f_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_shake_192f2text_import_object }, { 21, (void (*)(void))slh_dsa_shake_192f2text_free_object }, { 11, (void (*)(void))slh_dsa_shake_192f2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_shake_256s2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256s2text_free_object(void * arg0);

c_proto static int slh_dsa_shake_256s2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256s2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_shake_256s_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_shake_256s2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256s_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256s2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 752, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256s_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_shake_256s2text_import_object }, { 21, (void (*)(void))slh_dsa_shake_256s2text_free_object }, { 11, (void (*)(void))slh_dsa_shake_256s2text_encode }, { 0, ((void *)0) } };

c_proto static void * slh_dsa_shake_256f2text_import_object(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void slh_dsa_shake_256f2text_free_object(void * arg0);

c_proto static int slh_dsa_shake_256f2text_encode(void * arg0, OSSL_CORE_BIO * arg1, const void * arg2, const OSSL_PARAM * arg3, int arg4, OSSL_PASSPHRASE_CALLBACK * arg5, void * arg6);

c_fn static void * slh_dsa_shake_256f2text_import_object(void * ctx, int selection, const OSSL_PARAM * params) {
  return ossl_prov_import_key(ossl_slh_dsa_shake_256f_keymgmt_functions, ctx, selection, params);
}

c_fn static void slh_dsa_shake_256f2text_free_object(void * key) {
  ossl_prov_free_key(ossl_slh_dsa_shake_256f_keymgmt_functions, key);
}

c_fn static int slh_dsa_shake_256f2text_encode(void * vctx, OSSL_CORE_BIO * cout, const void * key, const OSSL_PARAM * key_abstract, int selection, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  if (key_abstract != ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/encode_decode/encode_key2text.c", 753, __func__), ERR_set_error)((57), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return key2text_encode(vctx, key, selection, cout, slh_dsa_to_text, cb, cbarg);
}

c_global const OSSL_DISPATCH ossl_slh_dsa_shake_256f_to_text_encoder_functions[6] = { { 1, (void (*)(void))key2text_newctx }, { 2, (void (*)(void))key2text_freectx }, { 20, (void (*)(void))slh_dsa_shake_256f2text_import_object }, { 21, (void (*)(void))slh_dsa_shake_256f2text_free_object }, { 11, (void (*)(void))slh_dsa_shake_256f2text_encode }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsEncodeDecode.EncodeKey2text
