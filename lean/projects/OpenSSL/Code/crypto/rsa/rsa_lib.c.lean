import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaLib

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct stack_st_BIGNUM;

c_fwd struct stack_st_BIGNUM_const;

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

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_oaep_digest;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_oaep_digest_props;

c_global extern const char *const OSSL_ASYM_CIPHER_PARAM_oaep_label;

c_global extern const char *const OSSL_PKEY_PARAM_mgf1_digest;

c_global extern const char *const OSSL_PKEY_PARAM_mgf1_properties;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_bits;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_digest;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_digest_props;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_primes;

c_global extern const char *const OSSL_SIGNATURE_PARAM_pss_saltlen;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto void BN_clear_free(BIGNUM * a);

c_proto void BN_free(BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_ptr(const char * key, void * * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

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

c_proto int EVP_PKEY_CTX_is_a(EVP_PKEY_CTX * ctx, const char * keytype);

c_proto int EVP_PKEY_CTX_get_params(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto int EVP_PKEY_CTX_ctrl(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, int p1, void * p2);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_public_bn_free(BIGNUM * bn) {
  BN_free(bn);
}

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

c_proto int evp_pkey_ctx_set_params_strict(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto int evp_pkey_ctx_get_params_strict(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto const char * evp_pkey_type2name(int type);

c_proto extern int RSA_set0_factors(RSA * r, BIGNUM * p, BIGNUM * q);

c_proto extern int RSA_set0_crt_params(RSA * r, BIGNUM * dmp1, BIGNUM * dmq1, BIGNUM * iqmp);

c_proto extern int RSA_get_multi_prime_extra_count(const RSA * r);

c_proto extern const BIGNUM * RSA_get0_n(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_d(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_p(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_q(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_dmp1(const RSA * r);

c_proto extern const BIGNUM * RSA_get0_dmq1(const RSA * r);

c_proto extern const BIGNUM * RSA_get0_iqmp(const RSA * r);

c_proto extern void RSA_free(RSA * r);

c_proto extern const RSA_METHOD * RSA_get_default_method(void);

c_proto int RSA_pkey_ctx_ctrl(EVP_PKEY_CTX * ctx, int optype, int cmd, int p1, void * p2);

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

c_proto extern void RSA_PSS_PARAMS_free(RSA_PSS_PARAMS * a);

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

c_proto int ossl_rsa_get0_all_params(RSA * r, struct stack_st_BIGNUM_const * primes, struct stack_st_BIGNUM_const * exps, struct stack_st_BIGNUM_const * coeffs);

c_proto uint16_t ossl_ifc_ffc_compute_security_bits(int n);

c_struct rsa_prime_info_st {
  BIGNUM * r;
  BIGNUM * d;
  BIGNUM * t;
  BIGNUM * pp;
  BN_MONT_CTX * m;
};

c_typedef struct rsa_prime_info_st RSA_PRIME_INFO;

c_fwd struct stack_st_RSA_PRIME_INFO;

c_typedef int (*sk_RSA_PRIME_INFO_compfunc)(const RSA_PRIME_INFO *const *, const RSA_PRIME_INFO *const *);

c_typedef void (*sk_RSA_PRIME_INFO_freefunc)(RSA_PRIME_INFO *);

c_typedef RSA_PRIME_INFO * (*sk_RSA_PRIME_INFO_copyfunc)(const RSA_PRIME_INFO *);

c_fn static inline void sk_RSA_PRIME_INFO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_RSA_PRIME_INFO_freefunc freefunc = (sk_RSA_PRIME_INFO_freefunc)freefunc_arg;
  freefunc((RSA_PRIME_INFO *)ptr);
}

c_fn static inline void * sk_RSA_PRIME_INFO_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_RSA_PRIME_INFO_copyfunc copyfunc = (sk_RSA_PRIME_INFO_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const RSA_PRIME_INFO *)ptr);
}

c_fn static inline int sk_RSA_PRIME_INFO_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const RSA_PRIME_INFO *const *, const RSA_PRIME_INFO *const *) = (int (*)(const RSA_PRIME_INFO *const *, const RSA_PRIME_INFO *const *))(cmp);
  const RSA_PRIME_INFO *const * at = (const RSA_PRIME_INFO *const *)a;
  const RSA_PRIME_INFO *const * bt = (const RSA_PRIME_INFO *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_RSA_PRIME_INFO_num(const struct stack_st_RSA_PRIME_INFO * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline RSA_PRIME_INFO * sk_RSA_PRIME_INFO_value(const struct stack_st_RSA_PRIME_INFO * sk, int idx) {
  return (RSA_PRIME_INFO *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_RSA_PRIME_INFO * sk_RSA_PRIME_INFO_new_reserve(sk_RSA_PRIME_INFO_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_RSA_PRIME_INFO_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_RSA_PRIME_INFO_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_RSA_PRIME_INFO_copyfunc_thunk);
  return (struct stack_st_RSA_PRIME_INFO *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_RSA_PRIME_INFO_push(struct stack_st_RSA_PRIME_INFO * sk, RSA_PRIME_INFO * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_RSA_PRIME_INFO_pop_free(struct stack_st_RSA_PRIME_INFO * sk, sk_RSA_PRIME_INFO_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_RSA_PRIME_INFO_freefunc_thunk;
  sk = (struct stack_st_RSA_PRIME_INFO *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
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

c_proto void ossl_rsa_multip_info_free_ex(RSA_PRIME_INFO * pinfo);

c_proto void ossl_rsa_multip_info_free(RSA_PRIME_INFO * pinfo);

c_proto RSA_PRIME_INFO * ossl_rsa_multip_info_new(void);

c_proto int ossl_rsa_multip_calc_product(RSA * rsa);

c_proto int ossl_rsa_multip_cap(int bits);

c_proto void ossl_rsa_free_blinding(RSA * rsa);

c_proto void * ossl_rsa_alloc_blinding(void);

c_proto static RSA * rsa_new_intern(OSSL_LIB_CTX * libctx);

c_fn RSA * RSA_new(void) {
  return rsa_new_intern(((void *)0));
}

c_fn const RSA_METHOD * RSA_get_method(const RSA * rsa) {
  return rsa->meth;
}

c_fn int RSA_set_method(RSA * rsa, const RSA_METHOD * meth) {
  const RSA_METHOD * mtmp;
  mtmp = rsa->meth;
  if (mtmp->finish)
    mtmp->finish(rsa);
  rsa->meth = meth;
  if (meth->init)
    meth->init(rsa);
  return 1;
}

c_fn RSA * RSA_new_method(ENGINE * engine) {
  if (!__builtin_expect(!!((engine == ((void *)0)) != 0), 1))
    return ((void *)0);
  return rsa_new_intern(((void *)0));
}

c_fn RSA * ossl_rsa_new_with_ctx(OSSL_LIB_CTX * libctx) {
  return rsa_new_intern(libctx);
}

c_fn static RSA * rsa_new_intern(OSSL_LIB_CTX * libctx) {
  RSA * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/rsa/rsa_lib.c", 75);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->lock = CRYPTO_THREAD_lock_new();
  if (ret->lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_lib.c", 82, __func__), ERR_set_error)((4), ((15 | (2 << 18L))), ((void *)0));
    CRYPTO_free(ret, "crypto/rsa/rsa_lib.c", 83);
    return ((void *)0);
  }
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    CRYPTO_THREAD_lock_free(ret->lock);
    CRYPTO_free(ret, "crypto/rsa/rsa_lib.c", 89);
    return ((void *)0);
  }
  ret->blindings_sa = ossl_rsa_alloc_blinding();
  if (ret->blindings_sa == ((void *)0))
    goto err;
  ret->libctx = libctx;
  ret->meth = RSA_get_default_method();
  ret->flags = ret->meth->flags & ~1024;
  if (!CRYPTO_new_ex_data(9, ret, &ret->ex_data)) {
    goto err;
  }
  if ((ret->meth->init != ((void *)0)) && !ret->meth->init(ret)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_lib.c", 107, __func__), ERR_set_error)((4), ((261 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  return ret;
  err:
  RSA_free(ret);
  return ((void *)0);
}

c_fn void RSA_free(RSA * r) {
  int i;
  if (r == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&r->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  if (r->meth != ((void *)0) && r->meth->finish != ((void *)0))
    r->meth->finish(r);
  CRYPTO_free_ex_data(9, r, &r->ex_data);
  CRYPTO_THREAD_lock_free(r->lock);
  CRYPTO_FREE_REF(&r->references);
  ossl_public_bn_free(r->n);
  ossl_public_bn_free(r->e);
  BN_clear_free(r->d);
  BN_clear_free(r->p);
  BN_clear_free(r->q);
  BN_clear_free(r->dmp1);
  BN_clear_free(r->dmq1);
  BN_clear_free(r->iqmp);
  RSA_PSS_PARAMS_free(r->pss);
  sk_RSA_PRIME_INFO_pop_free(r->prime_infos, ossl_rsa_multip_info_free);
  ossl_rsa_free_blinding(r);
  CRYPTO_free(r, "crypto/rsa/rsa_lib.c", 159);
}

c_fn int RSA_up_ref(RSA * r) {
  int i;
  if (!CRYPTO_UP_REF(&r->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return i > 1 ? 1 : 0;
}

c_fn OSSL_LIB_CTX * ossl_rsa_get0_libctx(RSA * r) {
  return r->libctx;
}

c_fn void ossl_rsa_set0_libctx(RSA * r, OSSL_LIB_CTX * libctx) {
  r->libctx = libctx;
}

c_fn int RSA_set_ex_data(RSA * r, int idx, void * arg) {
  return CRYPTO_set_ex_data(&r->ex_data, idx, arg);
}

c_fn void * RSA_get_ex_data(const RSA * r, int idx) {
  return CRYPTO_get_ex_data(&r->ex_data, idx);
}

c_global static const unsigned int scale = 1 << 18;

c_global static const unsigned int cbrt_scale = 1 << (2 * 18 / 3);

c_global static const unsigned int log_2 = 181704;

c_global static const unsigned int log_e = 378193;

c_global static const unsigned int c1_923 = 504102;

c_global static const unsigned int c4_690 = 1229455;

c_fn static inline uint64_t mul2(uint64_t a, uint64_t b) {
  return a * b / scale;
}

c_fn static uint64_t icbrt64(uint64_t x) {
  uint64_t r = 0;
  uint64_t b;
  int s;
  for (s = 63; s >= 0; s -= 3) {
    r <<= 1;
    b = 3 * r * (r + 1) + 1;
    if ((x >> s) >= b) {
      x -= b << s;
      r++;
    }
  }
  return r * cbrt_scale;
}

c_fn static uint32_t ilog_e(uint64_t v) {
  uint32_t i;
  uint32_t r = 0;
  while (v >= 2 * scale) {
    v >>= 1;
    r += scale;
  }
  for (i = scale / 2; i != 0; i /= 2) {
    v = mul2(v, v);
    if (v >= 2 * scale) {
      v >>= 1;
      r += i;
    }
  }
  r = (r * (uint64_t)scale) / log_e;
  return r;
}

c_fn uint16_t ossl_ifc_ffc_compute_security_bits(int n) {
  uint64_t x;
  uint32_t lx;
  uint16_t y;
  uint16_t cap;
  switch (n) {
  case 2048:
    return 112;
  case 3072:
    return 128;
  case 4096:
    return 152;
  case 6144:
    return 176;
  case 7680:
    return 192;
  case 8192:
    return 200;
  case 15360:
    return 256;
  }
  if (n >= 687737)
    return 1200;
  if (n < 8)
    return 0;
  if (n <= 7680)
    cap = 192;
  else
    if (n <= 15360)
      cap = 256;
    else
      cap = 1200;
  x = n * (uint64_t)log_2;
  lx = ilog_e(x);
  y = (uint16_t)((mul2(c1_923, icbrt64(mul2(mul2(x, lx), lx))) - c4_690) / log_2);
  y = (y + 4) & ~7;
  if (y > cap)
    y = cap;
  return y;
}

c_fn int RSA_security_bits(const RSA * rsa) {
  int bits = BN_num_bits(rsa->n);
  if (rsa->version == 1) {
    int ex_primes = sk_RSA_PRIME_INFO_num(rsa->prime_infos);
    if (ex_primes <= 0 || (ex_primes + 2) > ossl_rsa_multip_cap(bits))
      return 0;
  }
  return ossl_ifc_ffc_compute_security_bits(bits);
}

c_fn int RSA_set0_key(RSA * r, BIGNUM * n, BIGNUM * e, BIGNUM * d) {
  if ((r->n == ((void *)0) && n == ((void *)0)) || (r->e == ((void *)0) && e == ((void *)0)))
    return 0;
  if (n != ((void *)0)) {
    ossl_public_bn_free(r->n);
    r->n = n;
  }
  if (e != ((void *)0)) {
    ossl_public_bn_free(r->e);
    r->e = e;
  }
  if (d != ((void *)0)) {
    BN_clear_free(r->d);
    r->d = d;
    BN_set_flags(r->d, 4);
  }
  r->dirty_cnt++;
  return 1;
}

c_fn int RSA_set0_factors(RSA * r, BIGNUM * p, BIGNUM * q) {
  if ((r->p == ((void *)0) && p == ((void *)0)) || (r->q == ((void *)0) && q == ((void *)0)))
    return 0;
  if (p != ((void *)0)) {
    BN_clear_free(r->p);
    r->p = p;
    BN_set_flags(r->p, 4);
  }
  if (q != ((void *)0)) {
    BN_clear_free(r->q);
    r->q = q;
    BN_set_flags(r->q, 4);
  }
  r->dirty_cnt++;
  return 1;
}

c_fn int RSA_set0_crt_params(RSA * r, BIGNUM * dmp1, BIGNUM * dmq1, BIGNUM * iqmp) {
  if ((r->dmp1 == ((void *)0) && dmp1 == ((void *)0)) || (r->dmq1 == ((void *)0) && dmq1 == ((void *)0)) || (r->iqmp == ((void *)0) && iqmp == ((void *)0)))
    return 0;
  if (dmp1 != ((void *)0)) {
    BN_clear_free(r->dmp1);
    r->dmp1 = dmp1;
    BN_set_flags(r->dmp1, 4);
  }
  if (dmq1 != ((void *)0)) {
    BN_clear_free(r->dmq1);
    r->dmq1 = dmq1;
    BN_set_flags(r->dmq1, 4);
  }
  if (iqmp != ((void *)0)) {
    BN_clear_free(r->iqmp);
    r->iqmp = iqmp;
    BN_set_flags(r->iqmp, 4);
  }
  r->dirty_cnt++;
  return 1;
}

c_fn int RSA_set0_multi_prime_params(RSA * r, BIGNUM * * primes, BIGNUM * * exps, BIGNUM * * coeffs, int pnum) {
  struct stack_st_RSA_PRIME_INFO * prime_infos;
  struct stack_st_RSA_PRIME_INFO * old = ((void *)0);
  RSA_PRIME_INFO * pinfo;
  int i;
  if (primes == ((void *)0) || exps == ((void *)0) || coeffs == ((void *)0) || pnum == 0)
    return 0;
  prime_infos = sk_RSA_PRIME_INFO_new_reserve(((void *)0), pnum);
  if (prime_infos == ((void *)0))
    return 0;
  if (r->prime_infos != ((void *)0))
    old = r->prime_infos;
  for (i = 0; i < pnum; i++) {
    pinfo = ossl_rsa_multip_info_new();
    if (pinfo == ((void *)0))
      goto err;
    if (primes[i] != ((void *)0) && exps[i] != ((void *)0) && coeffs[i] != ((void *)0)) {
      BN_clear_free(pinfo->r);
      BN_clear_free(pinfo->d);
      BN_clear_free(pinfo->t);
      pinfo->r = primes[i];
      pinfo->d = exps[i];
      pinfo->t = coeffs[i];
      BN_set_flags(pinfo->r, 4);
      BN_set_flags(pinfo->d, 4);
      BN_set_flags(pinfo->t, 4);
    } else {
      ossl_rsa_multip_info_free(pinfo);
      goto err;
    }
    (void)sk_RSA_PRIME_INFO_push(prime_infos, pinfo);
  }
  r->prime_infos = prime_infos;
  if (!ossl_rsa_multip_calc_product(r)) {
    r->prime_infos = old;
    goto err;
  }
  if (old != ((void *)0)) {
    sk_RSA_PRIME_INFO_pop_free(old, ossl_rsa_multip_info_free);
  }
  r->version = 1;
  r->dirty_cnt++;
  return 1;
  err:
  sk_RSA_PRIME_INFO_pop_free(prime_infos, ossl_rsa_multip_info_free_ex);
  return 0;
}

c_fn void RSA_get0_key(const RSA * r, const BIGNUM * * n, const BIGNUM * * e, const BIGNUM * * d) {
  if (n != ((void *)0))
    *n = r->n;
  if (e != ((void *)0))
    *e = r->e;
  if (d != ((void *)0))
    *d = r->d;
}

c_fn void RSA_get0_factors(const RSA * r, const BIGNUM * * p, const BIGNUM * * q) {
  if (p != ((void *)0))
    *p = r->p;
  if (q != ((void *)0))
    *q = r->q;
}

c_fn int RSA_get_multi_prime_extra_count(const RSA * r) {
  int pnum;
  pnum = sk_RSA_PRIME_INFO_num(r->prime_infos);
  if (pnum <= 0)
    pnum = 0;
  return pnum;
}

c_fn int RSA_get0_multi_prime_factors(const RSA * r, const BIGNUM * * primes) {
  int pnum;
  int i;
  RSA_PRIME_INFO * pinfo;
  if ((pnum = RSA_get_multi_prime_extra_count(r)) == 0)
    return 0;
  for (i = 0; i < pnum; i++) {
    pinfo = sk_RSA_PRIME_INFO_value(r->prime_infos, i);
    primes[i] = pinfo->r;
  }
  return 1;
}

c_fn void RSA_get0_crt_params(const RSA * r, const BIGNUM * * dmp1, const BIGNUM * * dmq1, const BIGNUM * * iqmp) {
  if (dmp1 != ((void *)0))
    *dmp1 = r->dmp1;
  if (dmq1 != ((void *)0))
    *dmq1 = r->dmq1;
  if (iqmp != ((void *)0))
    *iqmp = r->iqmp;
}

c_fn int RSA_get0_multi_prime_crt_params(const RSA * r, const BIGNUM * * exps, const BIGNUM * * coeffs) {
  int pnum;
  if ((pnum = RSA_get_multi_prime_extra_count(r)) == 0)
    return 0;
  if (exps != ((void *)0) || coeffs != ((void *)0)) {
    RSA_PRIME_INFO * pinfo;
    int i;
    for (i = 0; i < pnum; i++) {
      pinfo = sk_RSA_PRIME_INFO_value(r->prime_infos, i);
      if (exps != ((void *)0))
        exps[i] = pinfo->d;
      if (coeffs != ((void *)0))
        coeffs[i] = pinfo->t;
    }
  }
  return 1;
}

c_fn const BIGNUM * RSA_get0_n(const RSA * r) {
  return r->n;
}

c_fn const BIGNUM * RSA_get0_e(const RSA * r) {
  return r->e;
}

c_fn const BIGNUM * RSA_get0_d(const RSA * r) {
  return r->d;
}

c_fn const BIGNUM * RSA_get0_p(const RSA * r) {
  return r->p;
}

c_fn const BIGNUM * RSA_get0_q(const RSA * r) {
  return r->q;
}

c_fn const BIGNUM * RSA_get0_dmp1(const RSA * r) {
  return r->dmp1;
}

c_fn const BIGNUM * RSA_get0_dmq1(const RSA * r) {
  return r->dmq1;
}

c_fn const BIGNUM * RSA_get0_iqmp(const RSA * r) {
  return r->iqmp;
}

c_fn const RSA_PSS_PARAMS * RSA_get0_pss_params(const RSA * r) {
  return r->pss;
}

c_fn int ossl_rsa_set0_pss_params(RSA * r, RSA_PSS_PARAMS * pss) {
  RSA_PSS_PARAMS_free(r->pss);
  r->pss = pss;
  return 1;
}

c_fn RSA_PSS_PARAMS_30 * ossl_rsa_get0_pss_params_30(RSA * r) {
  return &r->pss_params;
}

c_fn void RSA_clear_flags(RSA * r, int flags) {
  r->flags &= ~flags;
}

c_fn int RSA_test_flags(const RSA * r, int flags) {
  return r->flags & flags;
}

c_fn void RSA_set_flags(RSA * r, int flags) {
  r->flags |= flags;
}

c_fn int RSA_get_version(RSA * r) {
  return r->version;
}

c_fn int RSA_pkey_ctx_ctrl(EVP_PKEY_CTX * ctx, int optype, int cmd, int p1, void * p2) {
  if (ctx == ((void *)0) || (ctx->legacy_keytype != 6 && ctx->legacy_keytype != 912))
    return -1;
  return EVP_PKEY_CTX_ctrl(ctx, -1, optype, cmd, p1, p2);
}

c_fwd struct stack_st_BIGNUM;

c_typedef int (*sk_BIGNUM_compfunc)(const BIGNUM *const *, const BIGNUM *const *);

c_typedef void (*sk_BIGNUM_freefunc)(BIGNUM *);

c_typedef BIGNUM * (*sk_BIGNUM_copyfunc)(const BIGNUM *);

c_fn static inline void sk_BIGNUM_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_BIGNUM_freefunc freefunc = (sk_BIGNUM_freefunc)freefunc_arg;
  freefunc((BIGNUM *)ptr);
}

c_fn static inline void * sk_BIGNUM_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_BIGNUM_copyfunc copyfunc = (sk_BIGNUM_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const BIGNUM *)ptr);
}

c_fn static inline int sk_BIGNUM_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const BIGNUM *const *, const BIGNUM *const *) = (int (*)(const BIGNUM *const *, const BIGNUM *const *))(cmp);
  const BIGNUM *const * at = (const BIGNUM *const *)a;
  const BIGNUM *const * bt = (const BIGNUM *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_num(const struct stack_st_BIGNUM * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline BIGNUM * sk_BIGNUM_value(const struct stack_st_BIGNUM * sk, int idx) {
  return (BIGNUM *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM * sk_BIGNUM_new(sk_BIGNUM_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_copyfunc_thunk);
  return (struct stack_st_BIGNUM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM * sk_BIGNUM_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_copyfunc_thunk);
  return (struct stack_st_BIGNUM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM * sk_BIGNUM_new_reserve(sk_BIGNUM_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_copyfunc_thunk);
  return (struct stack_st_BIGNUM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_reserve(struct stack_st_BIGNUM * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_free(struct stack_st_BIGNUM * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_zero(struct stack_st_BIGNUM * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline BIGNUM * sk_BIGNUM_delete(struct stack_st_BIGNUM * sk, int i) {
  return (BIGNUM *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline BIGNUM * sk_BIGNUM_delete_ptr(struct stack_st_BIGNUM * sk, BIGNUM * ptr) {
  return (BIGNUM *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_push(struct stack_st_BIGNUM * sk, BIGNUM * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_unshift(struct stack_st_BIGNUM * sk, BIGNUM * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline BIGNUM * sk_BIGNUM_pop(struct stack_st_BIGNUM * sk) {
  return (BIGNUM *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline BIGNUM * sk_BIGNUM_shift(struct stack_st_BIGNUM * sk) {
  return (BIGNUM *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_pop_free(struct stack_st_BIGNUM * sk, sk_BIGNUM_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_freefunc_thunk;
  sk = (struct stack_st_BIGNUM *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_insert(struct stack_st_BIGNUM * sk, BIGNUM * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline BIGNUM * sk_BIGNUM_set(struct stack_st_BIGNUM * sk, int idx, BIGNUM * ptr) {
  return (BIGNUM *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_find(const struct stack_st_BIGNUM * sk, BIGNUM * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_find_ex(const struct stack_st_BIGNUM * sk, BIGNUM * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_find_all(const struct stack_st_BIGNUM * sk, BIGNUM * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_BIGNUM_sort(struct stack_st_BIGNUM * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_BIGNUM_is_sorted(const struct stack_st_BIGNUM * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM * sk_BIGNUM_dup(const struct stack_st_BIGNUM * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_copyfunc_thunk);
  return (struct stack_st_BIGNUM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_BIGNUM * sk_BIGNUM_deep_copy(const struct stack_st_BIGNUM * sk, sk_BIGNUM_copyfunc copyfunc, sk_BIGNUM_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_BIGNUM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_BIGNUM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_BIGNUM_copyfunc_thunk);
  return (struct stack_st_BIGNUM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_BIGNUM_compfunc sk_BIGNUM_set_cmp_func(struct stack_st_BIGNUM * sk, sk_BIGNUM_compfunc compare) {
  return (sk_BIGNUM_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn int ossl_rsa_set0_all_params(RSA * r, struct stack_st_BIGNUM * primes, struct stack_st_BIGNUM * exps, struct stack_st_BIGNUM * coeffs) {
  struct stack_st_RSA_PRIME_INFO * prime_infos;
  struct stack_st_RSA_PRIME_INFO * old_infos = ((void *)0);
  int pnum;
  if (primes == ((void *)0) || exps == ((void *)0) || coeffs == ((void *)0))
    return 0;
  pnum = sk_BIGNUM_num(primes);
  if (pnum < 2)
    return 0;
  if (!RSA_set0_factors(r, sk_BIGNUM_value(primes, 0), sk_BIGNUM_value(primes, 1)))
    return 0;
  sk_BIGNUM_delete(primes, 0);
  sk_BIGNUM_delete(primes, 0);
  if (pnum == sk_BIGNUM_num(exps) && pnum == sk_BIGNUM_num(coeffs) + 1) {
    if (!RSA_set0_crt_params(r, sk_BIGNUM_value(exps, 0), sk_BIGNUM_value(exps, 1), sk_BIGNUM_value(coeffs, 0)))
      return 0;
    sk_BIGNUM_delete(exps, 0);
    sk_BIGNUM_delete(exps, 0);
    sk_BIGNUM_delete(coeffs, 0);
  }
  old_infos = r->prime_infos;
  if (pnum > 2) {
    int i;
    prime_infos = sk_RSA_PRIME_INFO_new_reserve(((void *)0), pnum);
    if (prime_infos == ((void *)0))
      return 0;
    for (i = 2; i < pnum; i++) {
      BIGNUM * prime = sk_BIGNUM_pop(primes);
      BIGNUM * exp = sk_BIGNUM_pop(exps);
      BIGNUM * coeff = sk_BIGNUM_pop(coeffs);
      RSA_PRIME_INFO * pinfo = ((void *)0);
      if (!__builtin_expect(!!((prime != ((void *)0) && exp != ((void *)0) && coeff != ((void *)0)) != 0), 1))
        goto err;
      if ((pinfo = CRYPTO_zalloc((sizeof((*pinfo))), "crypto/rsa/rsa_lib.c", 791)) == ((void *)0))
        goto err;
      pinfo->r = prime;
      pinfo->d = exp;
      pinfo->t = coeff;
      BN_set_flags(pinfo->r, 4);
      BN_set_flags(pinfo->d, 4);
      BN_set_flags(pinfo->t, 4);
      (void)sk_RSA_PRIME_INFO_push(prime_infos, pinfo);
    }
    r->prime_infos = prime_infos;
    if (!ossl_rsa_multip_calc_product(r)) {
      r->prime_infos = old_infos;
      goto err;
    }
  }
  if (old_infos != ((void *)0)) {
    sk_RSA_PRIME_INFO_pop_free(old_infos, ossl_rsa_multip_info_free);
  }
  r->version = pnum > 2 ? 1 : 0;
  r->dirty_cnt++;
  return 1;
  err:
  sk_RSA_PRIME_INFO_pop_free(prime_infos, ossl_rsa_multip_info_free_ex);
  return 0;
}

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

c_fn int ossl_rsa_get0_all_params(RSA * r, struct stack_st_BIGNUM_const * primes, struct stack_st_BIGNUM_const * exps, struct stack_st_BIGNUM_const * coeffs) {
  RSA_PRIME_INFO * pinfo;
  int i;
  int pnum;
  if (r == ((void *)0))
    return 0;
  if (RSA_get0_p(r) == ((void *)0))
    return 1;
  sk_BIGNUM_const_push(primes, RSA_get0_p(r));
  sk_BIGNUM_const_push(primes, RSA_get0_q(r));
  sk_BIGNUM_const_push(exps, RSA_get0_dmp1(r));
  sk_BIGNUM_const_push(exps, RSA_get0_dmq1(r));
  sk_BIGNUM_const_push(coeffs, RSA_get0_iqmp(r));
  pnum = RSA_get_multi_prime_extra_count(r);
  for (i = 0; i < pnum; i++) {
    pinfo = sk_RSA_PRIME_INFO_value(r->prime_infos, i);
    sk_BIGNUM_const_push(primes, pinfo->r);
    sk_BIGNUM_const_push(exps, pinfo->d);
    sk_BIGNUM_const_push(coeffs, pinfo->t);
  }
  return 1;
}

c_fn int ossl_rsa_check_factors(RSA * r) {
  int valid = 0;
  int n;
  int i;
  int bits;
  struct stack_st_BIGNUM_const * factors = sk_BIGNUM_const_new_null();
  struct stack_st_BIGNUM_const * exps = sk_BIGNUM_const_new_null();
  struct stack_st_BIGNUM_const * coeffs = sk_BIGNUM_const_new_null();
  if (factors == ((void *)0) || exps == ((void *)0) || coeffs == ((void *)0))
    goto done;
  ossl_rsa_get0_all_params(r, factors, exps, coeffs);
  n = (((RSA_get0_n(r)) == ((void *)0)) ? 0 : BN_num_bits((RSA_get0_n(r))));
  if ((((RSA_get0_d(r)) == ((void *)0)) ? 0 : BN_num_bits((RSA_get0_d(r)))) > n)
    goto done;
  for (i = 0; i < sk_BIGNUM_const_num(exps); i++) {
    bits = (((sk_BIGNUM_const_value(exps, i)) == ((void *)0)) ? 0 : BN_num_bits((sk_BIGNUM_const_value(exps, i))));
    if (bits > n)
      goto done;
  }
  for (i = 0; i < sk_BIGNUM_const_num(factors); i++) {
    bits = (((sk_BIGNUM_const_value(factors, i)) == ((void *)0)) ? 0 : BN_num_bits((sk_BIGNUM_const_value(factors, i))));
    if (bits > n)
      goto done;
  }
  for (i = 0; i < sk_BIGNUM_const_num(coeffs); i++) {
    bits = (((sk_BIGNUM_const_value(coeffs, i)) == ((void *)0)) ? 0 : BN_num_bits((sk_BIGNUM_const_value(coeffs, i))));
    if (bits > n)
      goto done;
  }
  valid = 1;
  done:
  sk_BIGNUM_const_free(factors);
  sk_BIGNUM_const_free(exps);
  sk_BIGNUM_const_free(coeffs);
  return valid;
}

c_fn static int int_set_rsa_md_name(EVP_PKEY_CTX * ctx, int keytype, int optype, const char * mdkey, const char * mdname, const char * propkey, const char * mdprops) {
  OSSL_PARAM params[3];
  OSSL_PARAM * p = params;
  if (ctx == ((void *)0) || mdname == ((void *)0) || (ctx->operation & optype) == 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_lib.c", 937, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  switch (keytype) {
  case -1:
    if (!EVP_PKEY_CTX_is_a(ctx, "RSA") && !EVP_PKEY_CTX_is_a(ctx, "RSA-PSS"))
      return -1;
  break;
  default:
    if (!EVP_PKEY_CTX_is_a(ctx, evp_pkey_type2name(keytype)))
      return -1;
  break;
  }
  *p++ = OSSL_PARAM_construct_utf8_string(mdkey, (char *)mdname, 0);
  if ((!((ctx)->keymgmt == ((void *)0))) && mdprops != ((void *)0)) {
    *p++ = OSSL_PARAM_construct_utf8_string(propkey, (char *)mdprops, 0);
  }
  *p++ = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, params);
}

c_fn static int int_get_rsa_md_name(EVP_PKEY_CTX * ctx, int keytype, int optype, const char * mdkey, char * mdname, size_t mdnamesize) {
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  if (ctx == ((void *)0) || mdname == ((void *)0) || (ctx->operation & optype) == 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_lib.c", 977, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  switch (keytype) {
  case -1:
    if (!EVP_PKEY_CTX_is_a(ctx, "RSA") && !EVP_PKEY_CTX_is_a(ctx, "RSA-PSS"))
      return -1;
  break;
  default:
    if (!EVP_PKEY_CTX_is_a(ctx, evp_pkey_type2name(keytype)))
      return -1;
  break;
  }
  *p++ = OSSL_PARAM_construct_utf8_string(mdkey, (char *)mdname, mdnamesize);
  *p++ = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_get_params_strict(ctx, params);
}

c_fn int EVP_PKEY_CTX_set_rsa_padding(EVP_PKEY_CTX * ctx, int pad_mode) {
  return RSA_pkey_ctx_ctrl(ctx, -1, (4096 + 1), pad_mode, ((void *)0));
}

c_fn int EVP_PKEY_CTX_get_rsa_padding(EVP_PKEY_CTX * ctx, int * pad_mode) {
  return RSA_pkey_ctx_ctrl(ctx, -1, (4096 + 6), 0, pad_mode);
}

c_fn int EVP_PKEY_CTX_set_rsa_pss_keygen_md(EVP_PKEY_CTX * ctx, const EVP_MD * md) {
  return EVP_PKEY_CTX_ctrl(ctx, 912, (1 << 2), 1, 0, (void *)(md));
}

c_fn int EVP_PKEY_CTX_set_rsa_pss_keygen_md_name(EVP_PKEY_CTX * ctx, const char * mdname, const char * mdprops) {
  return int_set_rsa_md_name(ctx, 912, (1 << 2), OSSL_PKEY_PARAM_rsa_digest, mdname, OSSL_PKEY_PARAM_rsa_digest_props, mdprops);
}

c_fn int EVP_PKEY_CTX_set_rsa_oaep_md(EVP_PKEY_CTX * ctx, const EVP_MD * md) {
  if (!EVP_PKEY_CTX_is_a(ctx, "RSA"))
    return -1;
  return EVP_PKEY_CTX_ctrl(ctx, 6, ((1 << 9) | (1 << 10)), (4096 + 9), 0, (void *)(md));
}

c_fn int EVP_PKEY_CTX_set_rsa_oaep_md_name(EVP_PKEY_CTX * ctx, const char * mdname, const char * mdprops) {
  return int_set_rsa_md_name(ctx, 6, ((1 << 9) | (1 << 10)), OSSL_ASYM_CIPHER_PARAM_oaep_digest, mdname, OSSL_ASYM_CIPHER_PARAM_oaep_digest_props, mdprops);
}

c_fn int EVP_PKEY_CTX_get_rsa_oaep_md_name(EVP_PKEY_CTX * ctx, char * name, size_t namesize) {
  return int_get_rsa_md_name(ctx, 6, ((1 << 9) | (1 << 10)), OSSL_ASYM_CIPHER_PARAM_oaep_digest, name, namesize);
}

c_fn int EVP_PKEY_CTX_get_rsa_oaep_md(EVP_PKEY_CTX * ctx, const EVP_MD * * md) {
  if (!EVP_PKEY_CTX_is_a(ctx, "RSA"))
    return -1;
  return EVP_PKEY_CTX_ctrl(ctx, 6, ((1 << 9) | (1 << 10)), (4096 + 11), 0, (void *)md);
}

c_fn int EVP_PKEY_CTX_set_rsa_mgf1_md(EVP_PKEY_CTX * ctx, const EVP_MD * md) {
  return RSA_pkey_ctx_ctrl(ctx, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)) | ((1 << 9) | (1 << 10)), (4096 + 5), 0, (void *)(md));
}

c_fn int EVP_PKEY_CTX_set_rsa_mgf1_md_name(EVP_PKEY_CTX * ctx, const char * mdname, const char * mdprops) {
  return int_set_rsa_md_name(ctx, -1, ((1 << 9) | (1 << 10)) | ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), OSSL_PKEY_PARAM_mgf1_digest, mdname, OSSL_PKEY_PARAM_mgf1_properties, mdprops);
}

c_fn int EVP_PKEY_CTX_get_rsa_mgf1_md_name(EVP_PKEY_CTX * ctx, char * name, size_t namesize) {
  return int_get_rsa_md_name(ctx, -1, ((1 << 9) | (1 << 10)) | ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), OSSL_PKEY_PARAM_mgf1_digest, name, namesize);
}

c_fn int EVP_PKEY_CTX_set_rsa_pss_keygen_mgf1_md(EVP_PKEY_CTX * ctx, const EVP_MD * md) {
  return EVP_PKEY_CTX_ctrl(ctx, 912, (1 << 2), (4096 + 5), 0, (void *)(md));
}

c_fn int EVP_PKEY_CTX_set_rsa_pss_keygen_mgf1_md_name(EVP_PKEY_CTX * ctx, const char * mdname) {
  return int_set_rsa_md_name(ctx, 912, (1 << 2), OSSL_PKEY_PARAM_mgf1_digest, mdname, ((void *)0), ((void *)0));
}

c_fn int EVP_PKEY_CTX_get_rsa_mgf1_md(EVP_PKEY_CTX * ctx, const EVP_MD * * md) {
  return RSA_pkey_ctx_ctrl(ctx, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)) | ((1 << 9) | (1 << 10)), (4096 + 8), 0, (void *)(md));
}

c_fn int EVP_PKEY_CTX_set0_rsa_oaep_label(EVP_PKEY_CTX * ctx, void * label, int llen) {
  OSSL_PARAM rsa_params[2];
  OSSL_PARAM * p = rsa_params;
  const char * empty = "";
  void * plabel = label;
  int ret;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 9) | (1 << 10))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_lib.c", 1152, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (!EVP_PKEY_CTX_is_a(ctx, "RSA"))
    return -1;
  if (label == ((void *)0) && llen == 0)
    plabel = (void *)empty;
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_ASYM_CIPHER_PARAM_oaep_label, (void *)plabel, (size_t)llen);
  *p++ = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_set_params_strict(ctx, rsa_params);
  if (ret <= 0)
    return ret;
  CRYPTO_free(label, "crypto/rsa/rsa_lib.c", 1175);
  return 1;
}

c_fn int EVP_PKEY_CTX_get0_rsa_oaep_label(EVP_PKEY_CTX * ctx, unsigned char * * label) {
  OSSL_PARAM rsa_params[2];
  OSSL_PARAM * p = rsa_params;
  size_t labellen;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 9) | (1 << 10))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_lib.c", 1185, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (!EVP_PKEY_CTX_is_a(ctx, "RSA"))
    return -1;
  *p++ = OSSL_PARAM_construct_octet_ptr(OSSL_ASYM_CIPHER_PARAM_oaep_label, (void * *)label, 0);
  *p++ = OSSL_PARAM_construct_end();
  if (!EVP_PKEY_CTX_get_params(ctx, rsa_params))
    return -1;
  labellen = rsa_params[0].return_size;
  if (labellen > 2147483647)
    return -1;
  return (int)labellen;
}

c_fn int EVP_PKEY_CTX_set_rsa_pss_saltlen(EVP_PKEY_CTX * ctx, int saltlen) {
  return RSA_pkey_ctx_ctrl(ctx, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), (4096 + 2), saltlen, ((void *)0));
}

c_fn int EVP_PKEY_CTX_get_rsa_pss_saltlen(EVP_PKEY_CTX * ctx, int * saltlen) {
  return RSA_pkey_ctx_ctrl(ctx, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), (4096 + 7), 0, saltlen);
}

c_fn int EVP_PKEY_CTX_set_rsa_pss_keygen_saltlen(EVP_PKEY_CTX * ctx, int saltlen) {
  OSSL_PARAM pad_params[2];
  OSSL_PARAM * p = pad_params;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 1) | (1 << 2))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_lib.c", 1252, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (!EVP_PKEY_CTX_is_a(ctx, "RSA-PSS"))
    return -1;
  *p++ = OSSL_PARAM_construct_int(OSSL_SIGNATURE_PARAM_pss_saltlen, &saltlen);
  *p++ = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, pad_params);
}

c_fn int EVP_PKEY_CTX_set_rsa_keygen_bits(EVP_PKEY_CTX * ctx, int bits) {
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  size_t bits2 = bits;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 1) | (1 << 2))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_lib.c", 1273, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (!EVP_PKEY_CTX_is_a(ctx, "RSA") && !EVP_PKEY_CTX_is_a(ctx, "RSA-PSS"))
    return -1;
  *p++ = OSSL_PARAM_construct_size_t(OSSL_PKEY_PARAM_rsa_bits, &bits2);
  *p++ = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, params);
}

c_fn int EVP_PKEY_CTX_set_rsa_keygen_pubexp(EVP_PKEY_CTX * ctx, BIGNUM * pubexp) {
  int ret = RSA_pkey_ctx_ctrl(ctx, (1 << 2), (4096 + 4), 0, pubexp);
  if (ret > 0 && (!((ctx)->keymgmt == ((void *)0)))) {
    BN_free(ctx->rsa_pubexp);
    ctx->rsa_pubexp = pubexp;
  }
  return ret;
}

c_fn int EVP_PKEY_CTX_set1_rsa_keygen_pubexp(EVP_PKEY_CTX * ctx, BIGNUM * pubexp) {
  int ret = 0;
  if ((ctx)->keymgmt == ((void *)0)) {
    pubexp = BN_dup(pubexp);
    if (pubexp == ((void *)0))
      return 0;
  }
  ret = EVP_PKEY_CTX_ctrl(ctx, 6, (1 << 2), (4096 + 4), 0, pubexp);
  if (((ctx)->keymgmt == ((void *)0)) && ret <= 0)
    BN_free(pubexp);
  return ret;
}

c_fn int EVP_PKEY_CTX_set_rsa_keygen_primes(EVP_PKEY_CTX * ctx, int primes) {
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  size_t primes2 = primes;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 1) | (1 << 2))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_lib.c", 1333, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (!EVP_PKEY_CTX_is_a(ctx, "RSA") && !EVP_PKEY_CTX_is_a(ctx, "RSA-PSS"))
    return -1;
  *p++ = OSSL_PARAM_construct_size_t(OSSL_PKEY_PARAM_rsa_primes, &primes2);
  *p++ = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, params);
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaLib
