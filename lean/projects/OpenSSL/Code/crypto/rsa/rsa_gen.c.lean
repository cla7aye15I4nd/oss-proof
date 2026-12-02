import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaGen

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_gen.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef __uint32_t uint32_t;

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

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct rsa_meth_st;

c_typedef struct rsa_meth_st RSA_METHOD;

c_fwd struct rsa_pss_params_st;

c_typedef struct rsa_pss_params_st RSA_PSS_PARAMS;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_self_test_st;

c_typedef struct ossl_self_test_st OSSL_SELF_TEST;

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

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_GENCB_call(BN_GENCB * cb, int a, int b);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto BN_ULONG BN_get_word(const BIGNUM * a);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_rshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto int BN_generate_prime_ex2(BIGNUM * ret, int bits, int safe, const BIGNUM * add, const BIGNUM * rem, BN_GENCB * cb, BN_CTX * ctx);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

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

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto void OSSL_SELF_TEST_get_callback(OSSL_LIB_CTX * libctx, OSSL_CALLBACK * * cb, void * * cbarg);

c_proto OSSL_SELF_TEST * OSSL_SELF_TEST_new(OSSL_CALLBACK * cb, void * cbarg);

c_proto void OSSL_SELF_TEST_free(OSSL_SELF_TEST * st);

c_proto void OSSL_SELF_TEST_onbegin(OSSL_SELF_TEST * st, const char * type, const char * desc);

c_proto int OSSL_SELF_TEST_oncorrupt_byte(OSSL_SELF_TEST * st, unsigned char * bytes);

c_proto void OSSL_SELF_TEST_onend(OSSL_SELF_TEST * st, int ret);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_proto extern int RSA_size(const RSA * rsa);

c_proto extern int RSA_generate_multi_prime_key(RSA * rsa, int bits, int primes, BIGNUM * e, BN_GENCB * cb);

c_proto extern int RSA_public_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_proto extern int RSA_private_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding);

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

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

c_proto int ossl_rsa_generate_multi_prime_key(RSA * rsa, int bits, int primes, BIGNUM * e_value, BN_GENCB * cb, uint32_t a, uint32_t b);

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

c_proto int ossl_rsa_multiprime_derive(RSA * rsa, struct stack_st_BIGNUM * factors, struct stack_st_BIGNUM * exps, struct stack_st_BIGNUM * coeffs);

c_proto void ossl_rsa_multip_info_free(RSA_PRIME_INFO * pinfo);

c_proto RSA_PRIME_INFO * ossl_rsa_multip_info_new(void);

c_proto int ossl_rsa_multip_cap(int bits);

c_proto int ossl_rsa_check_public_exponent(const BIGNUM * e);

c_proto int ossl_rsa_sp800_56b_generate_key(RSA * rsa, int nbits, const BIGNUM * efixed, BN_GENCB * cb, uint32_t a, uint32_t b);

c_proto static int rsa_keygen_pairwise_test(RSA * rsa, OSSL_CALLBACK * cb, void * cbarg);

c_proto static int rsa_keygen(OSSL_LIB_CTX * libctx, RSA * rsa, int bits, int primes, BIGNUM * e_value, BN_GENCB * cb, int pairwise_test, uint32_t a, uint32_t b);

c_fn int RSA_generate_key_ex(RSA * rsa, int bits, BIGNUM * e_value, BN_GENCB * cb) {
  if (rsa->meth->rsa_keygen != ((void *)0))
    return rsa->meth->rsa_keygen(rsa, bits, e_value, cb);
  return RSA_generate_multi_prime_key(rsa, bits, 2, e_value, cb);
}

c_fn int ossl_rsa_generate_multi_prime_key(RSA * rsa, int bits, int primes, BIGNUM * e_value, BN_GENCB * cb, uint32_t a, uint32_t b) {
  if (rsa->meth->rsa_multi_prime_keygen != ((void *)0)) {
    return rsa->meth->rsa_multi_prime_keygen(rsa, bits, primes, e_value, cb);
  } else
    if (rsa->meth->rsa_keygen != ((void *)0)) {
      if (primes == 2)
        return rsa->meth->rsa_keygen(rsa, bits, e_value, cb);
      else
        return 0;
    }
  return rsa_keygen(rsa->libctx, rsa, bits, primes, e_value, cb, 0, a, b);
}

c_fn int RSA_generate_multi_prime_key(RSA * rsa, int bits, int primes, BIGNUM * e, BN_GENCB * cb) {
  return ossl_rsa_generate_multi_prime_key(rsa, bits, primes, e, cb, 0, 0);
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

c_fn int ossl_rsa_multiprime_derive(RSA * rsa, struct stack_st_BIGNUM * factors, struct stack_st_BIGNUM * exps, struct stack_st_BIGNUM * coeffs) {
  struct stack_st_BIGNUM * pplist = ((void *)0);
  struct stack_st_BIGNUM * pdlist = ((void *)0);
  BIGNUM * factor = ((void *)0);
  BIGNUM * newpp = ((void *)0);
  BIGNUM * newpd = ((void *)0);
  BIGNUM * dval = ((void *)0);
  BIGNUM * newexp = ((void *)0);
  BIGNUM * newcoeff = ((void *)0);
  BIGNUM * p = ((void *)0);
  BIGNUM * q = ((void *)0);
  BIGNUM * dmp1 = ((void *)0);
  BIGNUM * dmq1 = ((void *)0);
  BIGNUM * iqmp = ((void *)0);
  BIGNUM * r0 = ((void *)0);
  BIGNUM * r1 = ((void *)0);
  BIGNUM * r2 = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  BIGNUM * tmp = ((void *)0);
  int i;
  int ret = 0;
  ctx = BN_CTX_new_ex(rsa->libctx);
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  pplist = sk_BIGNUM_new_null();
  if (pplist == ((void *)0))
    goto err;
  pdlist = sk_BIGNUM_new_null();
  if (pdlist == ((void *)0))
    goto err;
  r0 = BN_CTX_get(ctx);
  r1 = BN_CTX_get(ctx);
  r2 = BN_CTX_get(ctx);
  if (r2 == ((void *)0))
    goto err;
  BN_set_flags(r0, 4);
  BN_set_flags(r1, 4);
  BN_set_flags(r2, 4);
  if (BN_copy(r1, rsa->n) == ((void *)0))
    goto err;
  p = sk_BIGNUM_value(factors, 0);
  q = sk_BIGNUM_value(factors, 1);
  for (i = 0; i < sk_BIGNUM_num(factors); i++) {
    switch (i) {
    case 0:
      if (!BN_sub(r2, p, BN_value_one()))
        goto err;
    BN_set_flags(r2, 4);
    if (BN_mod_inverse(r1, r2, rsa->e, ctx) == ((void *)0))
      goto err;
    break;
    case 1:
      if (!BN_mul(r1, p, q, ctx))
        goto err;
    tmp = BN_dup(r1);
    if (tmp == ((void *)0))
      goto err;
    if (!sk_BIGNUM_insert(pplist, tmp, sk_BIGNUM_num(pplist)))
      goto err;
    tmp = ((void *)0);
    break;
    default:
      factor = sk_BIGNUM_value(factors, i);
    if (!BN_mul(r1, r1, factor, ctx))
      goto err;
    tmp = BN_dup(r1);
    if (tmp == ((void *)0))
      goto err;
    if (!sk_BIGNUM_insert(pplist, tmp, sk_BIGNUM_num(pplist)))
      goto err;
    tmp = ((void *)0);
    break;
    }
  }
  if (!BN_sub(r1, p, BN_value_one()))
    goto err;
  if (!BN_sub(r2, q, BN_value_one()))
    goto err;
  if (!BN_mul(r0, r1, r2, ctx))
    goto err;
  for (i = 2; i < sk_BIGNUM_num(factors); i++) {
    factor = sk_BIGNUM_value(factors, i);
    dval = BN_new();
    if (dval == ((void *)0))
      goto err;
    BN_set_flags(dval, 4);
    if (!BN_sub(dval, factor, BN_value_one()))
      goto err;
    if (!BN_mul(r0, r0, dval, ctx))
      goto err;
    if (!sk_BIGNUM_insert(pdlist, dval, sk_BIGNUM_num(pdlist)))
      goto err;
    dval = ((void *)0);
  }
  dmp1 = BN_secure_new();
  if (dmp1 == ((void *)0))
    goto err;
  dmq1 = BN_secure_new();
  if (dmq1 == ((void *)0))
    goto err;
  if (!BN_div(((void *)0), (dmp1), (rsa->d), (r1), (ctx)))
    goto err;
  if (!sk_BIGNUM_insert(exps, dmp1, sk_BIGNUM_num(exps)))
    goto err;
  dmp1 = ((void *)0);
  if (!BN_div(((void *)0), (dmq1), (rsa->d), (r2), (ctx)))
    goto err;
  if (!sk_BIGNUM_insert(exps, dmq1, sk_BIGNUM_num(exps)))
    goto err;
  dmq1 = ((void *)0);
  for (i = 2; i < sk_BIGNUM_num(factors); i++) {
    newpd = sk_BIGNUM_value(pdlist, i - 2);
    newexp = BN_new();
    if (newexp == ((void *)0))
      goto err;
    if (!BN_div(((void *)0), (newexp), (rsa->d), (newpd), (ctx)))
      goto err;
    if (!sk_BIGNUM_insert(exps, newexp, sk_BIGNUM_num(exps)))
      goto err;
    newexp = ((void *)0);
  }
  iqmp = BN_new();
  if (iqmp == ((void *)0))
    goto err;
  if (BN_mod_inverse(iqmp, sk_BIGNUM_value(factors, 1), sk_BIGNUM_value(factors, 0), ctx) == ((void *)0))
    goto err;
  if (!sk_BIGNUM_insert(coeffs, iqmp, sk_BIGNUM_num(coeffs)))
    goto err;
  iqmp = ((void *)0);
  for (i = 2; i < sk_BIGNUM_num(factors); i++) {
    newpp = sk_BIGNUM_value(pplist, i - 2);
    newcoeff = BN_new();
    if (newcoeff == ((void *)0))
      goto err;
    if (BN_mod_inverse(newcoeff, newpp, sk_BIGNUM_value(factors, i), ctx) == ((void *)0))
      goto err;
    if (!sk_BIGNUM_insert(coeffs, newcoeff, sk_BIGNUM_num(coeffs)))
      goto err;
    newcoeff = ((void *)0);
  }
  ret = 1;
  err:
  BN_free(newcoeff);
  BN_free(newexp);
  BN_free(dval);
  BN_free(tmp);
  sk_BIGNUM_pop_free(pplist, BN_free);
  sk_BIGNUM_pop_free(pdlist, BN_free);
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  BN_clear_free(dmp1);
  BN_clear_free(dmq1);
  BN_clear_free(iqmp);
  return ret;
}

c_fn static int rsa_multiprime_keygen(RSA * rsa, int bits, int primes, BIGNUM * e_value, BN_GENCB * cb) {
  BIGNUM * r0 = ((void *)0);
  BIGNUM * r1 = ((void *)0);
  BIGNUM * r2 = ((void *)0);
  BIGNUM * tmp;
  BIGNUM * tmp2;
  BIGNUM * prime;
  int n = 0;
  int bitsr[5];
  int bitse = 0;
  int i = 0;
  int quo = 0;
  int rmd = 0;
  int adj = 0;
  int retries = 0;
  RSA_PRIME_INFO * pinfo = ((void *)0);
  struct stack_st_RSA_PRIME_INFO * prime_infos = ((void *)0);
  struct stack_st_BIGNUM * factors = ((void *)0);
  struct stack_st_BIGNUM * exps = ((void *)0);
  struct stack_st_BIGNUM * coeffs = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  BN_ULONG bitst = 0;
  unsigned long error = 0;
  int ok = -1;
  if (bits < 512) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_gen.c", 289, __func__), ERR_set_error)((4), (120), ((void *)0));
    return 0;
  }
  if (e_value == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_gen.c", 293, __func__), ERR_set_error)((4), (101), ((void *)0));
    return 0;
  }
  if (!ossl_rsa_check_public_exponent(e_value)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_gen.c", 298, __func__), ERR_set_error)((4), (178), ((void *)0));
    return 0;
  }
  if (primes < 2 || primes > ossl_rsa_multip_cap(bits)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_gen.c", 303, __func__), ERR_set_error)((4), (165), ((void *)0));
    return 0;
  }
  factors = sk_BIGNUM_new_null();
  if (factors == ((void *)0))
    return 0;
  exps = sk_BIGNUM_new_null();
  if (exps == ((void *)0))
    goto err;
  coeffs = sk_BIGNUM_new_null();
  if (coeffs == ((void *)0))
    goto err;
  ctx = BN_CTX_new_ex(rsa->libctx);
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  r0 = BN_CTX_get(ctx);
  r1 = BN_CTX_get(ctx);
  r2 = BN_CTX_get(ctx);
  if (r2 == ((void *)0))
    goto err;
  quo = bits / primes;
  rmd = bits % primes;
  for (i = 0; i < primes; i++)
    bitsr[i] = (i < rmd) ? quo + 1 : quo;
  rsa->dirty_cnt++;
  if (!rsa->n && ((rsa->n = BN_new()) == ((void *)0)))
    goto err;
  if (!rsa->d && ((rsa->d = BN_secure_new()) == ((void *)0)))
    goto err;
  BN_set_flags(rsa->d, 4);
  if (!rsa->e && ((rsa->e = BN_new()) == ((void *)0)))
    goto err;
  if (!rsa->p && ((rsa->p = BN_secure_new()) == ((void *)0)))
    goto err;
  BN_set_flags(rsa->p, 4);
  if (!rsa->q && ((rsa->q = BN_secure_new()) == ((void *)0)))
    goto err;
  BN_set_flags(rsa->q, 4);
  if (primes > 2) {
    rsa->version = 1;
    prime_infos = sk_RSA_PRIME_INFO_new_reserve(((void *)0), primes - 2);
    if (prime_infos == ((void *)0))
      goto err;
    if (rsa->prime_infos != ((void *)0)) {
      sk_RSA_PRIME_INFO_pop_free(rsa->prime_infos, ossl_rsa_multip_info_free);
    }
    rsa->prime_infos = prime_infos;
    for (i = 2; i < primes; i++) {
      pinfo = ossl_rsa_multip_info_new();
      if (pinfo == ((void *)0))
        goto err;
      (void)sk_RSA_PRIME_INFO_push(prime_infos, pinfo);
    }
  }
  if (BN_copy(rsa->e, e_value) == ((void *)0))
    goto err;
  for (i = 0; i < primes; i++) {
    adj = 0;
    retries = 0;
    if (i == 0) {
      prime = rsa->p;
    } else
      if (i == 1) {
        prime = rsa->q;
      } else {
        pinfo = sk_RSA_PRIME_INFO_value(prime_infos, i - 2);
        prime = pinfo->r;
      }
    BN_set_flags(prime, 4);
    for (; ; ) {
      redo:
      if (!BN_generate_prime_ex2(prime, bitsr[i] + adj, 0, ((void *)0), ((void *)0), cb, ctx))
        goto err;
      {
        int j;
        for (j = 0; j < i; j++) {
          BIGNUM * prev_prime;
          if (j == 0)
            prev_prime = rsa->p;
          else
            if (j == 1)
              prev_prime = rsa->q;
            else
              prev_prime = sk_RSA_PRIME_INFO_value(prime_infos, j - 2)->r;
          if (!BN_cmp(prime, prev_prime)) {
            goto redo;
          }
        }
      }
      if (!BN_sub(r2, prime, BN_value_one()))
        goto err;
      ERR_set_mark();
      BN_set_flags(r2, 4);
      if (BN_mod_inverse(r1, r2, rsa->e, ctx) != ((void *)0)) {
        break;
      }
      error = ERR_peek_last_error();
      if (ERR_GET_LIB(error) == 3 && ERR_GET_REASON(error) == 108) {
        ERR_pop_to_mark();
      } else {
        goto err;
      }
      if (!BN_GENCB_call(cb, 2, n++))
        goto err;
    }
    bitse += bitsr[i];
    if (i == 1) {
      if (!BN_mul(r1, rsa->p, rsa->q, ctx))
        goto err;
    } else
      if (i != 0) {
        if (!BN_mul(r1, rsa->n, prime, ctx))
          goto err;
      } else {
        if (!BN_GENCB_call(cb, 3, i))
          goto err;
        tmp = BN_dup(prime);
        if (tmp == ((void *)0))
          goto err;
        if (!sk_BIGNUM_insert(factors, tmp, sk_BIGNUM_num(factors))) {
          BN_clear_free(tmp);
          goto err;
        }
        continue;
      }
    if (!BN_rshift(r2, r1, bitse - 4))
      goto err;
    bitst = BN_get_word(r2);
    if (bitst < 9 || bitst > 15) {
      bitse -= bitsr[i];
      if (!BN_GENCB_call(cb, 2, n++))
        goto err;
      if (primes > 4) {
        if (bitst < 9)
          adj++;
        else
          adj.-;
      } else
        if (retries == 4) {
          i = -1;
          bitse = 0;
          sk_BIGNUM_pop_free(factors, BN_clear_free);
          factors = sk_BIGNUM_new_null();
          if (factors == ((void *)0))
            goto err;
          continue;
        }
      retries++;
      goto redo;
    }
    if (i > 1 && BN_copy(pinfo->pp, rsa->n) == ((void *)0))
      goto err;
    if (BN_copy(rsa->n, r1) == ((void *)0))
      goto err;
    if (!BN_GENCB_call(cb, 3, i))
      goto err;
    tmp = BN_dup(prime);
    if (tmp == ((void *)0))
      goto err;
    if (!sk_BIGNUM_insert(factors, tmp, sk_BIGNUM_num(factors))) {
      BN_clear_free(tmp);
      goto err;
    }
  }
  if (BN_cmp(rsa->p, rsa->q) < 0) {
    tmp = rsa->p;
    rsa->p = rsa->q;
    rsa->q = tmp;
    tmp = sk_BIGNUM_delete(factors, 0);
    if (!sk_BIGNUM_insert(factors, tmp, 1)) {
      BN_clear_free(tmp);
      goto err;
    }
  }
  if (!BN_sub(r1, rsa->p, BN_value_one()))
    goto err;
  if (!BN_sub(r2, rsa->q, BN_value_one()))
    goto err;
  if (!BN_mul(r0, r1, r2, ctx))
    goto err;
  for (i = 2; i < primes; i++) {
    pinfo = sk_RSA_PRIME_INFO_value(prime_infos, i - 2);
    if (!BN_sub(pinfo->d, pinfo->r, BN_value_one()))
      goto err;
    if (!BN_mul(r0, r0, pinfo->d, ctx))
      goto err;
  }
  BN_set_flags(r0, 4);
  if (BN_mod_inverse(rsa->d, rsa->e, r0, ctx) == ((void *)0)) {
    goto err;
  }
  if (!ossl_rsa_multiprime_derive(rsa, factors, exps, coeffs))
    goto err;
  BN_clear_free(sk_BIGNUM_delete(factors, 0));
  BN_clear_free(sk_BIGNUM_delete(factors, 0));
  rsa->dmp1 = sk_BIGNUM_delete(exps, 0);
  rsa->dmq1 = sk_BIGNUM_delete(exps, 0);
  rsa->iqmp = sk_BIGNUM_delete(coeffs, 0);
  for (i = 2; i < primes; i++) {
    pinfo = sk_RSA_PRIME_INFO_value(prime_infos, i - 2);
    tmp = sk_BIGNUM_delete(factors, 0);
    BN_copy(pinfo->r, tmp);
    BN_clear_free(tmp);
    tmp = sk_BIGNUM_delete(exps, 0);
    tmp2 = BN_copy(pinfo->d, tmp);
    BN_clear_free(tmp);
    if (tmp2 == ((void *)0))
      goto err;
    tmp = sk_BIGNUM_delete(coeffs, 0);
    tmp2 = BN_copy(pinfo->t, tmp);
    BN_clear_free(tmp);
    if (tmp2 == ((void *)0))
      goto err;
  }
  ok = 1;
  err:
  sk_BIGNUM_pop_free(factors, BN_clear_free);
  sk_BIGNUM_pop_free(exps, BN_clear_free);
  sk_BIGNUM_pop_free(coeffs, BN_clear_free);
  if (ok == -1) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_gen.c", 617, __func__), ERR_set_error)((4), ((3 | (2 << 18L))), ((void *)0));
    ok = 0;
  }
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  return ok;
}

c_fn static int rsa_keygen(OSSL_LIB_CTX * libctx, RSA * rsa, int bits, int primes, BIGNUM * e_value, BN_GENCB * cb, int pairwise_test, uint32_t a, uint32_t b) {
  int ok = 0;
  if (primes == 2 && bits >= 2048 && (e_value == ((void *)0) || BN_num_bits(e_value) > 16))
    ok = ossl_rsa_sp800_56b_generate_key(rsa, bits, e_value, cb, a, b);
  else
    ok = rsa_multiprime_keygen(rsa, bits, primes, e_value, cb);
  if (pairwise_test && ok > 0) {
    OSSL_CALLBACK * stcb = ((void *)0);
    void * stcbarg = ((void *)0);
    OSSL_SELF_TEST_get_callback(libctx, &stcb, &stcbarg);
    ok = rsa_keygen_pairwise_test(rsa, stcb, stcbarg);
    if (!ok) {
      BN_clear_free(rsa->d);
      BN_clear_free(rsa->p);
      BN_clear_free(rsa->q);
      BN_clear_free(rsa->dmp1);
      BN_clear_free(rsa->dmq1);
      BN_clear_free(rsa->iqmp);
      rsa->d = ((void *)0);
      rsa->p = ((void *)0);
      rsa->q = ((void *)0);
      rsa->dmp1 = ((void *)0);
      rsa->dmq1 = ((void *)0);
      rsa->iqmp = ((void *)0);
    }
  }
  return ok;
}

c_fn static int rsa_keygen_pairwise_test(RSA * rsa, OSSL_CALLBACK * cb, void * cbarg) {
  int ret = 0;
  unsigned char * plaintxt = ((void *)0);
  unsigned char * ciphertxt = ((void *)0);
  unsigned char * decoded = ((void *)0);
  int plaintxt_len;
  int ciphertxt_len;
  int decoded_len;
  int padding = 3;
  OSSL_SELF_TEST * st = ((void *)0);
  st = OSSL_SELF_TEST_new(cb, cbarg);
  if (st == ((void *)0))
    goto err;
  OSSL_SELF_TEST_onbegin(st, "Conditional_PCT", "RSA");
  plaintxt_len = RSA_size(rsa);
  plaintxt = CRYPTO_calloc(plaintxt_len, 3, "crypto/rsa/rsa_gen.c", 724);
  if (plaintxt == ((void *)0))
    goto err;
  ciphertxt = plaintxt + plaintxt_len;
  decoded = ciphertxt + plaintxt_len;
  plaintxt[plaintxt_len - 1] = 2;
  ciphertxt_len = RSA_public_encrypt(plaintxt_len, plaintxt, ciphertxt, rsa, padding);
  if (ciphertxt_len <= 0)
    goto err;
  OSSL_SELF_TEST_oncorrupt_byte(st, ciphertxt);
  decoded_len = RSA_private_decrypt(ciphertxt_len, ciphertxt, decoded, rsa, padding);
  if (decoded_len != plaintxt_len || memcmp(decoded, plaintxt, decoded_len) != 0)
    goto err;
  ret = 1;
  err:
  OSSL_SELF_TEST_onend(st, ret);
  OSSL_SELF_TEST_free(st);
  CRYPTO_free(plaintxt, "crypto/rsa/rsa_gen.c", 750);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaGen
