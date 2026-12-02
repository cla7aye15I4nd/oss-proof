import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/rsa_kmgmt.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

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

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct stack_st_BIGNUM;

c_fwd struct stack_st_BIGNUM_const;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto BN_GENCB * BN_GENCB_new(void);

c_proto void BN_GENCB_free(BN_GENCB * cb);

c_proto void BN_GENCB_set(BN_GENCB * gencb, int (*callback)(int, int, BN_GENCB *), void * cb_arg);

c_proto void * BN_GENCB_get_arg(BN_GENCB * cb);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto int OSSL_PARAM_get_uint32(const OSSL_PARAM * p, uint32_t * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_proto void OSSL_PARAM_clear_free(OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_ex_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn const char * OSSL_FUNC_keymgmt_query_operation_name_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_fn(int);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_global extern const char *const OSSL_GEN_PARAM_iteration;

c_global extern const char *const OSSL_GEN_PARAM_potential;

c_global extern const char *const OSSL_PKEY_PARAM_bits;

c_global extern const char *const OSSL_PKEY_PARAM_default_digest;

c_global extern const char *const OSSL_PKEY_PARAM_mandatory_digest;

c_global extern const char *const OSSL_PKEY_PARAM_max_size;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_a;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_b;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_bits;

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

c_global extern const char *const OSSL_PKEY_PARAM_rsa_primes;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_pss_saltlen;

c_global extern const char *const OSSL_PKEY_PARAM_security_bits;

c_global extern const char *const OSSL_PKEY_PARAM_security_category;

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int RSA_bits(const RSA * rsa);

c_proto extern int RSA_size(const RSA * rsa);

c_proto extern int RSA_security_bits(const RSA * rsa);

c_proto extern const BIGNUM * RSA_get0_n(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_e(const RSA * d);

c_proto extern const BIGNUM * RSA_get0_d(const RSA * d);

c_proto extern void RSA_clear_flags(RSA * r, int flags);

c_proto extern int RSA_test_flags(const RSA * r, int flags);

c_proto extern void RSA_set_flags(RSA * r, int flags);

c_proto extern void RSA_free(RSA * r);

c_proto extern int RSA_up_ref(RSA * r);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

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

c_proto RSA_PSS_PARAMS_30 * ossl_rsa_get0_pss_params_30(RSA * r);

c_proto int ossl_rsa_pss_params_30_copy(RSA_PSS_PARAMS_30 * to, const RSA_PSS_PARAMS_30 * from);

c_proto int ossl_rsa_pss_params_30_is_unrestricted(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_hashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto const char * ossl_rsa_oaeppss_nid2name(int md);

c_proto RSA * ossl_rsa_new_with_ctx(OSSL_LIB_CTX * libctx);

c_proto OSSL_LIB_CTX * ossl_rsa_get0_libctx(RSA * r);

c_proto RSA * ossl_rsa_dup(const RSA * rsa, int selection);

c_proto int ossl_rsa_todata(RSA * rsa, OSSL_PARAM_BLD * bld, OSSL_PARAM * params, int include_private);

c_proto int ossl_rsa_todata_parsed(RSA * rsa, OSSL_PARAM_BLD * bld, const RSA_PARAMS * params, int include_private);

c_proto int ossl_rsa_fromdata_parsed(RSA * rsa, const RSA_PARAMS * params, int include_private);

c_proto int ossl_rsa_pss_params_30_todata(const RSA_PSS_PARAMS_30 * pss, OSSL_PARAM_BLD * bld, OSSL_PARAM * params);

c_proto int ossl_rsa_pss_params_30_todata_parsed(const RSA_PSS_PARAMS_30 * pss, OSSL_PARAM_BLD * bld, const RSA_PARAMS * params);

c_proto int ossl_rsa_pss_params_30_fromdata_parsed(RSA_PSS_PARAMS_30 * pss_params, int * defaults_set, const RSA_PARAMS * params, OSSL_LIB_CTX * libctx);

c_proto int ossl_rsa_validate_public(const RSA * key);

c_proto int ossl_rsa_validate_private(const RSA * key);

c_proto int ossl_rsa_validate_pairwise(const RSA * key);

c_proto int ossl_rsa_generate_multi_prime_key(RSA * rsa, int bits, int primes, BIGNUM * e_value, BN_GENCB * cb, uint32_t a, uint32_t b);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_get_params_list[38] = {
  { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("default-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int rsa_get_params_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_default_digest ? 2013 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_rsa_coefficient1 ? 1373 : s == OSSL_PKEY_PARAM_rsa_coefficient2 ? 1390 : s == OSSL_PKEY_PARAM_rsa_coefficient3 ? 1407 : s == OSSL_PKEY_PARAM_rsa_coefficient4 ? 1424 : s == OSSL_PKEY_PARAM_rsa_coefficient5 ? 1441 : s == OSSL_PKEY_PARAM_rsa_coefficient6 ? 1458 : s == OSSL_PKEY_PARAM_rsa_coefficient7 ? 1475 : s == OSSL_PKEY_PARAM_rsa_coefficient8 ? 1492 : s == OSSL_PKEY_PARAM_rsa_coefficient9 ? 1509 : s == OSSL_PKEY_PARAM_rsa_d ? 25 : s == OSSL_PKEY_PARAM_rsa_e ? 191 : s == OSSL_PKEY_PARAM_rsa_exponent1 ? 2313 : s == OSSL_PKEY_PARAM_rsa_exponent10 ? 2043 : s == OSSL_PKEY_PARAM_rsa_exponent2 ? 2327 : s == OSSL_PKEY_PARAM_rsa_exponent3 ? 2341 : s == OSSL_PKEY_PARAM_rsa_exponent4 ? 2355 : s == OSSL_PKEY_PARAM_rsa_exponent5 ? 2369 : s == OSSL_PKEY_PARAM_rsa_exponent6 ? 2383 : s == OSSL_PKEY_PARAM_rsa_exponent7 ? 2397 : s == OSSL_PKEY_PARAM_rsa_exponent8 ? 2411 : s == OSSL_PKEY_PARAM_rsa_exponent9 ? 2425 : s == OSSL_PKEY_PARAM_rsa_factor1 ? 2984 : s == OSSL_PKEY_PARAM_rsa_factor10 ? 2741 : s == OSSL_PKEY_PARAM_rsa_factor2 ? 2996 : s == OSSL_PKEY_PARAM_rsa_factor3 ? 3008 : s == OSSL_PKEY_PARAM_rsa_factor4 ? 3020 : s == OSSL_PKEY_PARAM_rsa_factor5 ? 3032 : s == OSSL_PKEY_PARAM_rsa_factor6 ? 3044 : s == OSSL_PKEY_PARAM_rsa_factor7 ? 3056 : s == OSSL_PKEY_PARAM_rsa_factor8 ? 3068 : s == OSSL_PKEY_PARAM_rsa_factor9 ? 3080 : s == OSSL_PKEY_PARAM_rsa_n ? 122 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 2013:
          goto ossl_pkey_param_default_digest;
        case 3645:
          goto ossl_pkey_param_max_size;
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
        case 2439:
          goto ossl_pkey_param_security_bits;
        case 1110:
          goto ossl_pkey_param_security_category;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("its", s + 1) == 0), 1)) {
          ossl_pkey_param_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3135, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case 'e':
          if (__builtin_expect(!!(strcmp("fault-digest", s + 2) == 0), 1)) {
            ossl_pkey_param_default_digest:
            if (__builtin_expect(!!(r->default_digest != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3151, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->default_digest = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_rsa_d:
          if (__builtin_expect(!!(r->d != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3162, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3177, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->e = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ax-size", s + 1) == 0), 1)) {
          ossl_pkey_param_max_size:
          if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3189, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->maxsize = (OSSL_PARAM *)p;
        }
      break;
      case 'n':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_rsa_n:
          if (__builtin_expect(!!(r->n != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3204, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->n = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case '1':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            break;
          }
        break;
        case '2':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            break;
          }
        break;
        }
      break;
      case 'q':
        switch (s[1]) {
        default:
          break;
        case '1':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            break;
          }
        break;
        case '2':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            break;
          }
        break;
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3363, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3379, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3397, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3415, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3433, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3451, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3469, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3487, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3505, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3581, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3594, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3609, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3625, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3643, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3661, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3679, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3697, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3715, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3733, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3795, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3808, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3823, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3839, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3857, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3875, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3893, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3911, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3929, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 3947, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'r':
                switch (s[5]) {
                default:
                  break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 't':
                    switch (s[7]) {
                    default:
                      break;
                    case 'y':
                      switch (s[8]) {
                      default:
                        break;
                      case '-':
                        switch (s[9]) {
                        default:
                          break;
                        case 'b':
                          if (__builtin_expect(!!(strcmp("its", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_bits:
                            if (__builtin_expect(!!(r->secbits != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4017, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4029, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->seccat = (OSSL_PARAM *)p;
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsapss_get_params_list[43] = {
  { (("bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-bits")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("max-size")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("security-category")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("default-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mandatory-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf")), (4), ((((void *)0))), (0), ((size_t)-1) },
  { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int rsapss_get_params_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_bits ? 681 : s == OSSL_PKEY_PARAM_default_digest ? 2013 : s == OSSL_PKEY_PARAM_mandatory_digest ? 1356 : s == OSSL_PKEY_PARAM_max_size ? 3645 : s == OSSL_PKEY_PARAM_rsa_coefficient1 ? 1373 : s == OSSL_PKEY_PARAM_rsa_coefficient2 ? 1390 : s == OSSL_PKEY_PARAM_rsa_coefficient3 ? 1407 : s == OSSL_PKEY_PARAM_rsa_coefficient4 ? 1424 : s == OSSL_PKEY_PARAM_rsa_coefficient5 ? 1441 : s == OSSL_PKEY_PARAM_rsa_coefficient6 ? 1458 : s == OSSL_PKEY_PARAM_rsa_coefficient7 ? 1475 : s == OSSL_PKEY_PARAM_rsa_coefficient8 ? 1492 : s == OSSL_PKEY_PARAM_rsa_coefficient9 ? 1509 : s == OSSL_PKEY_PARAM_rsa_d ? 25 : s == OSSL_PKEY_PARAM_rsa_digest ? 1366 : s == OSSL_PKEY_PARAM_rsa_e ? 191 : s == OSSL_PKEY_PARAM_rsa_exponent1 ? 2313 : s == OSSL_PKEY_PARAM_rsa_exponent10 ? 2043 : s == OSSL_PKEY_PARAM_rsa_exponent2 ? 2327 : s == OSSL_PKEY_PARAM_rsa_exponent3 ? 2341 : s == OSSL_PKEY_PARAM_rsa_exponent4 ? 2355 : s == OSSL_PKEY_PARAM_rsa_exponent5 ? 2369 : s == OSSL_PKEY_PARAM_rsa_exponent6 ? 2383 : s == OSSL_PKEY_PARAM_rsa_exponent7 ? 2397 : s == OSSL_PKEY_PARAM_rsa_exponent8 ? 2411 : s == OSSL_PKEY_PARAM_rsa_exponent9 ? 2425 : s == OSSL_PKEY_PARAM_rsa_factor1 ? 2984 : s == OSSL_PKEY_PARAM_rsa_factor10 ? 2741 : s == OSSL_PKEY_PARAM_rsa_factor2 ? 2996 : s == OSSL_PKEY_PARAM_rsa_factor3 ? 3008 : s == OSSL_PKEY_PARAM_rsa_factor4 ? 3020 : s == OSSL_PKEY_PARAM_rsa_factor5 ? 3032 : s == OSSL_PKEY_PARAM_rsa_factor6 ? 3044 : s == OSSL_PKEY_PARAM_rsa_factor7 ? 3056 : s == OSSL_PKEY_PARAM_rsa_factor8 ? 3068 : s == OSSL_PKEY_PARAM_rsa_factor9 ? 3080 : s == OSSL_PKEY_PARAM_rsa_maskgenfunc ? 4071 : s == OSSL_PKEY_PARAM_rsa_mgf1_digest ? 2780 : s == OSSL_PKEY_PARAM_rsa_n ? 122 : s == OSSL_PKEY_PARAM_rsa_pss_saltlen ? 3770 : s == OSSL_PKEY_PARAM_security_bits ? 2439 : s == OSSL_PKEY_PARAM_security_category ? 1110 : -1) {
        default:
          break;
        case 681:
          goto ossl_pkey_param_bits;
        case 2013:
          goto ossl_pkey_param_default_digest;
        case 1356:
          goto ossl_pkey_param_mandatory_digest;
        case 3645:
          goto ossl_pkey_param_max_size;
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
        case 1366:
          goto ossl_pkey_param_rsa_digest;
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
        case 2439:
          goto ossl_pkey_param_security_bits;
        case 1110:
          goto ossl_pkey_param_security_category;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("its", s + 1) == 0), 1)) {
          ossl_pkey_param_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4541, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case 'e':
          if (__builtin_expect(!!(strcmp("fault-digest", s + 2) == 0), 1)) {
            ossl_pkey_param_default_digest:
            if (__builtin_expect(!!(r->default_digest != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4557, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->default_digest = (OSSL_PARAM *)p;
          }
        break;
        case 'i':
          if (__builtin_expect(!!(strcmp("gest", s + 2) == 0), 1)) {
            ossl_pkey_param_rsa_digest:
            if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4569, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->digest = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_rsa_d:
          if (__builtin_expect(!!(r->d != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4580, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4595, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->e = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'a':
          switch (s[2]) {
          default:
            break;
          case 'n':
            if (__builtin_expect(!!(strcmp("datory-digest", s + 3) == 0), 1)) {
              ossl_pkey_param_mandatory_digest:
              if (__builtin_expect(!!(r->mandatory_digest != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4615, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->mandatory_digest = (OSSL_PARAM *)p;
            }
          break;
          case 'x':
            if (__builtin_expect(!!(strcmp("-size", s + 3) == 0), 1)) {
              ossl_pkey_param_max_size:
              if (__builtin_expect(!!(r->maxsize != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4627, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->maxsize = (OSSL_PARAM *)p;
            }
          }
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
                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4648, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->mgf1_digest = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_pkey_param_rsa_maskgenfunc:
              if (__builtin_expect(!!(r->maskgenfunc != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4659, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4676, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->n = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case '1':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            break;
          }
        break;
        case '2':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            break;
          }
        break;
        }
      break;
      case 'q':
        switch (s[1]) {
        default:
          break;
        case '1':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            break;
          }
        break;
        case '2':
          switch (s[2]) {
          default:
            break;
          case '\x00':
            break;
          }
        break;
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4835, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4851, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4869, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4887, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4905, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4923, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4941, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4959, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 4977, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5053, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5066, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5081, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5097, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5115, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5133, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5151, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5169, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5187, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5205, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5267, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5280, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5295, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5311, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5329, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5347, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5365, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5383, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5401, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5419, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
        switch (s[1]) {
        default:
          break;
        case 'a':
          if (__builtin_expect(!!(strcmp("ltlen", s + 2) == 0), 1)) {
            ossl_pkey_param_rsa_pss_saltlen:
            if (__builtin_expect(!!(r->pss_saltlen != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5457, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pss_saltlen = (OSSL_PARAM *)p;
          }
        break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'c':
            switch (s[3]) {
            default:
              break;
            case 'u':
              switch (s[4]) {
              default:
                break;
              case 'r':
                switch (s[5]) {
                default:
                  break;
                case 'i':
                  switch (s[6]) {
                  default:
                    break;
                  case 't':
                    switch (s[7]) {
                    default:
                      break;
                    case 'y':
                      switch (s[8]) {
                      default:
                        break;
                      case '-':
                        switch (s[9]) {
                        default:
                          break;
                        case 'b':
                          if (__builtin_expect(!!(strcmp("its", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_bits:
                            if (__builtin_expect(!!(r->secbits != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5501, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->secbits = (OSSL_PARAM *)p;
                          }
                        break;
                        case 'c':
                          if (__builtin_expect(!!(strcmp("ategory", s + 10) == 0), 1)) {
                            ossl_pkey_param_security_category:
                            if (__builtin_expect(!!(r->seccat != ((void *)0)), 0)) {
                              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5513, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                              return 0;
                            }
                            r->seccat = (OSSL_PARAM *)p;
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_gen_set_params_list[6] = { { (("bits")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("primes")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-a")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("rsa-b")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int rsa_gen_set_params_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_rsa_a ? 3989 : s == OSSL_PKEY_PARAM_rsa_b ? 3995 : s == OSSL_PKEY_PARAM_rsa_bits ? 681 : s == OSSL_PKEY_PARAM_rsa_e ? 191 : s == OSSL_PKEY_PARAM_rsa_primes ? 3907 : -1) {
        default:
          break;
        case 3989:
          goto ossl_pkey_param_rsa_a;
        case 3995:
          goto ossl_pkey_param_rsa_b;
        case 681:
          goto ossl_pkey_param_rsa_bits;
        case 191:
          goto ossl_pkey_param_rsa_e;
        case 3907:
          goto ossl_pkey_param_rsa_primes;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("its", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5674, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_rsa_e:
          if (__builtin_expect(!!(r->e != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5689, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->e = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("rimes", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_primes:
          if (__builtin_expect(!!(r->primes != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5701, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->primes = (OSSL_PARAM *)p;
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
              case 'a':
                switch (s[5]) {
                default:
                  break;
                case '\x00':
                  ossl_pkey_param_rsa_a:
                  if (__builtin_expect(!!(r->a != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5732, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->a = (OSSL_PARAM *)p;
                }
              break;
              case 'b':
                switch (s[5]) {
                default:
                  break;
                case '\x00':
                  ossl_pkey_param_rsa_b:
                  if (__builtin_expect(!!(r->b != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 5747, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->b = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'x':
        switch (s[1]) {
        default:
          break;
        case 'p':
          switch (s[2]) {
          default:
            break;
          case '1':
            switch (s[3]) {
            default:
              break;
            case '\x00':
              break;
            }
          break;
          case '2':
            switch (s[3]) {
            default:
              break;
            case '\x00':
              break;
            }
          break;
          case '\x00':
            break;
          }
        break;
        case 'q':
          switch (s[2]) {
          default:
            break;
          case '1':
            switch (s[3]) {
            default:
              break;
            case '\x00':
              break;
            }
          break;
          case '2':
            switch (s[3]) {
            default:
              break;
            case '\x00':
              break;
            }
          break;
          case '\x00':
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
c_global static const OSSL_PARAM rsapss_gen_set_params_list[11] = {
  { (("bits")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("primes")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-a")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("rsa-b")), (2), ((((void *)0))), ((sizeof(uint32_t))), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf")), (4), ((((void *)0))), (0), ((size_t)-1) },
  { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int rsapss_gen_set_params_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_rsa_a ? 3989 : s == OSSL_PKEY_PARAM_rsa_b ? 3995 : s == OSSL_PKEY_PARAM_rsa_bits ? 681 : s == OSSL_PKEY_PARAM_rsa_digest ? 1366 : s == OSSL_PKEY_PARAM_rsa_digest_props ? 1599 : s == OSSL_PKEY_PARAM_rsa_e ? 191 : s == OSSL_PKEY_PARAM_rsa_maskgenfunc ? 4071 : s == OSSL_PKEY_PARAM_rsa_mgf1_digest ? 2780 : s == OSSL_PKEY_PARAM_rsa_primes ? 3907 : s == OSSL_PKEY_PARAM_rsa_pss_saltlen ? 3770 : -1) {
        default:
          break;
        case 3989:
          goto ossl_pkey_param_rsa_a;
        case 3995:
          goto ossl_pkey_param_rsa_b;
        case 681:
          goto ossl_pkey_param_rsa_bits;
        case 1366:
          goto ossl_pkey_param_rsa_digest;
        case 1599:
          goto ossl_pkey_param_rsa_digest_props;
        case 191:
          goto ossl_pkey_param_rsa_e;
        case 4071:
          goto ossl_pkey_param_rsa_maskgenfunc;
        case 2780:
          goto ossl_pkey_param_rsa_mgf1_digest;
        case 3907:
          goto ossl_pkey_param_rsa_primes;
        case 3770:
          goto ossl_pkey_param_rsa_pss_saltlen;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("its", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_bits:
          if (__builtin_expect(!!(r->bits != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6042, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->bits = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6054, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        switch (s[1]) {
        default:
          break;
        case '\x00':
          ossl_pkey_param_rsa_e:
          if (__builtin_expect(!!(r->e != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6069, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6093, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->mgf1_digest = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_pkey_param_rsa_maskgenfunc:
              if (__builtin_expect(!!(r->maskgenfunc != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6104, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->maskgenfunc = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'i':
            if (__builtin_expect(!!(strcmp("mes", s + 3) == 0), 1)) {
              ossl_pkey_param_rsa_primes:
              if (__builtin_expect(!!(r->primes != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6126, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->primes = (OSSL_PARAM *)p;
            }
          break;
          case 'o':
            if (__builtin_expect(!!(strcmp("perties", s + 3) == 0), 1)) {
              ossl_pkey_param_rsa_digest_props:
              if (__builtin_expect(!!(r->digest_props != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6138, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->digest_props = (OSSL_PARAM *)p;
            }
          }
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
              case 'a':
                switch (s[5]) {
                default:
                  break;
                case '\x00':
                  ossl_pkey_param_rsa_a:
                  if (__builtin_expect(!!(r->a != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6171, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->a = (OSSL_PARAM *)p;
                }
              break;
              case 'b':
                switch (s[5]) {
                default:
                  break;
                case '\x00':
                  ossl_pkey_param_rsa_b:
                  if (__builtin_expect(!!(r->b != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6186, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                r->b = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("altlen", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_pss_saltlen:
          if (__builtin_expect(!!(r->pss_saltlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 6202, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pss_saltlen = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        switch (s[1]) {
        default:
          break;
        case 'p':
          switch (s[2]) {
          default:
            break;
          case '1':
            switch (s[3]) {
            default:
              break;
            case '\x00':
              break;
            }
          break;
          case '2':
            switch (s[3]) {
            default:
              break;
            case '\x00':
              break;
            }
          break;
          case '\x00':
            break;
          }
        break;
        case 'q':
          switch (s[2]) {
          default:
            break;
          case '1':
            switch (s[3]) {
            default:
              break;
            case '\x00':
              break;
            }
          break;
          case '2':
            switch (s[3]) {
            default:
              break;
            case '\x00':
              break;
            }
          break;
          case '\x00':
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
c_global static const OSSL_PARAM rsa_key_import_types_list[34] = {
  { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-derive-from-pq")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int rsa_key_import_types_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9491, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9506, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9521, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9596, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9612, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9630, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9648, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9666, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9684, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9702, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9720, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9738, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9774, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9826, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9839, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9854, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9870, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9888, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9906, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9924, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9942, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9960, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 9978, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10040, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10053, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10068, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10084, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10102, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10120, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10138, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10156, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10174, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 10192, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM rsa_key_export_types_list[33] = {
  { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_other_import_types_list[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int rsa_other_import_types_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (-1) {
        default:
          break;
        }
      switch (s[0]) {
      default:
        break;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_other_export_types_list[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsa_all_import_types_list[34] = {
  { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-derive-from-pq")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int rsa_all_import_types_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 11816, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 11831, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 11846, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 11921, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 11937, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 11955, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 11973, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 11991, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12009, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12027, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12045, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12063, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12099, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12151, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12164, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12179, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12195, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12213, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12231, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12249, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12267, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12285, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12303, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12365, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12378, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12393, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12409, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12427, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12445, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12463, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12481, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12499, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 12517, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM rsa_all_export_types_list[33] = {
  { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsapss_key_import_types_list[34] = {
  { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-derive-from-pq")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int rsapss_key_import_types_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14064, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14079, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14094, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14169, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14185, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14203, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14221, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14239, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14257, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14275, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14293, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14311, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14347, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14399, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14412, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14427, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14443, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14461, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14479, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14497, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14515, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14533, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14551, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14613, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14626, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14641, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14657, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14675, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14693, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14711, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14729, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14747, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 14765, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_global static const OSSL_PARAM rsapss_key_export_types_list[33] = {
  { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsapss_other_import_types_list[6] = { { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int rsapss_other_import_types_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_rsa_digest ? 1366 : s == OSSL_PKEY_PARAM_rsa_digest_props ? 1599 : s == OSSL_PKEY_PARAM_rsa_maskgenfunc ? 4071 : s == OSSL_PKEY_PARAM_rsa_mgf1_digest ? 2780 : s == OSSL_PKEY_PARAM_rsa_pss_saltlen ? 3770 : -1) {
        default:
          break;
        case 1366:
          goto ossl_pkey_param_rsa_digest;
        case 1599:
          goto ossl_pkey_param_rsa_digest_props;
        case 4071:
          goto ossl_pkey_param_rsa_maskgenfunc;
        case 2780:
          goto ossl_pkey_param_rsa_mgf1_digest;
        case 3770:
          goto ossl_pkey_param_rsa_pss_saltlen;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 15977, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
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
                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16001, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->mgf1_digest = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_pkey_param_rsa_maskgenfunc:
              if (__builtin_expect(!!(r->maskgenfunc != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16012, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->maskgenfunc = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_digest_props:
          if (__builtin_expect(!!(r->digest_props != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16026, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest_props = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("altlen", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_pss_saltlen:
          if (__builtin_expect(!!(r->pss_saltlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16038, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pss_saltlen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsapss_other_export_types_list[5] = { { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsapss_all_import_types_list[39] = {
  { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-derive-from-pq")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int rsapss_all_import_types_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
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
              (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16590, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->digest = (OSSL_PARAM *)p;
          }
        break;
        case '\x00':
          ossl_pkey_param_rsa_d:
          if (__builtin_expect(!!(r->d != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16601, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16616, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16640, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->mgf1_digest = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_pkey_param_rsa_maskgenfunc:
              if (__builtin_expect(!!(r->maskgenfunc != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16651, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16668, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
        r->n = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_digest_props:
          if (__builtin_expect(!!(r->digest_props != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16680, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16755, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16771, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16789, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16807, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16825, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16843, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16861, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16879, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16897, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16933, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16985, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 16998, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17013, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17029, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17047, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17065, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17083, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17101, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17119, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17137, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17199, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17212, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17227, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17243, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17261, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17279, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17297, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17315, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17333, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17351, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 17385, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pss_saltlen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM rsapss_all_export_types_list[37] = {
  { (("n")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("e")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("d")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor5")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-factor6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-factor10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent1")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent3")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-exponent4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent9")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-exponent10")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient1")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("rsa-coefficient2")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient3")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient4")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient5")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient6")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient7")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient8")), (2), ((((void *)0))), ((0)), ((size_t)-1) }, { (("rsa-coefficient9")), (2), ((((void *)0))), ((0)), ((size_t)-1) },
  { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("mgf1-digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("saltlen")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto static void * rsa_newdata(void * arg0);

c_proto static void * rsa_newdata_ex(void * arg0, const OSSL_PARAM * arg1);

c_proto static void * rsapss_newdata(void * arg0);

c_proto static void * rsapss_newdata_ex(void * arg0, const OSSL_PARAM * arg1);

c_proto static void * rsa_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static void * rsapss_gen_init(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static int rsa_gen_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsa_gen_settable_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * rsapss_gen_settable_params(void * arg0, void * arg1);

c_proto static void * rsa_gen(void * arg0, OSSL_CALLBACK * arg1, void * arg2);

c_proto static void rsa_gen_cleanup(void * arg0);

c_proto static void * rsa_load(const void * arg0, size_t arg1);

c_proto static void * rsapss_load(const void * arg0, size_t arg1);

c_proto static void rsa_freedata(void * arg0);

c_proto static int rsa_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int rsapss_get_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * rsa_gettable_params(void * arg0);

c_proto static const OSSL_PARAM * rsapss_gettable_params(void * arg0);

c_proto static int rsa_has(const void * arg0, int arg1);

c_proto static int rsa_match(const void * arg0, const void * arg1, int arg2);

c_proto static int rsa_validate(const void * arg0, int arg1, int arg2);

c_proto static int rsa_import(void * arg0, int arg1, const OSSL_PARAM * arg2);

c_proto static const OSSL_PARAM * rsa_import_types(int arg0);

c_proto static const OSSL_PARAM * rsapss_import_types(int arg0);

c_proto static int rsa_export(void * arg0, int arg1, OSSL_CALLBACK * arg2, void * arg3);

c_proto static const OSSL_PARAM * rsa_export_types(int arg0);

c_proto static const OSSL_PARAM * rsapss_export_types(int arg0);

c_proto static const char * rsa_query_operation_name(int arg0);

c_proto static void * rsa_dup(const void * arg0, int arg1);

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

c_fn static int pss_params_fromdata(RSA_PSS_PARAMS_30 * pss_params, int * defaults_set, const RSA_PARAMS * p, int rsa_type, OSSL_LIB_CTX * libctx) {
  if (!ossl_rsa_pss_params_30_fromdata_parsed(pss_params, defaults_set, p, libctx))
    return 0;
  if (rsa_type != 4096 && !ossl_rsa_pss_params_30_is_unrestricted(pss_params))
    return 0;
  return 1;
}

c_fn static int get_legacy_rsa_object(OSSL_LIB_CTX * libctx, RSA * * rsa, const OSSL_PARAM * params) {
  const OSSL_PARAM * p;
  if (params == ((void *)0))
    return 1;
  p = OSSL_PARAM_locate_const(params, "legacy-object");
  if (p == ((void *)0))
    return 1;
  if (OSSL_PARAM_get_octet_ptr(p, (const void * *)rsa, ((void *)0)) && *rsa != ((void *)0)) {
    if (ossl_lib_ctx_get_concrete(ossl_rsa_get0_libctx(*rsa)) != ossl_lib_ctx_get_concrete(libctx)) {
      *rsa = ((void *)0);
      return 1;
    }
    if (!RSA_up_ref(*rsa))
      return 0;
  }
  return 1;
}

c_fn static void * rsa_newdata_ex(void * provctx, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  RSA * rsa = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (!get_legacy_rsa_object(libctx, &rsa, params))
    return ((void *)0);
  if (rsa == ((void *)0)) {
    rsa = ossl_rsa_new_with_ctx(libctx);
    if (rsa != ((void *)0)) {
      RSA_clear_flags(rsa, 61440);
      RSA_set_flags(rsa, 0);
    }
  }
  return rsa;
}

c_fn static void * rsa_newdata(void * provctx) {
  return rsa_newdata_ex(provctx, ((void *)0));
}

c_fn static void * rsapss_newdata_ex(void * provctx, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  RSA * rsa = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (!get_legacy_rsa_object(libctx, &rsa, params))
    return ((void *)0);
  if (rsa == ((void *)0)) {
    rsa = ossl_rsa_new_with_ctx(libctx);
    if (rsa != ((void *)0)) {
      RSA_clear_flags(rsa, 61440);
      RSA_set_flags(rsa, 4096);
    }
  }
  return rsa;
}

c_fn static void * rsapss_newdata(void * provctx) {
  return rsapss_newdata_ex(provctx, ((void *)0));
}

c_fn static void rsa_freedata(void * keydata) {
  RSA_free(keydata);
}

c_fn static int rsa_has(const void * keydata, int selection) {
  const RSA * rsa = keydata;
  int ok = 1;
  if (rsa == ((void *)0) || !ossl_prov_is_running())
    return 0;
  if ((selection & ((1 | 2) | 128)) == 0)
    return 1;
  if ((selection & (1 | 2)) != 0)
    ok = ok && (RSA_get0_n(rsa) != ((void *)0));
  if ((selection & 2) != 0)
    ok = ok && (RSA_get0_e(rsa) != ((void *)0));
  if ((selection & 1) != 0)
    ok = ok && (RSA_get0_d(rsa) != ((void *)0));
  return ok;
}

c_fn static int rsa_match(const void * keydata1, const void * keydata2, int selection) {
  const RSA * rsa1 = keydata1;
  const RSA * rsa2 = keydata2;
  int ok = 1;
  if (!ossl_prov_is_running())
    return 0;
  ok = ok && BN_cmp(RSA_get0_e(rsa1), RSA_get0_e(rsa2)) == 0;
  if ((selection & (1 | 2)) != 0) {
    int key_checked = 0;
    if ((selection & 2) != 0) {
      const BIGNUM * pa = RSA_get0_n(rsa1);
      const BIGNUM * pb = RSA_get0_n(rsa2);
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && BN_cmp(pa, pb) == 0;
        key_checked = 1;
      }
    }
    if (!key_checked && (selection & 1) != 0) {
      const BIGNUM * pa = RSA_get0_d(rsa1);
      const BIGNUM * pb = RSA_get0_d(rsa2);
      if (pa != ((void *)0) && pb != ((void *)0)) {
        ok = ok && BN_cmp(pa, pb) == 0;
        key_checked = 1;
      }
    }
    ok = ok && key_checked;
  }
  return ok;
}

c_enum {
  RSA_IMEXPORT_TYPE_NONE = 0,
  RSA_IMEXPORT_TYPE_OTHER = 1,
  RSA_IMEXPORT_TYPE_KEY = 2,
  RSA_IMEXPORT_TYPE_ALL = 3,
  RSA_IMEXPORT_TYPE_COUNT
};

c_typedef int (*rsa_import_types_decoder_fn)(const OSSL_PARAM *, RSA_PARAMS *);

c_struct rsa_imexport_types_st {
  const OSSL_PARAM * import_types;
  rsa_import_types_decoder_fn import_decoder;
  const OSSL_PARAM * export_types;
};

c_global static const struct rsa_imexport_types_st rsa_imexport_types[4] = { { 0 }, { rsa_other_import_types_list, rsa_other_import_types_decoder, rsa_other_export_types_list }, { rsa_key_import_types_list, rsa_key_import_types_decoder, rsa_key_export_types_list }, { rsa_all_import_types_list, rsa_all_import_types_decoder, rsa_all_export_types_list } };

c_global static const struct rsa_imexport_types_st rsapss_imexport_types[4] = { { 0 }, { rsapss_other_import_types_list, rsapss_other_import_types_decoder, rsapss_other_export_types_list }, { rsapss_key_import_types_list, rsapss_key_import_types_decoder, rsapss_key_export_types_list }, { rsapss_all_import_types_list, rsapss_all_import_types_decoder, rsapss_all_export_types_list } };

c_fn static int rsa_imexport_type_select(int selection) {
  int type_select = RSA_IMEXPORT_TYPE_NONE;
  if ((selection & 128) != 0)
    type_select |= RSA_IMEXPORT_TYPE_OTHER;
  if ((selection & (1 | 2)) != 0)
    type_select |= RSA_IMEXPORT_TYPE_KEY;
  return type_select;
}

c_fn static int rsa_import(void * keydata, int selection, const OSSL_PARAM * params) {
  RSA * rsa = keydata;
  RSA_PARAMS p;
  const struct rsa_imexport_types_st * types;
  int type_select;
  int rsa_type;
  int ok = 1;
  int pss_defaults_set = 0;
  if (!ossl_prov_is_running() || rsa == ((void *)0))
    return 0;
  type_select = rsa_imexport_type_select(selection);
  rsa_type = RSA_test_flags(rsa, 61440);
  types = rsa_type == 4096 ? rsapss_imexport_types : rsa_imexport_types;
  if (type_select == RSA_IMEXPORT_TYPE_NONE || !types[type_select].import_decoder(params, &p))
    return 0;
  if ((selection & 128) != 0)
    ok = ok && pss_params_fromdata(ossl_rsa_get0_pss_params_30(rsa), &pss_defaults_set, &p, rsa_type, ossl_rsa_get0_libctx(rsa));
  if ((selection & (1 | 2)) != 0) {
    int include_private = selection & 1 ? 1 : 0;
    ok = ok && ossl_rsa_fromdata_parsed(rsa, &p, include_private);
  }
  return ok;
}

c_fn static int rsa_export(void * keydata, int selection, OSSL_CALLBACK * param_callback, void * cbarg) {
  RSA * rsa = keydata;
  const RSA_PSS_PARAMS_30 * pss_params = ossl_rsa_get0_pss_params_30(rsa);
  OSSL_PARAM_BLD * tmpl;
  OSSL_PARAM * params = ((void *)0);
  int type_select;
  int ok = 1;
  if (!ossl_prov_is_running() || rsa == ((void *)0))
    return 0;
  type_select = rsa_imexport_type_select(selection);
  if (type_select == RSA_IMEXPORT_TYPE_NONE)
    return 0;
  tmpl = OSSL_PARAM_BLD_new();
  if (tmpl == ((void *)0))
    return 0;
  if ((selection & 128) != 0)
    ok = ok && (ossl_rsa_pss_params_30_is_unrestricted(pss_params) || ossl_rsa_pss_params_30_todata(pss_params, tmpl, ((void *)0)));
  if ((selection & (1 | 2)) != 0) {
    int include_private = selection & 1 ? 1 : 0;
    ok = ok && ossl_rsa_todata(rsa, tmpl, ((void *)0), include_private);
  }
  if (!ok || (params = OSSL_PARAM_BLD_to_param(tmpl)) == ((void *)0)) {
    ok = 0;
    goto err;
  }
  ok = param_callback(params, cbarg);
  OSSL_PARAM_clear_free(params);
  err:
  OSSL_PARAM_BLD_free(tmpl);
  return ok;
}

c_fn static const OSSL_PARAM * rsa_import_types(int selection) {
  return rsa_imexport_types[rsa_imexport_type_select(selection)].import_types;
}

c_fn static const OSSL_PARAM * rsapss_import_types(int selection) {
  return rsapss_imexport_types[rsa_imexport_type_select(selection)].import_types;
}

c_fn static const OSSL_PARAM * rsa_export_types(int selection) {
  return rsa_imexport_types[rsa_imexport_type_select(selection)].export_types;
}

c_fn static const OSSL_PARAM * rsapss_export_types(int selection) {
  return rsapss_imexport_types[rsa_imexport_type_select(selection)].export_types;
}

c_typedef int (*rsa_get_params_decoder_fn)(const OSSL_PARAM *, RSA_PARAMS *);

c_fn static int common_get_params(void * key, OSSL_PARAM * params, rsa_get_params_decoder_fn decoder) {
  RSA * rsa = key;
  RSA_PARAMS p;
  const RSA_PSS_PARAMS_30 * pss_params;
  int rsa_type;
  int empty;
  if (rsa == ((void *)0) || !decoder(params, &p))
    return 0;
  pss_params = ossl_rsa_get0_pss_params_30(rsa);
  rsa_type = RSA_test_flags(rsa, 61440);
  empty = RSA_get0_n(rsa) == ((void *)0);
  if (p.bits != ((void *)0) && (empty || !OSSL_PARAM_set_int(p.bits, RSA_bits(rsa))))
    return 0;
  if (p.secbits != ((void *)0) && (empty || !OSSL_PARAM_set_int(p.secbits, RSA_security_bits(rsa))))
    return 0;
  if (p.maxsize != ((void *)0) && (empty || !OSSL_PARAM_set_int(p.maxsize, RSA_size(rsa))))
    return 0;
  if (p.seccat != ((void *)0))
    if (!OSSL_PARAM_set_int(p.seccat, 0))
      return 0;
  if (p.default_digest != ((void *)0) && (rsa_type != 4096 || ossl_rsa_pss_params_30_is_unrestricted(pss_params))) {
    if (!OSSL_PARAM_set_utf8_string(p.default_digest, "SHA256"))
      return 0;
  }
  if (p.mandatory_digest != ((void *)0) && rsa_type == 4096 && !ossl_rsa_pss_params_30_is_unrestricted(pss_params)) {
    const char * mdname = ossl_rsa_oaeppss_nid2name(ossl_rsa_pss_params_30_hashalg(pss_params));
    if (mdname == ((void *)0) || !OSSL_PARAM_set_utf8_string(p.mandatory_digest, mdname))
      return 0;
  }
  return (rsa_type != 4096 || ossl_rsa_pss_params_30_todata_parsed(pss_params, ((void *)0), &p)) && ossl_rsa_todata_parsed(rsa, ((void *)0), &p, 1);
}

c_fn static int rsa_get_params(void * key, OSSL_PARAM * params) {
  return common_get_params(key, params, rsa_get_params_decoder);
}

c_fn static int rsapss_get_params(void * key, OSSL_PARAM * params) {
  return common_get_params(key, params, rsapss_get_params_decoder);
}

c_fn static const OSSL_PARAM * rsa_gettable_params(void * provctx) {
  return rsa_get_params_list;
}

c_fn static const OSSL_PARAM * rsapss_gettable_params(void * provctx) {
  return rsapss_get_params_list;
}

c_fn static int rsa_validate(const void * keydata, int selection, int checktype) {
  const RSA * rsa = keydata;
  int ok = 1;
  if (!ossl_prov_is_running())
    return 0;
  if ((selection & ((1 | 2) | 128)) == 0)
    return 1;
  if ((selection & (1 | 2)) == (1 | 2)) {
    ok = ok && ossl_rsa_validate_pairwise(rsa);
  } else {
    if ((selection & 1) != 0)
      ok = ok && ossl_rsa_validate_private(rsa);
    if ((selection & 2) != 0)
      ok = ok && ossl_rsa_validate_public(rsa);
  }
  return ok;
}

c_struct rsa_gen_ctx {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  int rsa_type;
  size_t nbits;
  BIGNUM * pub_exp;
  size_t primes;
  RSA_PSS_PARAMS_30 pss_params;
  int pss_defaults_set;
  OSSL_CALLBACK * cb;
  void * cbarg;
  uint32_t a;
  uint32_t b;
};

c_fn static int rsa_gencb(int p, int n, BN_GENCB * cb) {
  struct rsa_gen_ctx * gctx = BN_GENCB_get_arg(cb);
  OSSL_PARAM params[3] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_int(OSSL_GEN_PARAM_potential, &p);
  params[1] = OSSL_PARAM_construct_int(OSSL_GEN_PARAM_iteration, &n);
  return gctx->cb(params, gctx->cbarg);
}

c_fn static void * gen_init(void * provctx, int selection, int rsa_type, const OSSL_PARAM * params) {
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((provctx));
  struct rsa_gen_ctx * gctx = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if ((selection & (1 | 2)) == 0)
    return ((void *)0);
  if ((gctx = CRYPTO_zalloc((sizeof((*gctx))), "providers/implementations/keymgmt/rsa_kmgmt.c", 551)) != ((void *)0)) {
    gctx->libctx = libctx;
    if ((gctx->pub_exp = BN_new()) == ((void *)0) || !BN_set_word(gctx->pub_exp, 65537L)) {
      goto err;
    }
    gctx->nbits = 2048;
    gctx->primes = 2;
    gctx->rsa_type = rsa_type;
  } else {
    goto err;
  }
  if (!rsa_gen_set_params(gctx, params))
    goto err;
  return gctx;
  err:
  if (gctx != ((void *)0))
    BN_free(gctx->pub_exp);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/rsa_kmgmt.c", 571);
  return ((void *)0);
}

c_fn static void * rsa_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return gen_init(provctx, selection, 0, params);
}

c_fn static void * rsapss_gen_init(void * provctx, int selection, const OSSL_PARAM * params) {
  return gen_init(provctx, selection, 4096, params);
}

c_fn static int rsa_gen_set_params(void * genctx, const OSSL_PARAM * params) {
  struct rsa_gen_ctx * gctx = genctx;
  RSA_PARAMS p;
  if (gctx == ((void *)0))
    return 0;
  switch (gctx->rsa_type) {
  case 0:
    if (!rsa_gen_set_params_decoder(params, &p))
      return 0;
  break;
  case 4096:
    if (!rsapss_gen_set_params_decoder(params, &p))
      return 0;
  break;
  default:
    return 0;
  }
  if (p.bits != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.bits, &gctx->nbits))
      return 0;
    if (gctx->nbits < 512) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/rsa_kmgmt.c", 616, __func__), ERR_set_error)((57), (171), ((void *)0));
      return 0;
    }
  }
  if (p.primes != ((void *)0) && !OSSL_PARAM_get_size_t(p.primes, &gctx->primes))
    return 0;
  if (p.e != ((void *)0) && !OSSL_PARAM_get_BN(p.e, &gctx->pub_exp))
    return 0;
  if (p.a != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.a, &gctx->a))
      return 0;
    if (gctx->a != 0 && (gctx->a > 7 || (gctx->a & 1) == 0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/rsa_kmgmt.c", 629, __func__), ERR_set_error)((57), (115), ((void *)0));
      return 0;
    }
  }
  if (p.b != ((void *)0)) {
    if (!OSSL_PARAM_get_uint32(p.b, &gctx->b))
      return 0;
    if (gctx->b != 0 && (gctx->b > 7 || (gctx->b & 1) == 0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/keymgmt/rsa_kmgmt.c", 638, __func__), ERR_set_error)((57), (115), ((void *)0));
      return 0;
    }
  }
  if (gctx->rsa_type == 4096 && !pss_params_fromdata(&gctx->pss_params, &gctx->pss_defaults_set, &p, gctx->rsa_type, gctx->libctx))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * rsa_gen_settable_params(void * genctx, void * provctx) {
  return rsa_gen_set_params_list;
}

c_fn static const OSSL_PARAM * rsapss_gen_settable_params(void * genctx, void * provctx) {
  return rsapss_gen_set_params_list;
}

c_fn static void * rsa_gen(void * genctx, OSSL_CALLBACK * osslcb, void * cbarg) {
  struct rsa_gen_ctx * gctx = genctx;
  RSA * rsa = ((void *)0);
  RSA * rsa_tmp = ((void *)0);
  BN_GENCB * gencb = ((void *)0);
  if (!ossl_prov_is_running() || gctx == ((void *)0))
    return ((void *)0);
  switch (gctx->rsa_type) {
  case 0:
    if (!ossl_rsa_pss_params_30_is_unrestricted(&gctx->pss_params))
      goto err;
  break;
  case 4096:
    break;
  default:
    return ((void *)0);
  }
  if ((rsa_tmp = ossl_rsa_new_with_ctx(gctx->libctx)) == ((void *)0))
    return ((void *)0);
  gctx->cb = osslcb;
  gctx->cbarg = cbarg;
  gencb = BN_GENCB_new();
  if (gencb != ((void *)0))
    BN_GENCB_set(gencb, rsa_gencb, genctx);
  if (!ossl_rsa_generate_multi_prime_key(rsa_tmp, (int)gctx->nbits, (int)gctx->primes, gctx->pub_exp, gencb, gctx->a, gctx->b))
    goto err;
  if (!ossl_rsa_pss_params_30_copy(ossl_rsa_get0_pss_params_30(rsa_tmp), &gctx->pss_params))
    goto err;
  RSA_clear_flags(rsa_tmp, 61440);
  RSA_set_flags(rsa_tmp, gctx->rsa_type);
  rsa = rsa_tmp;
  rsa_tmp = ((void *)0);
  err:
  BN_GENCB_free(gencb);
  RSA_free(rsa_tmp);
  return rsa;
}

c_fn static void rsa_gen_cleanup(void * genctx) {
  struct rsa_gen_ctx * gctx = genctx;
  if (gctx == ((void *)0))
    return;
  BN_clear_free(gctx->pub_exp);
  CRYPTO_free(gctx, "providers/implementations/keymgmt/rsa_kmgmt.c", 760);
}

c_fn static void * common_load(const void * reference, size_t reference_sz, int expected_rsa_type) {
  RSA * rsa = ((void *)0);
  if (ossl_prov_is_running() && reference_sz == (sizeof((rsa)))) {
    rsa = *(RSA * *)reference;
    if (RSA_test_flags(rsa, 61440) != expected_rsa_type)
      return ((void *)0);
    *(RSA * *)reference = ((void *)0);
    return rsa;
  }
  return ((void *)0);
}

c_fn static void * rsa_load(const void * reference, size_t reference_sz) {
  return common_load(reference, reference_sz, 0);
}

c_fn static void * rsapss_load(const void * reference, size_t reference_sz) {
  return common_load(reference, reference_sz, 4096);
}

c_fn static void * rsa_dup(const void * keydata_from, int selection) {
  if (ossl_prov_is_running() && (selection & (1 | 2)) != 0)
    return ossl_rsa_dup(keydata_from, selection);
  return ((void *)0);
}

c_fn static const char * rsa_query_operation_name(int operation_id) {
  return "RSA";
}

c_global const OSSL_DISPATCH ossl_rsa_keymgmt_functions[20] = {
  { 1, (void (*)(void))rsa_newdata }, { 17, (void (*)(void))rsa_newdata_ex }, { 2, (void (*)(void))rsa_gen_init }, { 4, (void (*)(void))rsa_gen_set_params }, { 5, (void (*)(void))rsa_gen_settable_params }, { 6, (void (*)(void))rsa_gen }, { 7, (void (*)(void))rsa_gen_cleanup }, { 8, (void (*)(void))rsa_load },
  { 10, (void (*)(void))rsa_freedata }, { 11, (void (*)(void))rsa_get_params }, { 12, (void (*)(void))rsa_gettable_params }, { 21, (void (*)(void))rsa_has }, { 23, (void (*)(void))rsa_match }, { 22, (void (*)(void))rsa_validate }, { 40, (void (*)(void))rsa_import }, { 41, (void (*)(void))rsa_import_types },
  { 42, (void (*)(void))rsa_export }, { 43, (void (*)(void))rsa_export_types }, { 44, (void (*)(void))rsa_dup }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_rsapss_keymgmt_functions[21] = {
  { 1, (void (*)(void))rsapss_newdata }, { 17, (void (*)(void))rsapss_newdata_ex }, { 2, (void (*)(void))rsapss_gen_init }, { 4, (void (*)(void))rsa_gen_set_params }, { 5, (void (*)(void))rsapss_gen_settable_params }, { 6, (void (*)(void))rsa_gen }, { 7, (void (*)(void))rsa_gen_cleanup }, { 8, (void (*)(void))rsapss_load },
  { 10, (void (*)(void))rsa_freedata }, { 11, (void (*)(void))rsapss_get_params }, { 12, (void (*)(void))rsapss_gettable_params }, { 21, (void (*)(void))rsa_has }, { 23, (void (*)(void))rsa_match }, { 22, (void (*)(void))rsa_validate }, { 40, (void (*)(void))rsa_import }, { 41, (void (*)(void))rsapss_import_types },
  { 42, (void (*)(void))rsa_export }, { 43, (void (*)(void))rsapss_export_types }, { 20, (void (*)(void))rsa_query_operation_name }, { 44, (void (*)(void))rsa_dup }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.RsaKmgmt
