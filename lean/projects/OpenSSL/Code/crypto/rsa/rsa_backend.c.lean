import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaBackend

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_backend.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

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

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct rsa_meth_st;

c_typedef struct rsa_meth_st RSA_METHOD;

c_fwd struct rsa_pss_params_st;

c_typedef struct rsa_pss_params_st RSA_PSS_PARAMS;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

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

c_typedef void CRYPTO_RWLOCK;

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_dup_ex_data(int class_index, CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_clear_free(BIGNUM * a);

c_proto void BN_free(BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val);

c_proto int OSSL_PARAM_get_utf8_ptr(const OSSL_PARAM * p, const char * * val);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t);

c_proto long ASN1_INTEGER_get(const ASN1_INTEGER * a);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto extern int RSA_bits(const RSA * rsa);

c_proto extern int RSA_set0_key(RSA * r, BIGNUM * n, BIGNUM * e, BIGNUM * d);

c_proto extern int RSA_set0_factors(RSA * r, BIGNUM * p, BIGNUM * q);

c_proto extern void RSA_get0_key(const RSA * r, const BIGNUM * * n, const BIGNUM * * e, const BIGNUM * * d);

c_proto extern const RSA_PSS_PARAMS * RSA_get0_pss_params(const RSA * r);

c_proto extern void RSA_clear_flags(RSA * r, int flags);

c_proto extern void RSA_set_flags(RSA * r, int flags);

c_proto extern void RSA_free(RSA * r);

c_proto extern const RSA_METHOD * RSA_get_method(const RSA * rsa);

c_proto extern const RSA_METHOD * RSA_PKCS1_OpenSSL(void);

c_proto extern RSA * d2i_RSAPrivateKey(RSA * * a, const unsigned char * * in, long len);

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

c_proto extern void RSA_PSS_PARAMS_free(RSA_PSS_PARAMS * a);

c_proto extern const ASN1_ITEM * RSA_PSS_PARAMS_it(void);

c_proto extern RSA_PSS_PARAMS * RSA_PSS_PARAMS_dup(const RSA_PSS_PARAMS * a);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_proto const EVP_MD * ossl_x509_algor_get_md(X509_ALGOR * alg);

c_proto X509_ALGOR * ossl_x509_algor_mgf1_decode(X509_ALGOR * alg);

c_proto int ossl_param_build_set_int(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, int num);

c_proto int ossl_param_build_set_utf8_string(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const char * buf);

c_proto int ossl_param_build_set_bn(OSSL_PARAM_BLD * bld, OSSL_PARAM * p, const char * key, const BIGNUM * bn);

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

c_proto int ossl_rsa_pss_params_30_set_defaults(RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_is_unrestricted(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_set_hashalg(RSA_PSS_PARAMS_30 * rsa_pss_params, int hashalg_nid);

c_proto int ossl_rsa_pss_params_30_set_maskgenhashalg(RSA_PSS_PARAMS_30 * rsa_pss_params, int maskgenhashalg_nid);

c_proto int ossl_rsa_pss_params_30_set_saltlen(RSA_PSS_PARAMS_30 * rsa_pss_params, int saltlen);

c_proto int ossl_rsa_pss_params_30_set_trailerfield(RSA_PSS_PARAMS_30 * rsa_pss_params, int trailerfield);

c_proto int ossl_rsa_pss_params_30_hashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_maskgenalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_maskgenhashalg(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_saltlen(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto int ossl_rsa_pss_params_30_trailerfield(const RSA_PSS_PARAMS_30 * rsa_pss_params);

c_proto const char * ossl_rsa_mgf_nid2name(int mgf);

c_proto int ossl_rsa_oaeppss_md2nid(const EVP_MD * md);

c_proto const char * ossl_rsa_oaeppss_nid2name(int md);

c_proto RSA * ossl_rsa_new_with_ctx(OSSL_LIB_CTX * libctx);

c_proto int ossl_rsa_set0_all_params(RSA * r, struct stack_st_BIGNUM * primes, struct stack_st_BIGNUM * exps, struct stack_st_BIGNUM * coeffs);

c_proto int ossl_rsa_get0_all_params(RSA * r, struct stack_st_BIGNUM_const * primes, struct stack_st_BIGNUM_const * exps, struct stack_st_BIGNUM_const * coeffs);

c_proto int ossl_rsa_is_foreign(const RSA * rsa);

c_proto int ossl_rsa_todata_parsed(RSA * rsa, OSSL_PARAM_BLD * bld, const RSA_PARAMS * params, int include_private);

c_proto int ossl_rsa_fromdata_parsed(RSA * rsa, const RSA_PARAMS * params, int include_private);

c_proto int ossl_rsa_pss_params_30_todata_parsed(const RSA_PSS_PARAMS_30 * pss, OSSL_PARAM_BLD * bld, const RSA_PARAMS * params);

c_proto int ossl_rsa_pss_params_30_fromdata_parsed(RSA_PSS_PARAMS_30 * pss_params, int * defaults_set, const RSA_PARAMS * params, OSSL_LIB_CTX * libctx);

c_proto int ossl_rsa_set0_pss_params(RSA * r, RSA_PSS_PARAMS * pss);

c_proto int ossl_rsa_pss_get_param_unverified(const RSA_PSS_PARAMS * pss, const EVP_MD * * pmd, const EVP_MD * * pmgf1md, int * psaltlen, int * ptrailerField);

c_proto RSA_PSS_PARAMS * ossl_rsa_pss_decode(const X509_ALGOR * alg);

c_proto int ossl_rsa_param_decode(RSA * rsa, const X509_ALGOR * alg);

c_global extern const char * ossl_rsa_mp_factor_names[];

c_global extern const char * ossl_rsa_mp_exp_names[];

c_global extern const char * ossl_rsa_mp_coeff_names[];

c_proto int ossl_rsa_check_factors(RSA * r);

c_pp "__attribute__((unused))"
c_fn static int rsa_key_fromdata_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 428, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 443, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 458, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 533, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 549, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 567, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 585, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 603, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 621, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 639, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 657, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 675, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 711, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 763, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 776, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 791, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 807, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 825, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 843, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 861, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 879, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 897, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 915, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 977, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 990, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1005, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1021, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1039, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1057, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1075, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1093, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1111, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1129, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_fn static int rsa_key_todata_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_rsa_coefficient1 ? 1373 : s == OSSL_PKEY_PARAM_rsa_coefficient2 ? 1390 : s == OSSL_PKEY_PARAM_rsa_coefficient3 ? 1407 : s == OSSL_PKEY_PARAM_rsa_coefficient4 ? 1424 : s == OSSL_PKEY_PARAM_rsa_coefficient5 ? 1441 : s == OSSL_PKEY_PARAM_rsa_coefficient6 ? 1458 : s == OSSL_PKEY_PARAM_rsa_coefficient7 ? 1475 : s == OSSL_PKEY_PARAM_rsa_coefficient8 ? 1492 : s == OSSL_PKEY_PARAM_rsa_coefficient9 ? 1509 : s == OSSL_PKEY_PARAM_rsa_d ? 25 : s == OSSL_PKEY_PARAM_rsa_e ? 191 : s == OSSL_PKEY_PARAM_rsa_exponent1 ? 2313 : s == OSSL_PKEY_PARAM_rsa_exponent10 ? 2043 : s == OSSL_PKEY_PARAM_rsa_exponent2 ? 2327 : s == OSSL_PKEY_PARAM_rsa_exponent3 ? 2341 : s == OSSL_PKEY_PARAM_rsa_exponent4 ? 2355 : s == OSSL_PKEY_PARAM_rsa_exponent5 ? 2369 : s == OSSL_PKEY_PARAM_rsa_exponent6 ? 2383 : s == OSSL_PKEY_PARAM_rsa_exponent7 ? 2397 : s == OSSL_PKEY_PARAM_rsa_exponent8 ? 2411 : s == OSSL_PKEY_PARAM_rsa_exponent9 ? 2425 : s == OSSL_PKEY_PARAM_rsa_factor1 ? 2984 : s == OSSL_PKEY_PARAM_rsa_factor10 ? 2741 : s == OSSL_PKEY_PARAM_rsa_factor2 ? 2996 : s == OSSL_PKEY_PARAM_rsa_factor3 ? 3008 : s == OSSL_PKEY_PARAM_rsa_factor4 ? 3020 : s == OSSL_PKEY_PARAM_rsa_factor5 ? 3032 : s == OSSL_PKEY_PARAM_rsa_factor6 ? 3044 : s == OSSL_PKEY_PARAM_rsa_factor7 ? 3056 : s == OSSL_PKEY_PARAM_rsa_factor8 ? 3068 : s == OSSL_PKEY_PARAM_rsa_factor9 ? 3080 : s == OSSL_PKEY_PARAM_rsa_n ? 122 : -1) {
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1607, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1622, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1637, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1796, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1812, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1830, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1848, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1866, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1884, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1902, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1920, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                          (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 1938, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                      (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2014, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                      return 0;
                                    }
                                  r->mp.exps[9] = (OSSL_PARAM *)p;
                                  break;
                                  }
                                break;
                                case '\x00':
                                  ossl_pkey_param_rsa_exponent1:
                                  if (__builtin_expect(!!(r->mp.exps[0] != ((void *)0)), 0)) {
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2027, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2042, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2058, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2076, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2094, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2112, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2130, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2148, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                    (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2166, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2228, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                              r->mp.factors[9] = (OSSL_PARAM *)p;
                              break;
                              }
                            break;
                            case '\x00':
                              ossl_pkey_param_rsa_factor1:
                              if (__builtin_expect(!!(r->mp.factors[0] != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2241, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2256, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2272, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2290, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2308, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2326, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2344, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2362, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2380, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
c_fn static int rsa_pss_fromdata_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2476, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2500, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->mgf1_digest = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_pkey_param_rsa_maskgenfunc:
              if (__builtin_expect(!!(r->maskgenfunc != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2511, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2525, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest_props = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("altlen", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_pss_saltlen:
          if (__builtin_expect(!!(r->pss_saltlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2537, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pss_saltlen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static int rsa_pss_todata_decoder(const OSSL_PARAM * p, struct rsa_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_PKEY_PARAM_rsa_digest ? 1366 : s == OSSL_PKEY_PARAM_rsa_maskgenfunc ? 4071 : s == OSSL_PKEY_PARAM_rsa_mgf1_digest ? 2780 : s == OSSL_PKEY_PARAM_rsa_pss_saltlen ? 3770 : -1) {
        default:
          break;
        case 1366:
          goto ossl_pkey_param_rsa_digest;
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
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2605, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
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
                  (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2629, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->mgf1_digest = (OSSL_PARAM *)p;
              }
            break;
            case '\x00':
              ossl_pkey_param_rsa_maskgenfunc:
              if (__builtin_expect(!!(r->maskgenfunc != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2640, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
            r->maskgenfunc = (OSSL_PARAM *)p;
            }
          }
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("altlen", s + 1) == 0), 1)) {
          ossl_pkey_param_rsa_pss_saltlen:
          if (__builtin_expect(!!(r->pss_saltlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("include/crypto/rsa_params.h", 2654, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->pss_saltlen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto int ossl_rsa_multip_calc_product(RSA * rsa);

c_proto int ossl_rsa_sp800_56b_derive_params_from_pq(RSA * rsa, int nbits, const BIGNUM * e, BN_CTX * ctx);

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

c_fn static int collect_numbers(struct stack_st_BIGNUM * numbers, OSSL_PARAM *const * params, size_t num_params) {
  size_t i;
  if (numbers == ((void *)0))
    return 0;
  for (i = 0; i < num_params; i++) {
    if (params[i] != ((void *)0)) {
      BIGNUM * tmp = ((void *)0);
      if (!OSSL_PARAM_get_BN(params[i], &tmp))
        return 0;
      if (sk_BIGNUM_push(numbers, tmp) == 0) {
        BN_clear_free(tmp);
        return 0;
      }
    }
  }
  return 1;
}

c_fn int ossl_rsa_fromdata_parsed(RSA * rsa, const RSA_PARAMS * p, int include_private) {
  BIGNUM * n = ((void *)0);
  BIGNUM * e = ((void *)0);
  BIGNUM * d = ((void *)0);
  struct stack_st_BIGNUM * factors = ((void *)0);
  struct stack_st_BIGNUM * exps = ((void *)0);
  struct stack_st_BIGNUM * coeffs = ((void *)0);
  int is_private = 0;
  int derive_from_pq = 0;
  BN_CTX * ctx = ((void *)0);
  if (rsa == ((void *)0) || p == ((void *)0))
    return 0;
  if ((p->n == ((void *)0) || !OSSL_PARAM_get_BN(p->n, &n)) || (p->e == ((void *)0) || !OSSL_PARAM_get_BN(p->e, &e))) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 77, __func__), ERR_set_error)((4), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (include_private) {
    if ((p->derive != ((void *)0)) && !OSSL_PARAM_get_int(p->derive, &derive_from_pq))
      goto err;
    if (p->d != ((void *)0) && !OSSL_PARAM_get_BN(p->d, &d)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 87, __func__), ERR_set_error)((4), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (derive_from_pq) {
      ctx = BN_CTX_new_ex(rsa->libctx);
      if (ctx == ((void *)0))
        goto err;
      if (p->mp.factors[0] == ((void *)0) || p->mp.factors[1] == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 98, __func__), ERR_set_error)((4), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    }
  }
  is_private = (d != ((void *)0));
  if (!RSA_set0_key(rsa, n, e, d))
    goto err;
  n = e = d = ((void *)0);
  if (is_private) {
    if (!collect_numbers(factors = sk_BIGNUM_new_null(), p->mp.factors, ((sizeof((p->mp.factors))) / (sizeof(((p->mp.factors)[0]))))) || !collect_numbers(exps = sk_BIGNUM_new_null(), p->mp.exps, ((sizeof((p->mp.exps))) / (sizeof(((p->mp.exps)[0]))))) || !collect_numbers(coeffs = sk_BIGNUM_new_null(), p->mp.coeffs, ((sizeof((p->mp.coeffs))) / (sizeof(((p->mp.coeffs)[0]))))))
      goto err;
    if (derive_from_pq && sk_BIGNUM_num(exps) == 0 && sk_BIGNUM_num(coeffs) == 0) {
      if (sk_BIGNUM_num(factors) < 2) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 126, __func__), ERR_set_error)((4), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (sk_BIGNUM_num(factors) > 2 && (p->n == ((void *)0) || p->d == ((void *)0))) {
        (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 136, __func__), ERR_set_error)((4), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
      if (sk_BIGNUM_num(factors) == 2) {
        if (!RSA_set0_factors(rsa, sk_BIGNUM_value(factors, 0), sk_BIGNUM_value(factors, 1))) {
          (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 145, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        sk_BIGNUM_pop(factors);
        sk_BIGNUM_pop(factors);
        if (!ossl_rsa_sp800_56b_derive_params_from_pq(rsa, RSA_bits(rsa), ((void *)0), ctx)) {
          (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 164, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
      } else {
        if (!ossl_rsa_multiprime_derive(rsa, factors, exps, coeffs)) {
          (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 174, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        if (!ossl_rsa_set0_all_params(rsa, factors, exps, coeffs)) {
          (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 183, __func__), ERR_set_error)((4), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
      }
    } else {
      if (sk_BIGNUM_num(factors) != 0 && !ossl_rsa_set0_all_params(rsa, factors, exps, coeffs))
        goto err;
    }
    if (sk_BIGNUM_num(factors) != 0 || sk_BIGNUM_num(exps) != 0 || sk_BIGNUM_num(coeffs) != 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 207, __func__), ERR_set_error)(4, (259 | ((1 << 18L) | (2 << 18L))), "There are %d, %d, %d elements left on our factors, exps, coeffs stacks\x0a", sk_BIGNUM_num(factors), sk_BIGNUM_num(exps), sk_BIGNUM_num(coeffs));
      goto err;
    }
  }
  if (!ossl_rsa_check_factors(rsa)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 216, __func__), ERR_set_error)(4, 171, "RSA factors/exponents are too big for n-modulus\x0a");
    goto err;
  }
  sk_BIGNUM_free(factors);
  sk_BIGNUM_free(exps);
  sk_BIGNUM_free(coeffs);
  BN_CTX_free(ctx);
  return 1;
  err:
  BN_free(n);
  BN_free(e);
  BN_free(d);
  sk_BIGNUM_pop_free(factors, BN_clear_free);
  sk_BIGNUM_pop_free(exps, BN_clear_free);
  sk_BIGNUM_pop_free(coeffs, BN_clear_free);
  BN_CTX_free(ctx);
  return 0;
}

c_fn int ossl_rsa_fromdata(RSA * rsa, const OSSL_PARAM * params, int include_private) {
  RSA_PARAMS p;
  if (!rsa_key_fromdata_decoder(params, &p))
    return 0;
  return ossl_rsa_fromdata_parsed(rsa, &p, include_private);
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

c_fn static int rsa_set_multi_key_bn(OSSL_PARAM_BLD * bld, OSSL_PARAM *const * params, size_t num_params, const char * * names, struct stack_st_BIGNUM_const * numbers) {
  int i;
  int num_numbers = sk_BIGNUM_const_num(numbers);
  for (i = 0; i < num_numbers && (size_t)i < num_params && names[i] != ((void *)0); i++) {
    const BIGNUM * bn = sk_BIGNUM_const_value(numbers, i);
    OSSL_PARAM * p = bld == ((void *)0) ? params[i] : ((void *)0);
    if (bn != ((void *)0) && !ossl_param_build_set_bn(bld, p, names[i], bn))
      return 0;
  }
  return 1;
}

c_fn int ossl_rsa_todata_parsed(RSA * rsa, OSSL_PARAM_BLD * bld, const RSA_PARAMS * p, int include_private) {
  int ret = 0;
  const BIGNUM * rsa_d = ((void *)0);
  const BIGNUM * rsa_n = ((void *)0);
  const BIGNUM * rsa_e = ((void *)0);
  struct stack_st_BIGNUM_const * factors = sk_BIGNUM_const_new_null();
  struct stack_st_BIGNUM_const * exps = sk_BIGNUM_const_new_null();
  struct stack_st_BIGNUM_const * coeffs = sk_BIGNUM_const_new_null();
  if (rsa == ((void *)0) || (bld == ((void *)0) && p == ((void *)0)) || factors == ((void *)0) || exps == ((void *)0) || coeffs == ((void *)0))
    goto err;
  RSA_get0_key(rsa, &rsa_n, &rsa_e, &rsa_d);
  ossl_rsa_get0_all_params(rsa, factors, exps, coeffs);
  if (!ossl_param_build_set_bn(bld, p == ((void *)0) ? ((void *)0) : p->n, OSSL_PKEY_PARAM_rsa_n, rsa_n) || !ossl_param_build_set_bn(bld, p == ((void *)0) ? ((void *)0) : p->e, OSSL_PKEY_PARAM_rsa_e, rsa_e))
    goto err;
  if (include_private && rsa_d != ((void *)0)) {
    if (!ossl_param_build_set_bn(bld, p == ((void *)0) ? ((void *)0) : p->d, OSSL_PKEY_PARAM_rsa_d, rsa_d) || !rsa_set_multi_key_bn(bld, p == ((void *)0) ? ((void *)0) : p->mp.factors, 10, ossl_rsa_mp_factor_names, factors) || !rsa_set_multi_key_bn(bld, p == ((void *)0) ? ((void *)0) : p->mp.exps, 10, ossl_rsa_mp_exp_names, exps) || !rsa_set_multi_key_bn(bld, p == ((void *)0) ? ((void *)0) : p->mp.coeffs, 10 - 1, ossl_rsa_mp_coeff_names, coeffs))
      goto err;
  }
  ret = 1;
  err:
  sk_BIGNUM_const_free(factors);
  sk_BIGNUM_const_free(exps);
  sk_BIGNUM_const_free(coeffs);
  return ret;
}

c_fn int ossl_rsa_todata(RSA * rsa, OSSL_PARAM_BLD * bld, OSSL_PARAM * params, int include_private) {
  RSA_PARAMS p;
  if (params != ((void *)0)) {
    if (!rsa_key_todata_decoder(params, &p))
      return 0;
    return ossl_rsa_todata_parsed(rsa, bld, &p, include_private);
  }
  return ossl_rsa_todata_parsed(rsa, bld, ((void *)0), include_private);
}

c_fn int ossl_rsa_pss_params_30_todata_parsed(const RSA_PSS_PARAMS_30 * pss, OSSL_PARAM_BLD * bld, const RSA_PARAMS * p) {
  if (bld == ((void *)0) && p == ((void *)0))
    return 0;
  if (!ossl_rsa_pss_params_30_is_unrestricted(pss)) {
    int hashalg_nid = ossl_rsa_pss_params_30_hashalg(pss);
    int maskgenalg_nid = ossl_rsa_pss_params_30_maskgenalg(pss);
    int maskgenhashalg_nid = ossl_rsa_pss_params_30_maskgenhashalg(pss);
    int saltlen = ossl_rsa_pss_params_30_saltlen(pss);
    int default_hashalg_nid = ossl_rsa_pss_params_30_hashalg(((void *)0));
    int default_maskgenalg_nid = ossl_rsa_pss_params_30_maskgenalg(((void *)0));
    int default_maskgenhashalg_nid = ossl_rsa_pss_params_30_maskgenhashalg(((void *)0));
    const char * mdname = (hashalg_nid == default_hashalg_nid ? ((void *)0) : ossl_rsa_oaeppss_nid2name(hashalg_nid));
    const char * mgfname = (maskgenalg_nid == default_maskgenalg_nid ? ((void *)0) : ossl_rsa_oaeppss_nid2name(maskgenalg_nid));
    const char * mgf1mdname = (maskgenhashalg_nid == default_maskgenhashalg_nid ? ((void *)0) : ossl_rsa_oaeppss_nid2name(maskgenhashalg_nid));
    const char * key_md = OSSL_PKEY_PARAM_rsa_digest;
    const char * key_mgf = OSSL_PKEY_PARAM_rsa_maskgenfunc;
    const char * key_mgf1_md = OSSL_PKEY_PARAM_rsa_mgf1_digest;
    const char * key_saltlen = OSSL_PKEY_PARAM_rsa_pss_saltlen;
    if ((mdname != ((void *)0) && !ossl_param_build_set_utf8_string(bld, p == ((void *)0) ? ((void *)0) : p->digest, key_md, mdname)) || (mgfname != ((void *)0) && !ossl_param_build_set_utf8_string(bld, p == ((void *)0) ? ((void *)0) : p->maskgenfunc, key_mgf, mgfname)) || (mgf1mdname != ((void *)0) && !ossl_param_build_set_utf8_string(bld, p == ((void *)0) ? ((void *)0) : p->mgf1_digest, key_mgf1_md, mgf1mdname)) || (!ossl_param_build_set_int(bld, p == ((void *)0) ? ((void *)0) : p->pss_saltlen, key_saltlen, saltlen)))
      return 0;
  }
  return 1;
}

c_fn int ossl_rsa_pss_params_30_todata(const RSA_PSS_PARAMS_30 * pss, OSSL_PARAM_BLD * bld, OSSL_PARAM * params) {
  RSA_PARAMS p;
  if (params != ((void *)0)) {
    if (!rsa_pss_todata_decoder(params, &p))
      return 0;
    return ossl_rsa_pss_params_30_todata_parsed(pss, bld, &p);
  }
  return ossl_rsa_pss_params_30_todata_parsed(pss, bld, ((void *)0));
}

c_fn int ossl_rsa_pss_params_30_fromdata_parsed(RSA_PSS_PARAMS_30 * pss_params, int * defaults_set, const RSA_PARAMS * p, OSSL_LIB_CTX * libctx) {
  const char * propq = ((void *)0);
  EVP_MD * md = ((void *)0);
  EVP_MD * mgf1md = ((void *)0);
  int saltlen;
  int ret = 0;
  if (pss_params == ((void *)0) || defaults_set == ((void *)0) || p == ((void *)0))
    return 0;
  if (p->digest_props != ((void *)0)) {
    if (p->digest_props->data_type == 4)
      propq = p->digest_props->data;
    else
      if (!OSSL_PARAM_get_utf8_ptr(p->digest_props, &propq))
        return 0;
  }
  if (!*defaults_set && (p->digest != ((void *)0) || p->maskgenfunc != ((void *)0) || p->mgf1_digest != ((void *)0) || p->pss_saltlen != ((void *)0))) {
    if (!ossl_rsa_pss_params_30_set_defaults(pss_params))
      return 0;
    *defaults_set = 1;
  }
  if (p->maskgenfunc != ((void *)0)) {
    int default_maskgenalg_nid = ossl_rsa_pss_params_30_maskgenalg(((void *)0));
    const char * mgfname = ((void *)0);
    if (p->maskgenfunc->data_type == 4)
      mgfname = p->maskgenfunc->data;
    else
      if (!OSSL_PARAM_get_utf8_ptr(p->maskgenfunc, &mgfname))
        return 0;
    if (mgfname == ((void *)0) || OPENSSL_strcasecmp(mgfname, ossl_rsa_mgf_nid2name(default_maskgenalg_nid)) != 0)
      return 0;
  }
  if (p->digest != ((void *)0)) {
    const char * mdname = ((void *)0);
    if (p->digest->data_type == 4)
      mdname = p->digest->data;
    else
      if (!OSSL_PARAM_get_utf8_ptr(p->digest, &mdname))
        goto err;
    if ((md = EVP_MD_fetch(libctx, mdname, propq)) == ((void *)0) || !ossl_rsa_pss_params_30_set_hashalg(pss_params, ossl_rsa_oaeppss_md2nid(md)))
      goto err;
  }
  if (p->mgf1_digest != ((void *)0)) {
    const char * mgf1mdname = ((void *)0);
    if (p->mgf1_digest->data_type == 4)
      mgf1mdname = p->mgf1_digest->data;
    else
      if (!OSSL_PARAM_get_utf8_ptr(p->mgf1_digest, &mgf1mdname))
        goto err;
    if ((mgf1md = EVP_MD_fetch(libctx, mgf1mdname, propq)) == ((void *)0) || !ossl_rsa_pss_params_30_set_maskgenhashalg(pss_params, ossl_rsa_oaeppss_md2nid(mgf1md)))
      goto err;
  }
  if (p->pss_saltlen != ((void *)0)) {
    if (!OSSL_PARAM_get_int(p->pss_saltlen, &saltlen) || !ossl_rsa_pss_params_30_set_saltlen(pss_params, saltlen))
      goto err;
  }
  ret = 1;
  err:
  EVP_MD_free(md);
  EVP_MD_free(mgf1md);
  return ret;
}

c_fn int ossl_rsa_pss_params_30_fromdata(RSA_PSS_PARAMS_30 * pss_params, int * defaults_set, const OSSL_PARAM * params, OSSL_LIB_CTX * libctx) {
  RSA_PARAMS p;
  if (!rsa_pss_fromdata_decoder(params, &p))
    return 0;
  return ossl_rsa_pss_params_30_fromdata_parsed(pss_params, defaults_set, &p, libctx);
}

c_fn int ossl_rsa_is_foreign(const RSA * rsa) {
  if (RSA_get_method(rsa) != RSA_PKCS1_OpenSSL())
    return 1;
  return 0;
}

c_fn static inline int rsa_bn_dup_check(BIGNUM * * out, const BIGNUM * f) {
  if (f != ((void *)0) && (*out = BN_dup(f)) == ((void *)0))
    return 0;
  return 1;
}

c_fn RSA * ossl_rsa_dup(const RSA * rsa, int selection) {
  RSA * dupkey = ((void *)0);
  int pnum;
  int i;
  if (ossl_rsa_is_foreign(rsa))
    return ((void *)0);
  if ((dupkey = ossl_rsa_new_with_ctx(rsa->libctx)) == ((void *)0))
    return ((void *)0);
  if ((selection & (1 | 2)) != 0) {
    if (!rsa_bn_dup_check(&dupkey->n, rsa->n))
      goto err;
    if (!rsa_bn_dup_check(&dupkey->e, rsa->e))
      goto err;
  }
  if ((selection & 1) != 0) {
    if (!rsa_bn_dup_check(&dupkey->d, rsa->d))
      goto err;
    if (!rsa_bn_dup_check(&dupkey->p, rsa->p))
      goto err;
    if (!rsa_bn_dup_check(&dupkey->q, rsa->q))
      goto err;
    if (!rsa_bn_dup_check(&dupkey->dmp1, rsa->dmp1))
      goto err;
    if (!rsa_bn_dup_check(&dupkey->dmq1, rsa->dmq1))
      goto err;
    if (!rsa_bn_dup_check(&dupkey->iqmp, rsa->iqmp))
      goto err;
  }
  dupkey->version = rsa->version;
  dupkey->flags = rsa->flags;
  dupkey->pss_params = rsa->pss_params;
  if ((selection & 1) != 0 && (pnum = sk_RSA_PRIME_INFO_num(rsa->prime_infos)) > 0) {
    dupkey->prime_infos = sk_RSA_PRIME_INFO_new_reserve(((void *)0), pnum);
    if (dupkey->prime_infos == ((void *)0))
      goto err;
    for (i = 0; i < pnum; i++) {
      const RSA_PRIME_INFO * pinfo = ((void *)0);
      RSA_PRIME_INFO * duppinfo = ((void *)0);
      if ((duppinfo = CRYPTO_zalloc((sizeof((*duppinfo))), "crypto/rsa/rsa_backend.c", 576)) == ((void *)0))
        goto err;
      (void)sk_RSA_PRIME_INFO_push(dupkey->prime_infos, duppinfo);
      pinfo = sk_RSA_PRIME_INFO_value(rsa->prime_infos, i);
      if (!rsa_bn_dup_check(&duppinfo->r, pinfo->r))
        goto err;
      if (!rsa_bn_dup_check(&duppinfo->d, pinfo->d))
        goto err;
      if (!rsa_bn_dup_check(&duppinfo->t, pinfo->t))
        goto err;
    }
    if (!ossl_rsa_multip_calc_product(dupkey))
      goto err;
  }
  if (rsa->pss != ((void *)0)) {
    if ((dupkey->pss = RSA_PSS_PARAMS_dup(rsa->pss)) == ((void *)0))
      goto err;
    if (rsa->pss->maskGenAlgorithm != ((void *)0) && dupkey->pss->maskGenAlgorithm == ((void *)0)) {
      dupkey->pss->maskHash = ossl_x509_algor_mgf1_decode(rsa->pss->maskGenAlgorithm);
      if (dupkey->pss->maskHash == ((void *)0))
        goto err;
    }
  }
  if (!CRYPTO_dup_ex_data(9, &dupkey->ex_data, &rsa->ex_data))
    goto err;
  return dupkey;
  err:
  RSA_free(dupkey);
  return ((void *)0);
}

c_fn RSA_PSS_PARAMS * ossl_rsa_pss_decode(const X509_ALGOR * alg) {
  RSA_PSS_PARAMS * pss;
  pss = ASN1_TYPE_unpack_sequence((RSA_PSS_PARAMS_it()), alg->parameter);
  if (pss == ((void *)0))
    return ((void *)0);
  if (pss->maskGenAlgorithm != ((void *)0)) {
    pss->maskHash = ossl_x509_algor_mgf1_decode(pss->maskGenAlgorithm);
    if (pss->maskHash == ((void *)0)) {
      RSA_PSS_PARAMS_free(pss);
      return ((void *)0);
    }
  }
  return pss;
}

c_fn static int ossl_rsa_sync_to_pss_params_30(RSA * rsa) {
  const RSA_PSS_PARAMS * legacy_pss = ((void *)0);
  RSA_PSS_PARAMS_30 * pss = ((void *)0);
  if (rsa != ((void *)0) && (legacy_pss = RSA_get0_pss_params(rsa)) != ((void *)0) && (pss = ossl_rsa_get0_pss_params_30(rsa)) != ((void *)0)) {
    const EVP_MD * md = ((void *)0);
    const EVP_MD * mgf1md = ((void *)0);
    int md_nid;
    int mgf1md_nid;
    int saltlen;
    int trailerField;
    RSA_PSS_PARAMS_30 pss_params;
    if (!ossl_rsa_pss_get_param_unverified(legacy_pss, &md, &mgf1md, &saltlen, &trailerField))
      return 0;
    md_nid = EVP_MD_get_type(md);
    mgf1md_nid = EVP_MD_get_type(mgf1md);
    if (!ossl_rsa_pss_params_30_set_defaults(&pss_params) || !ossl_rsa_pss_params_30_set_hashalg(&pss_params, md_nid) || !ossl_rsa_pss_params_30_set_maskgenhashalg(&pss_params, mgf1md_nid) || !ossl_rsa_pss_params_30_set_saltlen(&pss_params, saltlen) || !ossl_rsa_pss_params_30_set_trailerfield(&pss_params, trailerField))
      return 0;
    *pss = pss_params;
  }
  return 1;
}

c_fn int ossl_rsa_pss_get_param_unverified(const RSA_PSS_PARAMS * pss, const EVP_MD * * pmd, const EVP_MD * * pmgf1md, int * psaltlen, int * ptrailerField) {
  RSA_PSS_PARAMS_30 pss_params;
  (void)ossl_rsa_pss_params_30_set_defaults(&pss_params);
  if (pss == ((void *)0))
    return 0;
  *pmd = ossl_x509_algor_get_md(pss->hashAlgorithm);
  if (*pmd == ((void *)0))
    return 0;
  *pmgf1md = ossl_x509_algor_get_md(pss->maskHash);
  if (*pmgf1md == ((void *)0))
    return 0;
  if (pss->saltLength)
    *psaltlen = ASN1_INTEGER_get(pss->saltLength);
  else
    *psaltlen = ossl_rsa_pss_params_30_saltlen(&pss_params);
  if (pss->trailerField)
    *ptrailerField = ASN1_INTEGER_get(pss->trailerField);
  else
    *ptrailerField = ossl_rsa_pss_params_30_trailerfield(&pss_params);
  return 1;
}

c_fn int ossl_rsa_param_decode(RSA * rsa, const X509_ALGOR * alg) {
  RSA_PSS_PARAMS * pss;
  const ASN1_OBJECT * algoid;
  const void * algp;
  int algptype;
  X509_ALGOR_get0(&algoid, &algptype, &algp, alg);
  if (OBJ_obj2nid(algoid) != 912)
    return 1;
  if (algptype == -1)
    return 1;
  if (algptype != 16) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 718, __func__), ERR_set_error)((4), (149), ((void *)0));
    return 0;
  }
  if ((pss = ossl_rsa_pss_decode(alg)) == ((void *)0) || !ossl_rsa_set0_pss_params(rsa, pss)) {
    RSA_PSS_PARAMS_free(pss);
    return 0;
  }
  if (!ossl_rsa_sync_to_pss_params_30(rsa))
    return 0;
  return 1;
}

c_fn RSA * ossl_rsa_key_from_pkcs8(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq) {
  const unsigned char * p;
  RSA * rsa;
  int pklen;
  const X509_ALGOR * alg;
  if (!PKCS8_pkey_get0(((void *)0), &p, &pklen, &alg, p8inf))
    return 0;
  rsa = d2i_RSAPrivateKey(((void *)0), &p, pklen);
  if (rsa == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_backend.c", 743, __func__), ERR_set_error)((4), ((4 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!ossl_rsa_param_decode(rsa, alg)) {
    RSA_free(rsa);
    return ((void *)0);
  }
  RSA_clear_flags(rsa, 61440);
  switch (OBJ_obj2nid(alg->algorithm)) {
  case 6:
    RSA_set_flags(rsa, 0);
  break;
  case 912:
    RSA_set_flags(rsa, 4096);
  break;
  default:
    break;
  }
  return rsa;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaBackend
