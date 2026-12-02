import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcKmeth

open C99

c_tu_begin sourceTU "crypto/ec/ec_kmeth.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct ec_key_method_st;

c_typedef struct ec_key_method_st EC_KEY_METHOD;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern const EC_KEY_METHOD * EC_KEY_get_default_method(void);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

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

c_proto EC_KEY * ossl_ec_key_new_method_int(OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_ec_key_gen(EC_KEY * eckey);

c_proto int ossl_ecdh_compute_key(unsigned char * * pout, size_t * poutlen, const EC_POINT * pub_key, const EC_KEY * ecdh);

c_struct ECDSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_proto int ossl_ecdsa_sign_setup(EC_KEY * eckey, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp);

c_proto int ossl_ecdsa_sign(int type, const unsigned char * dgst, int dlen, unsigned char * sig, unsigned int * siglen, const BIGNUM * kinv, const BIGNUM * r, EC_KEY * eckey);

c_proto ECDSA_SIG * ossl_ecdsa_sign_sig(const unsigned char * dgst, int dgst_len, const BIGNUM * in_kinv, const BIGNUM * in_r, EC_KEY * eckey);

c_proto int ossl_ecdsa_verify(int type, const unsigned char * dgst, int dgst_len, const unsigned char * sigbuf, int sig_len, EC_KEY * eckey);

c_proto int ossl_ecdsa_verify_sig(const unsigned char * dgst, int dgst_len, const ECDSA_SIG * sig, EC_KEY * eckey);

c_global static const EC_KEY_METHOD openssl_ec_key_method = {
  "OpenSSL EC_KEY method", 0, 0, 0, 0, 0, 0, 0,
  ossl_ec_key_gen, ossl_ecdh_compute_key, ossl_ecdsa_sign, ossl_ecdsa_sign_setup, ossl_ecdsa_sign_sig, ossl_ecdsa_verify, ossl_ecdsa_verify_sig
};

c_global static const EC_KEY_METHOD * default_ec_key_meth = &openssl_ec_key_method;

c_fn const EC_KEY_METHOD * EC_KEY_OpenSSL(void) {
  return &openssl_ec_key_method;
}

c_fn const EC_KEY_METHOD * EC_KEY_get_default_method(void) {
  return default_ec_key_meth;
}

c_fn void EC_KEY_set_default_method(const EC_KEY_METHOD * meth) {
  if (meth == ((void *)0))
    default_ec_key_meth = &openssl_ec_key_method;
  else
    default_ec_key_meth = meth;
}

c_fn const EC_KEY_METHOD * EC_KEY_get_method(const EC_KEY * key) {
  return key->meth;
}

c_fn int EC_KEY_set_method(EC_KEY * key, const EC_KEY_METHOD * meth) {
  void (*finish)(EC_KEY *) = key->meth->finish;
  if (finish != ((void *)0))
    finish(key);
  key->meth = meth;
  if (meth->init != ((void *)0))
    return meth->init(key);
  return 1;
}

c_fn EC_KEY * ossl_ec_key_new_method_int(OSSL_LIB_CTX * libctx, const char * propq) {
  EC_KEY * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ec/ec_kmeth.c", 74);
  if (ret == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    CRYPTO_free(ret, "crypto/ec/ec_kmeth.c", 80);
    return ((void *)0);
  }
  ret->libctx = libctx;
  if (propq != ((void *)0)) {
    ret->propq = CRYPTO_strdup(propq, "crypto/ec/ec_kmeth.c", 86);
    if (ret->propq == ((void *)0))
      goto err;
  }
  ret->meth = EC_KEY_get_default_method();
  ret->version = 1;
  if (!CRYPTO_new_ex_data(8, ret, &ret->ex_data)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_kmeth.c", 97, __func__), ERR_set_error)((16), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (ret->meth->init != ((void *)0) && ret->meth->init(ret) == 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_kmeth.c", 103, __func__), ERR_set_error)((16), ((261 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  return ret;
  err:
  EC_KEY_free(ret);
  return ((void *)0);
}

c_fn EC_KEY * EC_KEY_new_method(ENGINE * engine) {
  if (engine != ((void *)0))
    return ((void *)0);
  return ossl_ec_key_new_method_int(((void *)0), ((void *)0));
}

c_fn int ECDH_compute_key(void * out, size_t outlen, const EC_POINT * pub_key, const EC_KEY * eckey, void * (*KDF)(const void *, size_t, void *, size_t *)) {
  unsigned char * sec = ((void *)0);
  size_t seclen;
  if (eckey->meth->compute_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_kmeth.c", 130, __func__), ERR_set_error)((16), (152), ((void *)0));
    return 0;
  }
  if (outlen > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_kmeth.c", 134, __func__), ERR_set_error)((16), (161), ((void *)0));
    return 0;
  }
  if (!eckey->meth->compute_key(&sec, &seclen, pub_key, eckey))
    return 0;
  if (KDF != ((void *)0)) {
    KDF(sec, seclen, out, &outlen);
  } else {
    if (outlen > seclen)
      outlen = seclen;
    memcpy(out, sec, outlen);
  }
  CRYPTO_clear_free(sec, seclen, "crypto/ec/ec_kmeth.c", 146);
  return (int)outlen;
}

c_fn EC_KEY_METHOD * EC_KEY_METHOD_new(const EC_KEY_METHOD * meth) {
  EC_KEY_METHOD * ret = CRYPTO_zalloc((sizeof((*meth))), "crypto/ec/ec_kmeth.c", 152);
  if (ret == ((void *)0))
    return ((void *)0);
  if (meth != ((void *)0))
    *ret = *meth;
  ret->flags |= 1;
  return ret;
}

c_fn void EC_KEY_METHOD_free(EC_KEY_METHOD * meth) {
  if (meth->flags & 1)
    CRYPTO_free(meth, "crypto/ec/ec_kmeth.c", 165);
}

c_fn void EC_KEY_METHOD_set_init(EC_KEY_METHOD * meth, int (*init)(EC_KEY *), void (*finish)(EC_KEY *), int (*copy)(EC_KEY *, const EC_KEY *), int (*set_group)(EC_KEY *, const EC_GROUP *), int (*set_private)(EC_KEY *, const BIGNUM *), int (*set_public)(EC_KEY *, const EC_POINT *)) {
  meth->init = init;
  meth->finish = finish;
  meth->copy = copy;
  meth->set_group = set_group;
  meth->set_private = set_private;
  meth->set_public = set_public;
}

c_fn void EC_KEY_METHOD_set_keygen(EC_KEY_METHOD * meth, int (*keygen)(EC_KEY *)) {
  meth->keygen = keygen;
}

c_fn void EC_KEY_METHOD_set_compute_key(EC_KEY_METHOD * meth, int (*ckey)(unsigned char * *, size_t *, const EC_POINT *, const EC_KEY *)) {
  meth->compute_key = ckey;
}

c_fn void EC_KEY_METHOD_set_sign(EC_KEY_METHOD * meth, int (*sign)(int, const unsigned char *, int, unsigned char *, unsigned int *, const BIGNUM *, const BIGNUM *, EC_KEY *), int (*sign_setup)(EC_KEY *, BN_CTX *, BIGNUM * *, BIGNUM * *), ECDSA_SIG * (*sign_sig)(const unsigned char *, int, const BIGNUM *, const BIGNUM *, EC_KEY *)) {
  meth->sign = sign;
  meth->sign_setup = sign_setup;
  meth->sign_sig = sign_sig;
}

c_fn void EC_KEY_METHOD_set_verify(EC_KEY_METHOD * meth, int (*verify)(int, const unsigned char *, int, const unsigned char *, int, EC_KEY *), int (*verify_sig)(const unsigned char *, int, const ECDSA_SIG *, EC_KEY *)) {
  meth->verify = verify;
  meth->verify_sig = verify_sig;
}

c_typedef int (*c2lean_fp_1)(EC_KEY *);

c_typedef void (*c2lean_fp_2)(EC_KEY *);

c_typedef int (*c2lean_fp_3)(EC_KEY *, const EC_KEY *);

c_typedef int (*c2lean_fp_4)(EC_KEY *, const EC_GROUP *);

c_typedef int (*c2lean_fp_5)(EC_KEY *, const BIGNUM *);

c_typedef int (*c2lean_fp_6)(EC_KEY *, const EC_POINT *);

c_fn void EC_KEY_METHOD_get_init(const EC_KEY_METHOD * meth, c2lean_fp_1 *pinit, c2lean_fp_2 *pfinish, c2lean_fp_3 *pcopy, c2lean_fp_4 *pset_group, c2lean_fp_5 *pset_private, c2lean_fp_6 *pset_public) {
  if (pinit != ((void *)0))
    *pinit = meth->init;
  if (pfinish != ((void *)0))
    *pfinish = meth->finish;
  if (pcopy != ((void *)0))
    *pcopy = meth->copy;
  if (pset_group != ((void *)0))
    *pset_group = meth->set_group;
  if (pset_private != ((void *)0))
    *pset_private = meth->set_private;
  if (pset_public != ((void *)0))
    *pset_public = meth->set_public;
}

c_fn void EC_KEY_METHOD_get_keygen(const EC_KEY_METHOD * meth, c2lean_fp_1 *pkeygen) {
  if (pkeygen != ((void *)0))
    *pkeygen = meth->keygen;
}

c_typedef int (*c2lean_fp_7)(unsigned char * *, size_t *, const EC_POINT *, const EC_KEY *);

c_fn void EC_KEY_METHOD_get_compute_key(const EC_KEY_METHOD * meth, c2lean_fp_7 *pck) {
  if (pck != ((void *)0))
    *pck = meth->compute_key;
}

c_typedef int (*c2lean_fp_8)(int, const unsigned char *, int, unsigned char *, unsigned int *, const BIGNUM *, const BIGNUM *, EC_KEY *);

c_typedef int (*c2lean_fp_9)(EC_KEY *, BN_CTX *, BIGNUM * *, BIGNUM * *);

c_typedef ECDSA_SIG * (*c2lean_fp_10)(const unsigned char *, int, const BIGNUM *, const BIGNUM *, EC_KEY *);

c_fn void EC_KEY_METHOD_get_sign(const EC_KEY_METHOD * meth, c2lean_fp_8 *psign, c2lean_fp_9 *psign_setup, c2lean_fp_10 *psign_sig) {
  if (psign != ((void *)0))
    *psign = meth->sign;
  if (psign_setup != ((void *)0))
    *psign_setup = meth->sign_setup;
  if (psign_sig != ((void *)0))
    *psign_sig = meth->sign_sig;
}

c_typedef int (*c2lean_fp_11)(int, const unsigned char *, int, const unsigned char *, int, EC_KEY *);

c_typedef int (*c2lean_fp_12)(const unsigned char *, int, const ECDSA_SIG *, EC_KEY *);

c_fn void EC_KEY_METHOD_get_verify(const EC_KEY_METHOD * meth, c2lean_fp_11 *pverify, c2lean_fp_12 *pverify_sig) {
  if (pverify != ((void *)0))
    *pverify = meth->verify;
  if (pverify_sig != ((void *)0))
    *pverify_sig = meth->verify_sig;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcKmeth
