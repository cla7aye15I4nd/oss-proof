import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEc.EcKey

open C99

c_tu_begin sourceTU "crypto/ec/ec_key.c"


c_typedef unsigned long size_t;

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

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_dup_ex_data(int class_index, CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_one(const BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto BN_CTX * BN_CTX_secure_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto void BN_clear(BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef enum { POINT_CONVERSION_COMPRESSED = 2, POINT_CONVERSION_UNCOMPRESSED = 4, POINT_CONVERSION_HYBRID = 6 } point_conversion_form_t;

c_fwd struct ec_method_st;

c_typedef struct ec_method_st EC_METHOD;

c_fwd struct ec_group_st;

c_typedef struct ec_group_st EC_GROUP;

c_fwd struct ec_point_st;

c_typedef struct ec_point_st EC_POINT;

c_proto void EC_GROUP_free(EC_GROUP * group);

c_proto int EC_GROUP_copy(EC_GROUP * dst, const EC_GROUP * src);

c_proto EC_GROUP * EC_GROUP_dup(const EC_GROUP * src);

c_proto const BIGNUM * EC_GROUP_get0_order(const EC_GROUP * group);

c_proto int EC_GROUP_order_bits(const EC_GROUP * group);

c_proto const BIGNUM * EC_GROUP_get0_cofactor(const EC_GROUP * group);

c_proto int EC_GROUP_get_curve_name(const EC_GROUP * group);

c_proto int EC_GROUP_get_field_type(const EC_GROUP * group);

c_proto void EC_GROUP_set_asn1_flag(EC_GROUP * group, int flag);

c_proto void EC_GROUP_set_point_conversion_form(EC_GROUP * group, point_conversion_form_t form);

c_proto point_conversion_form_t EC_GROUP_get_point_conversion_form(const EC_GROUP * arg0);

c_proto int EC_GROUP_get_degree(const EC_GROUP * group);

c_proto EC_GROUP * EC_GROUP_new_by_curve_name_ex(OSSL_LIB_CTX * libctx, const char * propq, int nid);

c_proto EC_POINT * EC_POINT_new(const EC_GROUP * group);

c_proto void EC_POINT_free(EC_POINT * point);

c_proto int EC_POINT_copy(EC_POINT * dst, const EC_POINT * src);

c_proto EC_POINT * EC_POINT_dup(const EC_POINT * src, const EC_GROUP * group);

c_proto int EC_POINT_set_to_infinity(const EC_GROUP * group, EC_POINT * point);

c_proto int EC_POINT_set_affine_coordinates(const EC_GROUP * group, EC_POINT * p, const BIGNUM * x, const BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_get_affine_coordinates(const EC_GROUP * group, const EC_POINT * p, BIGNUM * x, BIGNUM * y, BN_CTX * ctx);

c_proto int EC_POINT_oct2point(const EC_GROUP * group, EC_POINT * p, const unsigned char * buf, size_t len, BN_CTX * ctx);

c_proto size_t EC_POINT_point2buf(const EC_GROUP * group, const EC_POINT * point, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx);

c_proto int EC_POINT_is_at_infinity(const EC_GROUP * group, const EC_POINT * p);

c_proto int EC_POINT_is_on_curve(const EC_GROUP * group, const EC_POINT * point, BN_CTX * ctx);

c_proto int EC_POINT_cmp(const EC_GROUP * group, const EC_POINT * a, const EC_POINT * b, BN_CTX * ctx);

c_proto int EC_POINT_mul(const EC_GROUP * group, EC_POINT * r, const BIGNUM * n, const EC_POINT * q, const BIGNUM * m, BN_CTX * ctx);

c_proto extern int EC_GROUP_precompute_mult(EC_GROUP * group, BN_CTX * ctx);

c_proto extern EC_KEY * EC_KEY_new_ex(OSSL_LIB_CTX * ctx, const char * propq);

c_proto extern int EC_KEY_get_flags(const EC_KEY * key);

c_proto extern void EC_KEY_set_flags(EC_KEY * key, int flags);

c_proto extern EC_KEY * EC_KEY_new_by_curve_name_ex(OSSL_LIB_CTX * ctx, const char * propq, int nid);

c_proto extern void EC_KEY_free(EC_KEY * key);

c_proto extern int EC_KEY_set_public_key(EC_KEY * key, const EC_POINT * pub);

c_proto extern int EC_KEY_check_key(const EC_KEY * key);

c_proto extern size_t EC_KEY_priv2oct(const EC_KEY * key, unsigned char * buf, size_t len);

c_fwd struct ECDSA_SIG_st;

c_typedef struct ECDSA_SIG_st ECDSA_SIG;

c_proto void ECDSA_SIG_free(ECDSA_SIG * sig);

c_proto extern ECDSA_SIG * ECDSA_do_sign(const unsigned char * dgst, int dgst_len, EC_KEY * eckey);

c_proto extern int ECDSA_do_verify(const unsigned char * dgst, int dgst_len, const ECDSA_SIG * sig, EC_KEY * eckey);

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
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_proto int ossl_ec_key_public_check(const EC_KEY * eckey, BN_CTX * ctx);

c_proto int ossl_ec_key_public_check_quick(const EC_KEY * eckey, BN_CTX * ctx);

c_proto int ossl_ec_key_private_check(const EC_KEY * eckey);

c_proto int ossl_ec_key_pairwise_check(const EC_KEY * eckey, BN_CTX * ctx);

c_proto EC_KEY * ossl_ec_key_dup(const EC_KEY * key, int selection);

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

c_proto EC_GROUP * ossl_ec_group_new_ex(OSSL_LIB_CTX * libctx, const char * propq, const EC_METHOD * meth);

c_proto int ossl_ec_key_simple_generate_public_key(EC_KEY * eckey);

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

c_struct ECDSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_proto void OSSL_SELF_TEST_get_callback(OSSL_LIB_CTX * libctx, OSSL_CALLBACK * * cb, void * * cbarg);

c_proto OSSL_SELF_TEST * OSSL_SELF_TEST_new(OSSL_CALLBACK * cb, void * cbarg);

c_proto void OSSL_SELF_TEST_free(OSSL_SELF_TEST * st);

c_proto void OSSL_SELF_TEST_onbegin(OSSL_SELF_TEST * st, const char * type, const char * desc);

c_proto int OSSL_SELF_TEST_oncorrupt_byte(OSSL_SELF_TEST * st, unsigned char * bytes);

c_proto void OSSL_SELF_TEST_onend(OSSL_SELF_TEST * st, int ret);

c_proto int ossl_ec_dhkem_derive_private(EC_KEY * ec, BIGNUM * privout, const unsigned char * ikm, size_t ikmlen);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto int bn_get_top(const BIGNUM * a);

c_proto static int ecdsa_keygen_pairwise_test(EC_KEY * eckey, OSSL_CALLBACK * cb, void * cbarg);

c_fn EC_KEY * EC_KEY_new(void) {
  return ossl_ec_key_new_method_int(((void *)0), ((void *)0));
}

c_fn EC_KEY * EC_KEY_new_ex(OSSL_LIB_CTX * ctx, const char * propq) {
  return ossl_ec_key_new_method_int(ctx, propq);
}

c_fn EC_KEY * EC_KEY_new_by_curve_name_ex(OSSL_LIB_CTX * ctx, const char * propq, int nid) {
  EC_KEY * ret = EC_KEY_new_ex(ctx, propq);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->group = EC_GROUP_new_by_curve_name_ex(ctx, propq, nid);
  if (ret->group == ((void *)0)) {
    EC_KEY_free(ret);
    return ((void *)0);
  }
  if (ret->meth->set_group != ((void *)0) && ret->meth->set_group(ret, ret->group) == 0) {
    EC_KEY_free(ret);
    return ((void *)0);
  }
  return ret;
}

c_fn EC_KEY * EC_KEY_new_by_curve_name(int nid) {
  return EC_KEY_new_by_curve_name_ex(((void *)0), ((void *)0), nid);
}

c_fn void EC_KEY_free(EC_KEY * r) {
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
  if (r->group && r->group->meth->keyfinish)
    r->group->meth->keyfinish(r);
  CRYPTO_free_ex_data(8, r, &r->ex_data);
  CRYPTO_FREE_REF(&r->references);
  EC_GROUP_free(r->group);
  EC_POINT_free(r->pub_key);
  BN_clear_free(r->priv_key);
  CRYPTO_free(r->propq, "crypto/ec/ec_key.c", 94);
  CRYPTO_clear_free((void *)r, (sizeof(EC_KEY)), "crypto/ec/ec_key.c", 96);
}

c_fn EC_KEY * EC_KEY_copy(EC_KEY * dest, const EC_KEY * src) {
  if (dest == ((void *)0) || src == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 102, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (src->meth != dest->meth) {
    if (dest->meth->finish != ((void *)0))
      dest->meth->finish(dest);
    if (dest->group && dest->group->meth->keyfinish)
      dest->group->meth->keyfinish(dest);
  }
  dest->libctx = src->libctx;
  if (src->group != ((void *)0)) {
    EC_GROUP_free(dest->group);
    dest->group = ossl_ec_group_new_ex(src->libctx, src->propq, src->group->meth);
    if (dest->group == ((void *)0))
      return ((void *)0);
    if (!EC_GROUP_copy(dest->group, src->group))
      return ((void *)0);
    if (src->pub_key != ((void *)0)) {
      EC_POINT_free(dest->pub_key);
      dest->pub_key = EC_POINT_new(src->group);
      if (dest->pub_key == ((void *)0))
        return ((void *)0);
      if (!EC_POINT_copy(dest->pub_key, src->pub_key))
        return ((void *)0);
    }
    if (src->priv_key != ((void *)0)) {
      if (dest->priv_key == ((void *)0)) {
        dest->priv_key = BN_new();
        if (dest->priv_key == ((void *)0))
          return ((void *)0);
      }
      if (BN_copy(dest->priv_key, src->priv_key) == ((void *)0))
        return ((void *)0);
      if (src->group->meth->keycopy && src->group->meth->keycopy(dest, src) == 0)
        return ((void *)0);
    }
  }
  dest->enc_flag = src->enc_flag;
  dest->version = src->version;
  dest->flags = src->flags;
  if (!CRYPTO_dup_ex_data(8, &dest->ex_data, &src->ex_data))
    return ((void *)0);
  if (src->meth != dest->meth) {
    dest->meth = src->meth;
  }
  if (src->meth->copy != ((void *)0) && src->meth->copy(dest, src) == 0)
    return ((void *)0);
  dest->dirty_cnt++;
  return dest;
}

c_fn EC_KEY * EC_KEY_dup(const EC_KEY * ec_key) {
  return ossl_ec_key_dup(ec_key, ((1 | 2) | (4 | 128)));
}

c_fn int EC_KEY_up_ref(EC_KEY * r) {
  int i;
  if (!CRYPTO_UP_REF(&r->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return ((i > 1) ? 1 : 0);
}

c_fn int EC_KEY_generate_key(EC_KEY * eckey) {
  if (eckey == ((void *)0) || eckey->group == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 189, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (eckey->meth->keygen != ((void *)0)) {
    int ret;
    ret = eckey->meth->keygen(eckey);
    if (ret == 1)
      eckey->dirty_cnt++;
    return ret;
  }
  (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 201, __func__), ERR_set_error)((16), (152), ((void *)0));
  return 0;
}

c_fn int ossl_ec_key_gen(EC_KEY * eckey) {
  int ret;
  ret = eckey->group->meth->keygen(eckey);
  if (ret == 1)
    eckey->dirty_cnt++;
  return ret;
}

c_fn static int ec_generate_key(EC_KEY * eckey, int pairwise_test) {
  int ok = 0;
  BIGNUM * priv_key = ((void *)0);
  const BIGNUM * tmp = ((void *)0);
  BIGNUM * order = ((void *)0);
  EC_POINT * pub_key = ((void *)0);
  const EC_GROUP * group = eckey->group;
  BN_CTX * ctx = BN_CTX_secure_new_ex(eckey->libctx);
  int sm2 = EC_KEY_get_flags(eckey) & 4 ? 1 : 0;
  if (ctx == ((void *)0))
    goto err;
  if (eckey->priv_key == ((void *)0)) {
    priv_key = BN_secure_new();
    if (priv_key == ((void *)0))
      goto err;
  } else
    priv_key = eckey->priv_key;
  tmp = EC_GROUP_get0_order(group);
  if (tmp == ((void *)0))
    goto err;
  if (sm2) {
    order = BN_new();
    if (order == ((void *)0) || !BN_sub(order, tmp, BN_value_one()))
      goto err;
  } else {
    order = BN_dup(tmp);
    if (order == ((void *)0))
      goto err;
  }
  if (BN_cmp(order, BN_value_one()) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 280, __func__), ERR_set_error)((16), (122), ((void *)0));
    goto err;
  }
  do
    if (!BN_priv_rand_range_ex(priv_key, order, 0, ctx))
      goto err;
  while (BN_is_zero(priv_key));
  if (eckey->pub_key == ((void *)0)) {
    pub_key = EC_POINT_new(group);
    if (pub_key == ((void *)0))
      goto err;
  } else
    pub_key = eckey->pub_key;
  if (!EC_POINT_mul(group, pub_key, priv_key, ((void *)0), ((void *)0), ctx))
    goto err;
  eckey->priv_key = priv_key;
  eckey->pub_key = pub_key;
  priv_key = ((void *)0);
  pub_key = ((void *)0);
  eckey->dirty_cnt++;
  ok = 1;
  if (pairwise_test) {
    OSSL_CALLBACK * cb = ((void *)0);
    void * cbarg = ((void *)0);
    OSSL_SELF_TEST_get_callback(eckey->libctx, &cb, &cbarg);
    ok = ecdsa_keygen_pairwise_test(eckey, cb, cbarg);
  }
  err:
  if (!ok) {
    BN_clear(eckey->priv_key);
    if (eckey->pub_key != ((void *)0))
      EC_POINT_set_to_infinity(group, eckey->pub_key);
  }
  EC_POINT_free(pub_key);
  BN_clear_free(priv_key);
  BN_CTX_free(ctx);
  BN_free(order);
  return ok;
}

c_fn int ossl_ec_generate_key_dhkem(EC_KEY * eckey, const unsigned char * ikm, size_t ikmlen) {
  int ok = 0;
  if (eckey->priv_key == ((void *)0)) {
    eckey->priv_key = BN_secure_new();
    if (eckey->priv_key == ((void *)0))
      goto err;
  }
  if (ossl_ec_dhkem_derive_private(eckey, eckey->priv_key, ikm, ikmlen) <= 0)
    goto err;
  if (eckey->pub_key == ((void *)0)) {
    eckey->pub_key = EC_POINT_new(eckey->group);
    if (eckey->pub_key == ((void *)0))
      goto err;
  }
  if (!ossl_ec_key_simple_generate_public_key(eckey))
    goto err;
  ok = 1;
  err:
  if (!ok) {
    BN_clear_free(eckey->priv_key);
    eckey->priv_key = ((void *)0);
    if (eckey->pub_key != ((void *)0))
      EC_POINT_set_to_infinity(eckey->group, eckey->pub_key);
  }
  return ok;
}

c_fn int ossl_ec_key_simple_generate_key(EC_KEY * eckey) {
  return ec_generate_key(eckey, 0);
}

c_fn int ossl_ec_key_simple_generate_public_key(EC_KEY * eckey) {
  int ret;
  BN_CTX * ctx = BN_CTX_new_ex(eckey->libctx);
  if (ctx == ((void *)0))
    return 0;
  ret = EC_POINT_mul(eckey->group, eckey->pub_key, eckey->priv_key, ((void *)0), ((void *)0), ctx);
  BN_CTX_free(ctx);
  if (ret == 1)
    eckey->dirty_cnt++;
  return ret;
}

c_fn int EC_KEY_check_key(const EC_KEY * eckey) {
  if (eckey == ((void *)0) || eckey->group == ((void *)0) || eckey->pub_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 401, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (eckey->group->meth->keycheck == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 406, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return eckey->group->meth->keycheck(eckey);
}

c_fn static int ec_key_public_range_check(BN_CTX * ctx, const EC_KEY * key) {
  int ret = 0;
  BIGNUM * x;
  BIGNUM * y;
  BN_CTX_start(ctx);
  x = BN_CTX_get(ctx);
  y = BN_CTX_get(ctx);
  if (y == ((void *)0))
    goto err;
  if (!EC_POINT_get_affine_coordinates(key->group, key->pub_key, x, y, ctx))
    goto err;
  if (EC_GROUP_get_field_type(key->group) == 406) {
    if (BN_is_negative(x) || BN_cmp(x, key->group->field) >= 0 || BN_is_negative(y) || BN_cmp(y, key->group->field) >= 0) {
      goto err;
    }
  } else {
    int m = EC_GROUP_get_degree(key->group);
    if (BN_num_bits(x) > m || BN_num_bits(y) > m) {
      goto err;
    }
  }
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_ec_key_public_check_quick(const EC_KEY * eckey, BN_CTX * ctx) {
  if (eckey == ((void *)0) || eckey->group == ((void *)0) || eckey->pub_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 462, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (EC_POINT_is_at_infinity(eckey->group, eckey->pub_key)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 468, __func__), ERR_set_error)((16), (106), ((void *)0));
    return 0;
  }
  if (!ec_key_public_range_check(ctx, eckey)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 474, __func__), ERR_set_error)((16), (146), ((void *)0));
    return 0;
  }
  if (EC_POINT_is_on_curve(eckey->group, eckey->pub_key, ctx) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 480, __func__), ERR_set_error)((16), (107), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ossl_ec_key_public_check(const EC_KEY * eckey, BN_CTX * ctx) {
  int ret = 0;
  EC_POINT * point = ((void *)0);
  const BIGNUM * order = ((void *)0);
  const BIGNUM * cofactor = EC_GROUP_get0_cofactor(eckey->group);
  if (!ossl_ec_key_public_check_quick(eckey, ctx))
    return 0;
  if (cofactor != ((void *)0) && BN_is_one(cofactor)) {
    return 1;
  }
  point = EC_POINT_new(eckey->group);
  if (point == ((void *)0))
    return 0;
  order = eckey->group->order;
  if (BN_is_zero(order)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 511, __func__), ERR_set_error)((16), (122), ((void *)0));
    goto err;
  }
  if (!EC_POINT_mul(eckey->group, point, ((void *)0), eckey->pub_key, order, ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 516, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!EC_POINT_is_at_infinity(eckey->group, point)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 520, __func__), ERR_set_error)((16), (130), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  EC_POINT_free(point);
  return ret;
}

c_fn int ossl_ec_key_private_check(const EC_KEY * eckey) {
  if (eckey == ((void *)0) || eckey->group == ((void *)0) || eckey->priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 537, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (BN_cmp(eckey->priv_key, BN_value_one()) < 0 || BN_cmp(eckey->priv_key, eckey->group->order) >= 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 542, __func__), ERR_set_error)((16), (123), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ossl_ec_key_pairwise_check(const EC_KEY * eckey, BN_CTX * ctx) {
  int ret = 0;
  EC_POINT * point = ((void *)0);
  if (eckey == ((void *)0) || eckey->group == ((void *)0) || eckey->pub_key == ((void *)0) || eckey->priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 562, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  point = EC_POINT_new(eckey->group);
  if (point == ((void *)0))
    goto err;
  if (!EC_POINT_mul(eckey->group, point, eckey->priv_key, ((void *)0), ((void *)0), ctx)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 571, __func__), ERR_set_error)((16), ((16 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EC_POINT_cmp(eckey->group, point, eckey->pub_key, ctx) != 0) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 575, __func__), ERR_set_error)((16), (123), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  EC_POINT_free(point);
  return ret;
}

c_fn int ossl_ec_key_simple_check_key(const EC_KEY * eckey) {
  int ok = 0;
  BN_CTX * ctx = ((void *)0);
  if (eckey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 600, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((ctx = BN_CTX_new_ex(eckey->libctx)) == ((void *)0))
    return 0;
  if (!ossl_ec_key_public_check(eckey, ctx))
    goto err;
  if (eckey->priv_key != ((void *)0)) {
    if (!ossl_ec_key_private_check(eckey) || !ossl_ec_key_pairwise_check(eckey, ctx))
      goto err;
  }
  ok = 1;
  err:
  BN_CTX_free(ctx);
  return ok;
}

c_fn int EC_KEY_set_public_key_affine_coordinates(EC_KEY * key, BIGNUM * x, BIGNUM * y) {
  BN_CTX * ctx = ((void *)0);
  BIGNUM * tx;
  BIGNUM * ty;
  EC_POINT * point = ((void *)0);
  int ok = 0;
  if (key == ((void *)0) || key->group == ((void *)0) || x == ((void *)0) || y == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 629, __func__), ERR_set_error)((16), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ctx = BN_CTX_new_ex(key->libctx);
  if (ctx == ((void *)0))
    return 0;
  BN_CTX_start(ctx);
  point = EC_POINT_new(key->group);
  if (point == ((void *)0))
    goto err;
  tx = BN_CTX_get(ctx);
  ty = BN_CTX_get(ctx);
  if (ty == ((void *)0))
    goto err;
  if (!EC_POINT_set_affine_coordinates(key->group, point, x, y, ctx))
    goto err;
  if (!EC_POINT_get_affine_coordinates(key->group, point, tx, ty, ctx))
    goto err;
  if (BN_cmp(x, tx) || BN_cmp(y, ty)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 657, __func__), ERR_set_error)((16), (146), ((void *)0));
    goto err;
  }
  if (!EC_KEY_set_public_key(key, point))
    goto err;
  if (EC_KEY_check_key(key) == 0)
    goto err;
  ok = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  EC_POINT_free(point);
  return ok;
}

c_fn OSSL_LIB_CTX * ossl_ec_key_get_libctx(const EC_KEY * key) {
  return key->libctx;
}

c_fn const char * ossl_ec_key_get0_propq(const EC_KEY * key) {
  return key->propq;
}

c_fn void ossl_ec_key_set0_libctx(EC_KEY * key, OSSL_LIB_CTX * libctx) {
  key->libctx = libctx;
}

c_fn const EC_GROUP * EC_KEY_get0_group(const EC_KEY * key) {
  return key->group;
}

c_fn int EC_KEY_set_group(EC_KEY * key, const EC_GROUP * group) {
  EC_GROUP * new_group = ((void *)0);
  if (key->meth->set_group != ((void *)0) && key->meth->set_group(key, group) == 0)
    return 0;
  if (group != ((void *)0))
    new_group = EC_GROUP_dup(group);
  EC_GROUP_free(key->group);
  key->group = new_group;
  if (key->group != ((void *)0) && EC_GROUP_get_curve_name(key->group) == 1172)
    EC_KEY_set_flags(key, 4);
  key->dirty_cnt++;
  return (key->group == ((void *)0)) ? 0 : 1;
}

c_fn const BIGNUM * EC_KEY_get0_private_key(const EC_KEY * key) {
  return key->priv_key;
}

c_fn int EC_KEY_set_private_key(EC_KEY * key, const BIGNUM * priv_key) {
  int fixed_top;
  const BIGNUM * order = ((void *)0);
  BIGNUM * tmp_key = ((void *)0);
  if (key->group == ((void *)0) || key->group->meth == ((void *)0))
    return 0;
  order = EC_GROUP_get0_order(key->group);
  if (order == ((void *)0) || BN_is_zero(order))
    return 0;
  if (key->group->meth->set_private != ((void *)0) && key->group->meth->set_private(key, priv_key) == 0)
    return 0;
  if (key->meth->set_private != ((void *)0) && key->meth->set_private(key, priv_key) == 0)
    return 0;
  if (priv_key == ((void *)0)) {
    BN_clear_free(key->priv_key);
    key->priv_key = ((void *)0);
    return 0;
  }
  tmp_key = BN_dup(priv_key);
  if (tmp_key == ((void *)0))
    return 0;
  BN_set_flags(tmp_key, 4);
  fixed_top = bn_get_top(order) + 2;
  if (bn_wexpand(tmp_key, fixed_top) == ((void *)0)) {
    BN_clear_free(tmp_key);
    return 0;
  }
  BN_clear_free(key->priv_key);
  key->priv_key = tmp_key;
  key->dirty_cnt++;
  return 1;
}

c_fn const EC_POINT * EC_KEY_get0_public_key(const EC_KEY * key) {
  return key->pub_key;
}

c_fn int EC_KEY_set_public_key(EC_KEY * key, const EC_POINT * pub_key) {
  EC_POINT * new_pub = ((void *)0);
  if (key->meth->set_public != ((void *)0) && key->meth->set_public(key, pub_key) == 0)
    return 0;
  if (pub_key != ((void *)0))
    new_pub = EC_POINT_dup(pub_key, key->group);
  EC_POINT_free(key->pub_key);
  key->pub_key = new_pub;
  key->dirty_cnt++;
  return (key->pub_key == ((void *)0)) ? 0 : 1;
}

c_fn unsigned int EC_KEY_get_enc_flags(const EC_KEY * key) {
  return key->enc_flag;
}

c_fn void EC_KEY_set_enc_flags(EC_KEY * key, unsigned int flags) {
  key->enc_flag = flags;
}

c_fn point_conversion_form_t EC_KEY_get_conv_form(const EC_KEY * key) {
  return key->group != ((void *)0) ? EC_GROUP_get_point_conversion_form(key->group) : POINT_CONVERSION_UNCOMPRESSED;
}

c_fn void EC_KEY_set_conv_form(EC_KEY * key, point_conversion_form_t cform) {
  if (key->group != ((void *)0))
    EC_GROUP_set_point_conversion_form(key->group, cform);
}

c_fn void EC_KEY_set_asn1_flag(EC_KEY * key, int flag) {
  if (key->group != ((void *)0))
    EC_GROUP_set_asn1_flag(key->group, flag);
}

c_fn int EC_KEY_precompute_mult(EC_KEY * key, BN_CTX * ctx) {
  if (key->group == ((void *)0))
    return 0;
  return EC_GROUP_precompute_mult(key->group, ctx);
}

c_fn int EC_KEY_get_flags(const EC_KEY * key) {
  return key->flags;
}

c_fn void EC_KEY_set_flags(EC_KEY * key, int flags) {
  key->flags |= flags;
  key->dirty_cnt++;
}

c_fn void EC_KEY_clear_flags(EC_KEY * key, int flags) {
  key->flags &= ~flags;
  key->dirty_cnt++;
}

c_fn int EC_KEY_decoded_from_explicit_params(const EC_KEY * key) {
  if (key == ((void *)0) || key->group == ((void *)0))
    return -1;
  return key->group->decoded_from_explicit_params;
}

c_fn size_t EC_KEY_key2buf(const EC_KEY * key, point_conversion_form_t form, unsigned char * * pbuf, BN_CTX * ctx) {
  if (key == ((void *)0) || key->pub_key == ((void *)0) || key->group == ((void *)0))
    return 0;
  return EC_POINT_point2buf(key->group, key->pub_key, form, pbuf, ctx);
}

c_fn int EC_KEY_oct2key(EC_KEY * key, const unsigned char * buf, size_t len, BN_CTX * ctx) {
  if (key == ((void *)0) || key->group == ((void *)0))
    return 0;
  if (key->pub_key == ((void *)0))
    key->pub_key = EC_POINT_new(key->group);
  if (key->pub_key == ((void *)0))
    return 0;
  if (EC_POINT_oct2point(key->group, key->pub_key, buf, len, ctx) == 0)
    return 0;
  key->dirty_cnt++;
  if ((key->group->meth->flags & 2) == 0) {
    EC_GROUP_set_point_conversion_form(key->group, (point_conversion_form_t)(buf[0] & ~1));
  }
  return 1;
}

c_fn size_t EC_KEY_priv2oct(const EC_KEY * eckey, unsigned char * buf, size_t len) {
  if (eckey->group == ((void *)0) || eckey->group->meth == ((void *)0))
    return 0;
  if (eckey->group->meth->priv2oct == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 937, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return eckey->group->meth->priv2oct(eckey, buf, len);
}

c_fn size_t ossl_ec_key_simple_priv2oct(const EC_KEY * eckey, unsigned char * buf, size_t len) {
  int buf_len;
  buf_len = (EC_GROUP_order_bits(eckey->group) + 7) / 8;
  if (eckey->priv_key == ((void *)0))
    return 0;
  if (buf == ((void *)0))
    return buf_len;
  else
    if (len < (size_t)buf_len)
      return 0;
  if (BN_bn2binpad(eckey->priv_key, buf, buf_len) == -1) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 960, __func__), ERR_set_error)((16), (100), ((void *)0));
    return 0;
  }
  return buf_len;
}

c_fn int EC_KEY_oct2priv(EC_KEY * eckey, const unsigned char * buf, size_t len) {
  int ret;
  if (eckey->group == ((void *)0) || eckey->group->meth == ((void *)0))
    return 0;
  if (eckey->group->meth->oct2priv == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 974, __func__), ERR_set_error)((16), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ret = eckey->group->meth->oct2priv(eckey, buf, len);
  if (ret == 1)
    eckey->dirty_cnt++;
  return ret;
}

c_fn int ossl_ec_key_simple_oct2priv(EC_KEY * eckey, const unsigned char * buf, size_t len) {
  if (len > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 987, __func__), ERR_set_error)((16), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (eckey->priv_key == ((void *)0))
    eckey->priv_key = BN_secure_new();
  if (eckey->priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 993, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (BN_bin2bn(buf, (int)len, eckey->priv_key) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ec/ec_key.c", 997, __func__), ERR_set_error)((16), ((3 | (2 << 18L))), ((void *)0));
    return 0;
  }
  eckey->dirty_cnt++;
  return 1;
}

c_fn size_t EC_KEY_priv2buf(const EC_KEY * eckey, unsigned char * * pbuf) {
  size_t len;
  unsigned char * buf;
  len = EC_KEY_priv2oct(eckey, ((void *)0), 0);
  if (len == 0)
    return 0;
  if ((buf = CRYPTO_malloc(len, "crypto/ec/ec_key.c", 1012)) == ((void *)0))
    return 0;
  len = EC_KEY_priv2oct(eckey, buf, len);
  if (len == 0) {
    CRYPTO_free(buf, "crypto/ec/ec_key.c", 1016);
    return 0;
  }
  *pbuf = buf;
  return len;
}

c_fn int EC_KEY_can_sign(const EC_KEY * eckey) {
  if (eckey->group == ((void *)0) || eckey->group->meth == ((void *)0) || (eckey->group->meth->flags & 4))
    return 0;
  return 1;
}

c_fn static int ecdsa_keygen_pairwise_test(EC_KEY * eckey, OSSL_CALLBACK * cb, void * cbarg) {
  int ret = 0;
  unsigned char dgst[16] = { 0 };
  int dgst_len = (int)(sizeof((dgst)));
  ECDSA_SIG * sig = ((void *)0);
  OSSL_SELF_TEST * st = ((void *)0);
  st = OSSL_SELF_TEST_new(cb, cbarg);
  if (st == ((void *)0))
    return 0;
  OSSL_SELF_TEST_onbegin(st, "Conditional_PCT", "ECDSA");
  sig = ECDSA_do_sign(dgst, dgst_len, eckey);
  if (sig == ((void *)0))
    goto err;
  OSSL_SELF_TEST_oncorrupt_byte(st, dgst);
  if (ECDSA_do_verify(dgst, dgst_len, sig, eckey) != 1)
    goto err;
  ret = 1;
  err:
  OSSL_SELF_TEST_onend(st, ret);
  OSSL_SELF_TEST_free(st);
  ECDSA_SIG_free(sig);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEc.EcKey
