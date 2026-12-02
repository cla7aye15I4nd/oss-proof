import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnNist

open C99

c_tu_begin sourceTU "crypto/bn/bn_nist.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint32_t uint32_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_typedef unsigned long BN_ULONG;

c_proto void BN_zero_ex(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_nist_mod_192(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx);

c_proto int BN_nist_mod_224(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx);

c_proto int BN_nist_mod_256(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx);

c_proto int BN_nist_mod_384(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx);

c_proto int BN_nist_mod_521(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_proto BN_ULONG bn_add_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_proto BN_ULONG bn_sub_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_global static const BN_ULONG _nist_p_192[3][3] = { { 18446744073709551615ULL, 18446744073709551614ULL, 18446744073709551615ULL }, { 18446744073709551614ULL, 18446744073709551613ULL, 18446744073709551615ULL }, { 18446744073709551613ULL, 18446744073709551612ULL, 18446744073709551615ULL } };

c_global static const BN_ULONG _nist_p_192_sqr[6] = { 1ULL, 2ULL, 1ULL, 18446744073709551614ULL, 18446744073709551613ULL, 18446744073709551615ULL };

c_global static const BN_ULONG _nist_p_224[2][4] = { { 1ULL, 18446744069414584320ULL, 18446744073709551615ULL, 4294967295ULL }, { 2ULL, 18446744065119617024ULL, 18446744073709551615ULL, 8589934591ULL } };

c_global static const BN_ULONG _nist_p_224_sqr[7] = { 1ULL, 18446744065119617024ULL, 18446744073709551615ULL, 8589934592ULL, 0ULL, 18446744073709551614ULL, 18446744073709551615ULL };

c_global static const BN_ULONG _nist_p_256[5][4] = { { 18446744073709551615ULL, 4294967295ULL, 0ULL, 18446744069414584321ULL }, { 18446744073709551614ULL, 8589934591ULL, 0ULL, 18446744065119617026ULL }, { 18446744073709551613ULL, 12884901887ULL, 0ULL, 18446744060824649731ULL }, { 18446744073709551612ULL, 17179869183ULL, 0ULL, 18446744056529682436ULL }, { 18446744073709551611ULL, 21474836479ULL, 0ULL, 18446744052234715141ULL } };

c_global static const BN_ULONG _nist_p_256_sqr[8] = { 1ULL, 18446744065119617024ULL, 18446744073709551615ULL, 8589934590ULL, 8589934590ULL, 8589934590ULL, 18446744065119617025ULL, 18446744065119617026ULL };

c_global static const BN_ULONG _nist_p_384[5][6] = { { 4294967295ULL, 18446744069414584320ULL, 18446744073709551614ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL }, { 8589934590ULL, 18446744065119617024ULL, 18446744073709551613ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL }, { 12884901885ULL, 18446744060824649728ULL, 18446744073709551612ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL }, { 17179869180ULL, 18446744056529682432ULL, 18446744073709551611ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL }, { 21474836475ULL, 18446744052234715136ULL, 18446744073709551610ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL } };

c_global static const BN_ULONG _nist_p_384_sqr[12] = {
  18446744065119617025ULL, 8589934592ULL, 18446744065119617024ULL, 8589934592ULL, 1ULL, 0ULL, 8589934590ULL, 18446744065119617024ULL,
  18446744073709551613ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL
};

c_global static const BN_ULONG _nist_p_521[9] = {
  18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL,
  511ULL
};

c_global static const BN_ULONG _nist_p_521_sqr[17] = {
  1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
  18446744073709550592ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL, 18446744073709551615ULL,
  262143ULL
};

c_global static const BIGNUM ossl_bignum_nist_p_192 = { (BN_ULONG *)_nist_p_192[0], (192 + (8 * 8) - 1) / (8 * 8), (192 + (8 * 8) - 1) / (8 * 8), 0, 2 };

c_global static const BIGNUM ossl_bignum_nist_p_224 = { (BN_ULONG *)_nist_p_224[0], (224 + (8 * 8) - 1) / (8 * 8), (224 + (8 * 8) - 1) / (8 * 8), 0, 2 };

c_global static const BIGNUM ossl_bignum_nist_p_256 = { (BN_ULONG *)_nist_p_256[0], (256 + (8 * 8) - 1) / (8 * 8), (256 + (8 * 8) - 1) / (8 * 8), 0, 2 };

c_global static const BIGNUM ossl_bignum_nist_p_384 = { (BN_ULONG *)_nist_p_384[0], (384 + (8 * 8) - 1) / (8 * 8), (384 + (8 * 8) - 1) / (8 * 8), 0, 2 };

c_global static const BIGNUM ossl_bignum_nist_p_521 = { (BN_ULONG *)_nist_p_521, (521 + (8 * 8) - 1) / (8 * 8), (521 + (8 * 8) - 1) / (8 * 8), 0, 2 };

c_fn const BIGNUM * BN_get0_nist_prime_192(void) {
  return &ossl_bignum_nist_p_192;
}

c_fn const BIGNUM * BN_get0_nist_prime_224(void) {
  return &ossl_bignum_nist_p_224;
}

c_fn const BIGNUM * BN_get0_nist_prime_256(void) {
  return &ossl_bignum_nist_p_256;
}

c_fn const BIGNUM * BN_get0_nist_prime_384(void) {
  return &ossl_bignum_nist_p_384;
}

c_fn const BIGNUM * BN_get0_nist_prime_521(void) {
  return &ossl_bignum_nist_p_521;
}

c_fn static void nist_cp_bn(BN_ULONG * dst, const BN_ULONG * src, int top) {
  int i;
  for (i = 0; i < top; i++)
    dst[i] = src[i];
}

c_fn static inline uint32_t load_u32(const void * ptr) {
  uint32_t tmp;
  memcpy(&tmp, ptr, (sizeof((tmp))));
  return tmp;
}

c_fn static inline void store_lo32(void * ptr, long long val) {
  uint32_t tmp = (uint32_t)val;
  memcpy(ptr, &tmp, (sizeof((tmp))));
}

c_union c2lean_anon_1 {
  BN_ULONG bn[3];
  unsigned int ui[6];
};

c_fn int BN_nist_mod_192(BIGNUM * r, const BIGNUM * a, const BIGNUM * field, BN_CTX * ctx) {
  int top = a->top;
  int i;
  int carry;
  BN_ULONG * r_d;
  BN_ULONG * a_d = a->d;
  union c2lean_anon_1 buf;
  BN_ULONG c_d[3];
  BN_ULONG * res;
  static const BIGNUM ossl_bignum_nist_p_192_sqr = { (BN_ULONG *)_nist_p_192_sqr, ((sizeof((_nist_p_192_sqr))) / (sizeof(((_nist_p_192_sqr)[0])))), ((sizeof((_nist_p_192_sqr))) / (sizeof(((_nist_p_192_sqr)[0])))), 0, 2 };
  field = &ossl_bignum_nist_p_192;
  if (BN_is_negative(a) || BN_ucmp(a, &ossl_bignum_nist_p_192_sqr) >= 0)
    return BN_nnmod(r, a, field, ctx);
  i = BN_ucmp(field, a);
  if (i == 0) {
    BN_zero_ex(r);
    return 1;
  } else
    if (i > 0)
      return (r == a) ? 1 : (BN_copy(r, a) != ((void *)0));
  if (r != a) {
    if (!bn_wexpand(r, (192 + (8 * 8) - 1) / (8 * 8)))
      return 0;
    r_d = r->d;
    nist_cp_bn(r_d, a_d, (192 + (8 * 8) - 1) / (8 * 8));
  } else
    r_d = a_d;
  {
    int ii;
    const BN_ULONG * src = a_d + (192 + (8 * 8) - 1) / (8 * 8);
    for (ii = 0; ii < top - (192 + (8 * 8) - 1) / (8 * 8); ii++)
      (buf.bn)[ii] = src[ii];
    for (; ii < (192 + (8 * 8) - 1) / (8 * 8); ii++)
      (buf.bn)[ii] = 0;
  }
  ;
  {
    long long acc;
    unsigned int * rp = (unsigned int *)r_d;
    const unsigned int * bp = (const unsigned int *)buf.ui;
    acc = load_u32(&rp[0]);
    acc += bp[3 * 2 - 6];
    acc += bp[5 * 2 - 6];
    store_lo32(&rp[0], acc);
    acc >>= 32;
    acc += load_u32(&rp[1]);
    acc += bp[3 * 2 - 5];
    acc += bp[5 * 2 - 5];
    store_lo32(&rp[1], acc);
    acc >>= 32;
    acc += load_u32(&rp[2]);
    acc += bp[3 * 2 - 6];
    acc += bp[4 * 2 - 6];
    acc += bp[5 * 2 - 6];
    store_lo32(&rp[2], acc);
    acc >>= 32;
    acc += load_u32(&rp[3]);
    acc += bp[3 * 2 - 5];
    acc += bp[4 * 2 - 5];
    acc += bp[5 * 2 - 5];
    store_lo32(&rp[3], acc);
    acc >>= 32;
    acc += load_u32(&rp[4]);
    acc += bp[4 * 2 - 6];
    acc += bp[5 * 2 - 6];
    store_lo32(&rp[4], acc);
    acc >>= 32;
    acc += load_u32(&rp[5]);
    acc += bp[4 * 2 - 5];
    acc += bp[5 * 2 - 5];
    store_lo32(&rp[5], acc);
    carry = (int)(acc >> 32);
  }
  if (carry > 0)
    carry = (int)bn_sub_words(r_d, r_d, _nist_p_192[carry - 1], (192 + (8 * 8) - 1) / (8 * 8));
  else
    carry = 1;
  res = (bn_sub_words(c_d, r_d, _nist_p_192[0], (192 + (8 * 8) - 1) / (8 * 8)) && carry) ? r_d : c_d;
  nist_cp_bn(r_d, res, (192 + (8 * 8) - 1) / (8 * 8));
  r->top = (192 + (8 * 8) - 1) / (8 * 8);
  bn_correct_top(r);
  return 1;
}

c_typedef BN_ULONG (*bn_addsub_f)(BN_ULONG *, const BN_ULONG *, const BN_ULONG *, int);

c_union c2lean_anon_2 {
  BN_ULONG bn[4];
  unsigned int ui[8];
};

c_fn int BN_nist_mod_224(BIGNUM * r, const BIGNUM * a, const BIGNUM * field, BN_CTX * ctx) {
  int top = a->top;
  int i;
  int carry;
  BN_ULONG * r_d;
  BN_ULONG * a_d = a->d;
  union c2lean_anon_2 buf;
  BN_ULONG c_d[4];
  BN_ULONG * res;
  bn_addsub_f adjust;
  static const BIGNUM ossl_bignum_nist_p_224_sqr = { (BN_ULONG *)_nist_p_224_sqr, ((sizeof((_nist_p_224_sqr))) / (sizeof(((_nist_p_224_sqr)[0])))), ((sizeof((_nist_p_224_sqr))) / (sizeof(((_nist_p_224_sqr)[0])))), 0, 2 };
  field = &ossl_bignum_nist_p_224;
  if (BN_is_negative(a) || BN_ucmp(a, &ossl_bignum_nist_p_224_sqr) >= 0)
    return BN_nnmod(r, a, field, ctx);
  i = BN_ucmp(field, a);
  if (i == 0) {
    BN_zero_ex(r);
    return 1;
  } else
    if (i > 0)
      return (r == a) ? 1 : (BN_copy(r, a) != ((void *)0));
  if (r != a) {
    if (!bn_wexpand(r, (224 + (8 * 8) - 1) / (8 * 8)))
      return 0;
    r_d = r->d;
    nist_cp_bn(r_d, a_d, (224 + (8 * 8) - 1) / (8 * 8));
  } else
    r_d = a_d;
  {
    int ii;
    const BN_ULONG * src = a_d + ((224 + (8 * 8) - 1) / (8 * 8) - 1);
    for (ii = 0; ii < top - ((224 + (8 * 8) - 1) / (8 * 8) - 1); ii++)
      (c_d)[ii] = src[ii];
    for (; ii < (224 + (8 * 8) - 1) / (8 * 8); ii++)
      (c_d)[ii] = 0;
  }
  ;
  {
    (((8) - 7) >= 0) ? (((0) & 1) ? (buf.bn[(0) / 2] |= (((8) - 7) & 1) ? (c_d[((8) - 7) / 2] & (18446744069414584320UL)) : (c_d[((8) - 7) / 2] << 32)) : (buf.bn[(0) / 2] = (((8) - 7) & 1) ? (c_d[((8) - 7) / 2] >> 32) : (c_d[((8) - 7) / 2] & (4294967295L)))) : (((0) & 1) ? (buf.bn[(0) / 2] &= (4294967295L)) : (buf.bn[(0) / 2] = 0));
    ;
    (((9) - 7) >= 0) ? (((1) & 1) ? (buf.bn[(1) / 2] |= (((9) - 7) & 1) ? (c_d[((9) - 7) / 2] & (18446744069414584320UL)) : (c_d[((9) - 7) / 2] << 32)) : (buf.bn[(1) / 2] = (((9) - 7) & 1) ? (c_d[((9) - 7) / 2] >> 32) : (c_d[((9) - 7) / 2] & (4294967295L)))) : (((1) & 1) ? (buf.bn[(1) / 2] &= (4294967295L)) : (buf.bn[(1) / 2] = 0));
    ;
    (((10) - 7) >= 0) ? (((2) & 1) ? (buf.bn[(2) / 2] |= (((10) - 7) & 1) ? (c_d[((10) - 7) / 2] & (18446744069414584320UL)) : (c_d[((10) - 7) / 2] << 32)) : (buf.bn[(2) / 2] = (((10) - 7) & 1) ? (c_d[((10) - 7) / 2] >> 32) : (c_d[((10) - 7) / 2] & (4294967295L)))) : (((2) & 1) ? (buf.bn[(2) / 2] &= (4294967295L)) : (buf.bn[(2) / 2] = 0));
    ;
    (((11) - 7) >= 0) ? (((3) & 1) ? (buf.bn[(3) / 2] |= (((11) - 7) & 1) ? (c_d[((11) - 7) / 2] & (18446744069414584320UL)) : (c_d[((11) - 7) / 2] << 32)) : (buf.bn[(3) / 2] = (((11) - 7) & 1) ? (c_d[((11) - 7) / 2] >> 32) : (c_d[((11) - 7) / 2] & (4294967295L)))) : (((3) & 1) ? (buf.bn[(3) / 2] &= (4294967295L)) : (buf.bn[(3) / 2] = 0));
    ;
    (((12) - 7) >= 0) ? (((4) & 1) ? (buf.bn[(4) / 2] |= (((12) - 7) & 1) ? (c_d[((12) - 7) / 2] & (18446744069414584320UL)) : (c_d[((12) - 7) / 2] << 32)) : (buf.bn[(4) / 2] = (((12) - 7) & 1) ? (c_d[((12) - 7) / 2] >> 32) : (c_d[((12) - 7) / 2] & (4294967295L)))) : (((4) & 1) ? (buf.bn[(4) / 2] &= (4294967295L)) : (buf.bn[(4) / 2] = 0));
    ;
    (((13) - 7) >= 0) ? (((5) & 1) ? (buf.bn[(5) / 2] |= (((13) - 7) & 1) ? (c_d[((13) - 7) / 2] & (18446744069414584320UL)) : (c_d[((13) - 7) / 2] << 32)) : (buf.bn[(5) / 2] = (((13) - 7) & 1) ? (c_d[((13) - 7) / 2] >> 32) : (c_d[((13) - 7) / 2] & (4294967295L)))) : (((5) & 1) ? (buf.bn[(5) / 2] &= (4294967295L)) : (buf.bn[(5) / 2] = 0));
    ;
    (((14) - 7) >= 0) ? (((6) & 1) ? (buf.bn[(6) / 2] |= (((14) - 7) & 1) ? (c_d[((14) - 7) / 2] & (18446744069414584320UL)) : (c_d[((14) - 7) / 2] << 32)) : (buf.bn[(6) / 2] = (((14) - 7) & 1) ? (c_d[((14) - 7) / 2] >> 32) : (c_d[((14) - 7) / 2] & (4294967295L)))) : (((6) & 1) ? (buf.bn[(6) / 2] &= (4294967295L)) : (buf.bn[(6) / 2] = 0));
    ;
  }
  ;
  r_d[(224 + (8 * 8) - 1) / (8 * 8) - 1] &= (4294967295L);
  {
    BN_ULONG t_d[4];
    {
      (((0) - 7) >= 0) ? (((0) & 1) ? (t_d[(0) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(0) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((0) & 1) ? (t_d[(0) / 2] &= (4294967295L)) : (t_d[(0) / 2] = 0));
      ;
      (((0) - 7) >= 0) ? (((1) & 1) ? (t_d[(1) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(1) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((1) & 1) ? (t_d[(1) / 2] &= (4294967295L)) : (t_d[(1) / 2] = 0));
      ;
      (((0) - 7) >= 0) ? (((2) & 1) ? (t_d[(2) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(2) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((2) & 1) ? (t_d[(2) / 2] &= (4294967295L)) : (t_d[(2) / 2] = 0));
      ;
      (((7) - 7) >= 0) ? (((3) & 1) ? (t_d[(3) / 2] |= (((7) - 7) & 1) ? (buf.bn[((7) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((7) - 7) / 2] << 32)) : (t_d[(3) / 2] = (((7) - 7) & 1) ? (buf.bn[((7) - 7) / 2] >> 32) : (buf.bn[((7) - 7) / 2] & (4294967295L)))) : (((3) & 1) ? (t_d[(3) / 2] &= (4294967295L)) : (t_d[(3) / 2] = 0));
      ;
      (((8) - 7) >= 0) ? (((4) & 1) ? (t_d[(4) / 2] |= (((8) - 7) & 1) ? (buf.bn[((8) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((8) - 7) / 2] << 32)) : (t_d[(4) / 2] = (((8) - 7) & 1) ? (buf.bn[((8) - 7) / 2] >> 32) : (buf.bn[((8) - 7) / 2] & (4294967295L)))) : (((4) & 1) ? (t_d[(4) / 2] &= (4294967295L)) : (t_d[(4) / 2] = 0));
      ;
      (((9) - 7) >= 0) ? (((5) & 1) ? (t_d[(5) / 2] |= (((9) - 7) & 1) ? (buf.bn[((9) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((9) - 7) / 2] << 32)) : (t_d[(5) / 2] = (((9) - 7) & 1) ? (buf.bn[((9) - 7) / 2] >> 32) : (buf.bn[((9) - 7) / 2] & (4294967295L)))) : (((5) & 1) ? (t_d[(5) / 2] &= (4294967295L)) : (t_d[(5) / 2] = 0));
      ;
      (((10) - 7) >= 0) ? (((6) & 1) ? (t_d[(6) / 2] |= (((10) - 7) & 1) ? (buf.bn[((10) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((10) - 7) / 2] << 32)) : (t_d[(6) / 2] = (((10) - 7) & 1) ? (buf.bn[((10) - 7) / 2] >> 32) : (buf.bn[((10) - 7) / 2] & (4294967295L)))) : (((6) & 1) ? (t_d[(6) / 2] &= (4294967295L)) : (t_d[(6) / 2] = 0));
      ;
    }
    ;
    carry = (int)bn_add_words(r_d, r_d, t_d, (224 + (8 * 8) - 1) / (8 * 8));
    {
      (((0) - 7) >= 0) ? (((0) & 1) ? (t_d[(0) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(0) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((0) & 1) ? (t_d[(0) / 2] &= (4294967295L)) : (t_d[(0) / 2] = 0));
      ;
      (((0) - 7) >= 0) ? (((1) & 1) ? (t_d[(1) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(1) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((1) & 1) ? (t_d[(1) / 2] &= (4294967295L)) : (t_d[(1) / 2] = 0));
      ;
      (((0) - 7) >= 0) ? (((2) & 1) ? (t_d[(2) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(2) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((2) & 1) ? (t_d[(2) / 2] &= (4294967295L)) : (t_d[(2) / 2] = 0));
      ;
      (((11) - 7) >= 0) ? (((3) & 1) ? (t_d[(3) / 2] |= (((11) - 7) & 1) ? (buf.bn[((11) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((11) - 7) / 2] << 32)) : (t_d[(3) / 2] = (((11) - 7) & 1) ? (buf.bn[((11) - 7) / 2] >> 32) : (buf.bn[((11) - 7) / 2] & (4294967295L)))) : (((3) & 1) ? (t_d[(3) / 2] &= (4294967295L)) : (t_d[(3) / 2] = 0));
      ;
      (((12) - 7) >= 0) ? (((4) & 1) ? (t_d[(4) / 2] |= (((12) - 7) & 1) ? (buf.bn[((12) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((12) - 7) / 2] << 32)) : (t_d[(4) / 2] = (((12) - 7) & 1) ? (buf.bn[((12) - 7) / 2] >> 32) : (buf.bn[((12) - 7) / 2] & (4294967295L)))) : (((4) & 1) ? (t_d[(4) / 2] &= (4294967295L)) : (t_d[(4) / 2] = 0));
      ;
      (((13) - 7) >= 0) ? (((5) & 1) ? (t_d[(5) / 2] |= (((13) - 7) & 1) ? (buf.bn[((13) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((13) - 7) / 2] << 32)) : (t_d[(5) / 2] = (((13) - 7) & 1) ? (buf.bn[((13) - 7) / 2] >> 32) : (buf.bn[((13) - 7) / 2] & (4294967295L)))) : (((5) & 1) ? (t_d[(5) / 2] &= (4294967295L)) : (t_d[(5) / 2] = 0));
      ;
      (((0) - 7) >= 0) ? (((6) & 1) ? (t_d[(6) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(6) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((6) & 1) ? (t_d[(6) / 2] &= (4294967295L)) : (t_d[(6) / 2] = 0));
      ;
    }
    ;
    carry += (int)bn_add_words(r_d, r_d, t_d, (224 + (8 * 8) - 1) / (8 * 8));
    {
      (((7) - 7) >= 0) ? (((0) & 1) ? (t_d[(0) / 2] |= (((7) - 7) & 1) ? (buf.bn[((7) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((7) - 7) / 2] << 32)) : (t_d[(0) / 2] = (((7) - 7) & 1) ? (buf.bn[((7) - 7) / 2] >> 32) : (buf.bn[((7) - 7) / 2] & (4294967295L)))) : (((0) & 1) ? (t_d[(0) / 2] &= (4294967295L)) : (t_d[(0) / 2] = 0));
      ;
      (((8) - 7) >= 0) ? (((1) & 1) ? (t_d[(1) / 2] |= (((8) - 7) & 1) ? (buf.bn[((8) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((8) - 7) / 2] << 32)) : (t_d[(1) / 2] = (((8) - 7) & 1) ? (buf.bn[((8) - 7) / 2] >> 32) : (buf.bn[((8) - 7) / 2] & (4294967295L)))) : (((1) & 1) ? (t_d[(1) / 2] &= (4294967295L)) : (t_d[(1) / 2] = 0));
      ;
      (((9) - 7) >= 0) ? (((2) & 1) ? (t_d[(2) / 2] |= (((9) - 7) & 1) ? (buf.bn[((9) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((9) - 7) / 2] << 32)) : (t_d[(2) / 2] = (((9) - 7) & 1) ? (buf.bn[((9) - 7) / 2] >> 32) : (buf.bn[((9) - 7) / 2] & (4294967295L)))) : (((2) & 1) ? (t_d[(2) / 2] &= (4294967295L)) : (t_d[(2) / 2] = 0));
      ;
      (((10) - 7) >= 0) ? (((3) & 1) ? (t_d[(3) / 2] |= (((10) - 7) & 1) ? (buf.bn[((10) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((10) - 7) / 2] << 32)) : (t_d[(3) / 2] = (((10) - 7) & 1) ? (buf.bn[((10) - 7) / 2] >> 32) : (buf.bn[((10) - 7) / 2] & (4294967295L)))) : (((3) & 1) ? (t_d[(3) / 2] &= (4294967295L)) : (t_d[(3) / 2] = 0));
      ;
      (((11) - 7) >= 0) ? (((4) & 1) ? (t_d[(4) / 2] |= (((11) - 7) & 1) ? (buf.bn[((11) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((11) - 7) / 2] << 32)) : (t_d[(4) / 2] = (((11) - 7) & 1) ? (buf.bn[((11) - 7) / 2] >> 32) : (buf.bn[((11) - 7) / 2] & (4294967295L)))) : (((4) & 1) ? (t_d[(4) / 2] &= (4294967295L)) : (t_d[(4) / 2] = 0));
      ;
      (((12) - 7) >= 0) ? (((5) & 1) ? (t_d[(5) / 2] |= (((12) - 7) & 1) ? (buf.bn[((12) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((12) - 7) / 2] << 32)) : (t_d[(5) / 2] = (((12) - 7) & 1) ? (buf.bn[((12) - 7) / 2] >> 32) : (buf.bn[((12) - 7) / 2] & (4294967295L)))) : (((5) & 1) ? (t_d[(5) / 2] &= (4294967295L)) : (t_d[(5) / 2] = 0));
      ;
      (((13) - 7) >= 0) ? (((6) & 1) ? (t_d[(6) / 2] |= (((13) - 7) & 1) ? (buf.bn[((13) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((13) - 7) / 2] << 32)) : (t_d[(6) / 2] = (((13) - 7) & 1) ? (buf.bn[((13) - 7) / 2] >> 32) : (buf.bn[((13) - 7) / 2] & (4294967295L)))) : (((6) & 1) ? (t_d[(6) / 2] &= (4294967295L)) : (t_d[(6) / 2] = 0));
      ;
    }
    ;
    carry -= (int)bn_sub_words(r_d, r_d, t_d, (224 + (8 * 8) - 1) / (8 * 8));
    {
      (((11) - 7) >= 0) ? (((0) & 1) ? (t_d[(0) / 2] |= (((11) - 7) & 1) ? (buf.bn[((11) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((11) - 7) / 2] << 32)) : (t_d[(0) / 2] = (((11) - 7) & 1) ? (buf.bn[((11) - 7) / 2] >> 32) : (buf.bn[((11) - 7) / 2] & (4294967295L)))) : (((0) & 1) ? (t_d[(0) / 2] &= (4294967295L)) : (t_d[(0) / 2] = 0));
      ;
      (((12) - 7) >= 0) ? (((1) & 1) ? (t_d[(1) / 2] |= (((12) - 7) & 1) ? (buf.bn[((12) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((12) - 7) / 2] << 32)) : (t_d[(1) / 2] = (((12) - 7) & 1) ? (buf.bn[((12) - 7) / 2] >> 32) : (buf.bn[((12) - 7) / 2] & (4294967295L)))) : (((1) & 1) ? (t_d[(1) / 2] &= (4294967295L)) : (t_d[(1) / 2] = 0));
      ;
      (((13) - 7) >= 0) ? (((2) & 1) ? (t_d[(2) / 2] |= (((13) - 7) & 1) ? (buf.bn[((13) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((13) - 7) / 2] << 32)) : (t_d[(2) / 2] = (((13) - 7) & 1) ? (buf.bn[((13) - 7) / 2] >> 32) : (buf.bn[((13) - 7) / 2] & (4294967295L)))) : (((2) & 1) ? (t_d[(2) / 2] &= (4294967295L)) : (t_d[(2) / 2] = 0));
      ;
      (((0) - 7) >= 0) ? (((3) & 1) ? (t_d[(3) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(3) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((3) & 1) ? (t_d[(3) / 2] &= (4294967295L)) : (t_d[(3) / 2] = 0));
      ;
      (((0) - 7) >= 0) ? (((4) & 1) ? (t_d[(4) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(4) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((4) & 1) ? (t_d[(4) / 2] &= (4294967295L)) : (t_d[(4) / 2] = 0));
      ;
      (((0) - 7) >= 0) ? (((5) & 1) ? (t_d[(5) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(5) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((5) & 1) ? (t_d[(5) / 2] &= (4294967295L)) : (t_d[(5) / 2] = 0));
      ;
      (((0) - 7) >= 0) ? (((6) & 1) ? (t_d[(6) / 2] |= (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] & (18446744069414584320UL)) : (buf.bn[((0) - 7) / 2] << 32)) : (t_d[(6) / 2] = (((0) - 7) & 1) ? (buf.bn[((0) - 7) / 2] >> 32) : (buf.bn[((0) - 7) / 2] & (4294967295L)))) : (((6) & 1) ? (t_d[(6) / 2] &= (4294967295L)) : (t_d[(6) / 2] = 0));
      ;
    }
    ;
    carry -= (int)bn_sub_words(r_d, r_d, t_d, (224 + (8 * 8) - 1) / (8 * 8));
    carry = (int)(r_d[(224 + (8 * 8) - 1) / (8 * 8) - 1] >> 32);
  }
  adjust = bn_sub_words;
  if (carry > 0) {
    carry = (int)bn_sub_words(r_d, r_d, _nist_p_224[carry - 1], (224 + (8 * 8) - 1) / (8 * 8));
    carry = (int)(~(r_d[(224 + (8 * 8) - 1) / (8 * 8) - 1] >> 32)) & 1;
  } else
    if (carry < 0) {
      carry = (int)bn_add_words(r_d, r_d, _nist_p_224[-carry - 1], (224 + (8 * 8) - 1) / (8 * 8));
      adjust = carry ? bn_sub_words : bn_add_words;
    } else
      carry = 1;
  res = ((*adjust)(c_d, r_d, _nist_p_224[0], (224 + (8 * 8) - 1) / (8 * 8)) && carry) ? r_d : c_d;
  nist_cp_bn(r_d, res, (224 + (8 * 8) - 1) / (8 * 8));
  r->top = (224 + (8 * 8) - 1) / (8 * 8);
  bn_correct_top(r);
  return 1;
}

c_union c2lean_anon_3 {
  BN_ULONG bn[4];
  unsigned int ui[8];
};

c_fn int BN_nist_mod_256(BIGNUM * r, const BIGNUM * a, const BIGNUM * field, BN_CTX * ctx) {
  int i;
  int top = a->top;
  int carry = 0;
  BN_ULONG * a_d = a->d;
  BN_ULONG * r_d;
  union c2lean_anon_3 buf;
  BN_ULONG c_d[4];
  BN_ULONG * res;
  bn_addsub_f adjust;
  static const BIGNUM ossl_bignum_nist_p_256_sqr = { (BN_ULONG *)_nist_p_256_sqr, ((sizeof((_nist_p_256_sqr))) / (sizeof(((_nist_p_256_sqr)[0])))), ((sizeof((_nist_p_256_sqr))) / (sizeof(((_nist_p_256_sqr)[0])))), 0, 2 };
  field = &ossl_bignum_nist_p_256;
  if (BN_is_negative(a) || BN_ucmp(a, &ossl_bignum_nist_p_256_sqr) >= 0)
    return BN_nnmod(r, a, field, ctx);
  i = BN_ucmp(field, a);
  if (i == 0) {
    BN_zero_ex(r);
    return 1;
  } else
    if (i > 0)
      return (r == a) ? 1 : (BN_copy(r, a) != ((void *)0));
  if (r != a) {
    if (!bn_wexpand(r, (256 + (8 * 8) - 1) / (8 * 8)))
      return 0;
    r_d = r->d;
    nist_cp_bn(r_d, a_d, (256 + (8 * 8) - 1) / (8 * 8));
  } else
    r_d = a_d;
  {
    int ii;
    const BN_ULONG * src = a_d + (256 + (8 * 8) - 1) / (8 * 8);
    for (ii = 0; ii < top - (256 + (8 * 8) - 1) / (8 * 8); ii++)
      (buf.bn)[ii] = src[ii];
    for (; ii < (256 + (8 * 8) - 1) / (8 * 8); ii++)
      (buf.bn)[ii] = 0;
  }
  ;
  {
    long long acc;
    unsigned int * rp = (unsigned int *)r_d;
    const unsigned int * bp = (const unsigned int *)buf.ui;
    acc = load_u32(&rp[0]);
    acc += bp[8 - 8];
    acc += bp[9 - 8];
    acc -= bp[11 - 8];
    acc -= bp[12 - 8];
    acc -= bp[13 - 8];
    acc -= bp[14 - 8];
    store_lo32(&rp[0], acc);
    acc >>= 32;
    acc += load_u32(&rp[1]);
    acc += bp[9 - 8];
    acc += bp[10 - 8];
    acc -= bp[12 - 8];
    acc -= bp[13 - 8];
    acc -= bp[14 - 8];
    acc -= bp[15 - 8];
    store_lo32(&rp[1], acc);
    acc >>= 32;
    acc += load_u32(&rp[2]);
    acc += bp[10 - 8];
    acc += bp[11 - 8];
    acc -= bp[13 - 8];
    acc -= bp[14 - 8];
    acc -= bp[15 - 8];
    store_lo32(&rp[2], acc);
    acc >>= 32;
    acc += load_u32(&rp[3]);
    acc += bp[11 - 8];
    acc += bp[11 - 8];
    acc += bp[12 - 8];
    acc += bp[12 - 8];
    acc += bp[13 - 8];
    acc -= bp[15 - 8];
    acc -= bp[8 - 8];
    acc -= bp[9 - 8];
    store_lo32(&rp[3], acc);
    acc >>= 32;
    acc += load_u32(&rp[4]);
    acc += bp[12 - 8];
    acc += bp[12 - 8];
    acc += bp[13 - 8];
    acc += bp[13 - 8];
    acc += bp[14 - 8];
    acc -= bp[9 - 8];
    acc -= bp[10 - 8];
    store_lo32(&rp[4], acc);
    acc >>= 32;
    acc += load_u32(&rp[5]);
    acc += bp[13 - 8];
    acc += bp[13 - 8];
    acc += bp[14 - 8];
    acc += bp[14 - 8];
    acc += bp[15 - 8];
    acc -= bp[10 - 8];
    acc -= bp[11 - 8];
    store_lo32(&rp[5], acc);
    acc >>= 32;
    acc += load_u32(&rp[6]);
    acc += bp[14 - 8];
    acc += bp[14 - 8];
    acc += bp[15 - 8];
    acc += bp[15 - 8];
    acc += bp[14 - 8];
    acc += bp[13 - 8];
    acc -= bp[8 - 8];
    acc -= bp[9 - 8];
    store_lo32(&rp[6], acc);
    acc >>= 32;
    acc += load_u32(&rp[7]);
    acc += bp[15 - 8];
    acc += bp[15 - 8];
    acc += bp[15 - 8];
    acc += bp[8 - 8];
    acc -= bp[10 - 8];
    acc -= bp[11 - 8];
    acc -= bp[12 - 8];
    acc -= bp[13 - 8];
    store_lo32(&rp[7], acc);
    carry = (int)(acc >> 32);
  }
  adjust = bn_sub_words;
  if (carry > 0)
    carry = (int)bn_sub_words(r_d, r_d, _nist_p_256[carry - 1], (256 + (8 * 8) - 1) / (8 * 8));
  else
    if (carry < 0) {
      carry = (int)bn_add_words(r_d, r_d, _nist_p_256[-carry - 1], (256 + (8 * 8) - 1) / (8 * 8));
      adjust = carry ? bn_sub_words : bn_add_words;
    } else
      carry = 1;
  res = ((*adjust)(c_d, r_d, _nist_p_256[0], (256 + (8 * 8) - 1) / (8 * 8)) && carry) ? r_d : c_d;
  nist_cp_bn(r_d, res, (256 + (8 * 8) - 1) / (8 * 8));
  r->top = (256 + (8 * 8) - 1) / (8 * 8);
  bn_correct_top(r);
  return 1;
}

c_union c2lean_anon_4 {
  BN_ULONG bn[6];
  unsigned int ui[12];
};

c_fn int BN_nist_mod_384(BIGNUM * r, const BIGNUM * a, const BIGNUM * field, BN_CTX * ctx) {
  int i;
  int top = a->top;
  int carry = 0;
  BN_ULONG * r_d;
  BN_ULONG * a_d = a->d;
  union c2lean_anon_4 buf;
  BN_ULONG c_d[6];
  BN_ULONG * res;
  bn_addsub_f adjust;
  static const BIGNUM ossl_bignum_nist_p_384_sqr = { (BN_ULONG *)_nist_p_384_sqr, ((sizeof((_nist_p_384_sqr))) / (sizeof(((_nist_p_384_sqr)[0])))), ((sizeof((_nist_p_384_sqr))) / (sizeof(((_nist_p_384_sqr)[0])))), 0, 2 };
  field = &ossl_bignum_nist_p_384;
  if (BN_is_negative(a) || BN_ucmp(a, &ossl_bignum_nist_p_384_sqr) >= 0)
    return BN_nnmod(r, a, field, ctx);
  i = BN_ucmp(field, a);
  if (i == 0) {
    BN_zero_ex(r);
    return 1;
  } else
    if (i > 0)
      return (r == a) ? 1 : (BN_copy(r, a) != ((void *)0));
  if (r != a) {
    if (!bn_wexpand(r, (384 + (8 * 8) - 1) / (8 * 8)))
      return 0;
    r_d = r->d;
    nist_cp_bn(r_d, a_d, (384 + (8 * 8) - 1) / (8 * 8));
  } else
    r_d = a_d;
  {
    int ii;
    const BN_ULONG * src = a_d + (384 + (8 * 8) - 1) / (8 * 8);
    for (ii = 0; ii < top - (384 + (8 * 8) - 1) / (8 * 8); ii++)
      (buf.bn)[ii] = src[ii];
    for (; ii < (384 + (8 * 8) - 1) / (8 * 8); ii++)
      (buf.bn)[ii] = 0;
  }
  ;
  {
    long long acc;
    unsigned int * rp = (unsigned int *)r_d;
    const unsigned int * bp = (const unsigned int *)buf.ui;
    acc = load_u32(&rp[0]);
    acc += bp[12 - 12];
    acc += bp[21 - 12];
    acc += bp[20 - 12];
    acc -= bp[23 - 12];
    store_lo32(&rp[0], acc);
    acc >>= 32;
    acc += load_u32(&rp[1]);
    acc += bp[13 - 12];
    acc += bp[22 - 12];
    acc += bp[23 - 12];
    acc -= bp[12 - 12];
    acc -= bp[20 - 12];
    store_lo32(&rp[1], acc);
    acc >>= 32;
    acc += load_u32(&rp[2]);
    acc += bp[14 - 12];
    acc += bp[23 - 12];
    acc -= bp[13 - 12];
    acc -= bp[21 - 12];
    store_lo32(&rp[2], acc);
    acc >>= 32;
    acc += load_u32(&rp[3]);
    acc += bp[15 - 12];
    acc += bp[12 - 12];
    acc += bp[20 - 12];
    acc += bp[21 - 12];
    acc -= bp[14 - 12];
    acc -= bp[22 - 12];
    acc -= bp[23 - 12];
    store_lo32(&rp[3], acc);
    acc >>= 32;
    acc += load_u32(&rp[4]);
    acc += bp[21 - 12];
    acc += bp[21 - 12];
    acc += bp[16 - 12];
    acc += bp[13 - 12];
    acc += bp[12 - 12];
    acc += bp[20 - 12];
    acc += bp[22 - 12];
    acc -= bp[15 - 12];
    acc -= bp[23 - 12];
    acc -= bp[23 - 12];
    store_lo32(&rp[4], acc);
    acc >>= 32;
    acc += load_u32(&rp[5]);
    acc += bp[22 - 12];
    acc += bp[22 - 12];
    acc += bp[17 - 12];
    acc += bp[14 - 12];
    acc += bp[13 - 12];
    acc += bp[21 - 12];
    acc += bp[23 - 12];
    acc -= bp[16 - 12];
    store_lo32(&rp[5], acc);
    acc >>= 32;
    acc += load_u32(&rp[6]);
    acc += bp[23 - 12];
    acc += bp[23 - 12];
    acc += bp[18 - 12];
    acc += bp[15 - 12];
    acc += bp[14 - 12];
    acc += bp[22 - 12];
    acc -= bp[17 - 12];
    store_lo32(&rp[6], acc);
    acc >>= 32;
    acc += load_u32(&rp[7]);
    acc += bp[19 - 12];
    acc += bp[16 - 12];
    acc += bp[15 - 12];
    acc += bp[23 - 12];
    acc -= bp[18 - 12];
    store_lo32(&rp[7], acc);
    acc >>= 32;
    acc += load_u32(&rp[8]);
    acc += bp[20 - 12];
    acc += bp[17 - 12];
    acc += bp[16 - 12];
    acc -= bp[19 - 12];
    store_lo32(&rp[8], acc);
    acc >>= 32;
    acc += load_u32(&rp[9]);
    acc += bp[21 - 12];
    acc += bp[18 - 12];
    acc += bp[17 - 12];
    acc -= bp[20 - 12];
    store_lo32(&rp[9], acc);
    acc >>= 32;
    acc += load_u32(&rp[10]);
    acc += bp[22 - 12];
    acc += bp[19 - 12];
    acc += bp[18 - 12];
    acc -= bp[21 - 12];
    store_lo32(&rp[10], acc);
    acc >>= 32;
    acc += load_u32(&rp[11]);
    acc += bp[23 - 12];
    acc += bp[20 - 12];
    acc += bp[19 - 12];
    acc -= bp[22 - 12];
    store_lo32(&rp[11], acc);
    carry = (int)(acc >> 32);
  }
  adjust = bn_sub_words;
  if (carry > 0)
    carry = (int)bn_sub_words(r_d, r_d, _nist_p_384[carry - 1], (384 + (8 * 8) - 1) / (8 * 8));
  else
    if (carry < 0) {
      carry = (int)bn_add_words(r_d, r_d, _nist_p_384[-carry - 1], (384 + (8 * 8) - 1) / (8 * 8));
      adjust = carry ? bn_sub_words : bn_add_words;
    } else
      carry = 1;
  res = ((*adjust)(c_d, r_d, _nist_p_384[0], (384 + (8 * 8) - 1) / (8 * 8)) && carry) ? r_d : c_d;
  nist_cp_bn(r_d, res, (384 + (8 * 8) - 1) / (8 * 8));
  r->top = (384 + (8 * 8) - 1) / (8 * 8);
  bn_correct_top(r);
  return 1;
}

c_fn int BN_nist_mod_521(BIGNUM * r, const BIGNUM * a, const BIGNUM * field, BN_CTX * ctx) {
  int top = a->top;
  int i;
  BN_ULONG * r_d;
  BN_ULONG * a_d = a->d;
  BN_ULONG t_d[9];
  BN_ULONG val;
  BN_ULONG tmp;
  BN_ULONG * res;
  static const BIGNUM ossl_bignum_nist_p_521_sqr = { (BN_ULONG *)_nist_p_521_sqr, ((sizeof((_nist_p_521_sqr))) / (sizeof(((_nist_p_521_sqr)[0])))), ((sizeof((_nist_p_521_sqr))) / (sizeof(((_nist_p_521_sqr)[0])))), 0, 2 };
  field = &ossl_bignum_nist_p_521;
  if (BN_is_negative(a) || BN_ucmp(a, &ossl_bignum_nist_p_521_sqr) >= 0)
    return BN_nnmod(r, a, field, ctx);
  i = BN_ucmp(field, a);
  if (i == 0) {
    BN_zero_ex(r);
    return 1;
  } else
    if (i > 0)
      return (r == a) ? 1 : (BN_copy(r, a) != ((void *)0));
  if (r != a) {
    if (!bn_wexpand(r, (521 + (8 * 8) - 1) / (8 * 8)))
      return 0;
    r_d = r->d;
    nist_cp_bn(r_d, a_d, (521 + (8 * 8) - 1) / (8 * 8));
  } else
    r_d = a_d;
  {
    int ii;
    const BN_ULONG * src = a_d + ((521 + (8 * 8) - 1) / (8 * 8) - 1);
    for (ii = 0; ii < top - ((521 + (8 * 8) - 1) / (8 * 8) - 1); ii++)
      (t_d)[ii] = src[ii];
    for (; ii < (521 + (8 * 8) - 1) / (8 * 8); ii++)
      (t_d)[ii] = 0;
  }
  ;
  for (val = t_d[0], i = 0; i < (521 + (8 * 8) - 1) / (8 * 8) - 1; i++) {
    t_d[i] = (val >> (521 % (8 * 8)) | (tmp = t_d[i + 1]) << ((8 * 8) - (521 % (8 * 8)))) & (18446744073709551615UL);
    val = tmp;
  }
  t_d[i] = val >> (521 % (8 * 8));
  r_d[i] &= ((BN_ULONG)(18446744073709551615UL) >> ((8 * 8) - (521 % (8 * 8))));
  bn_add_words(r_d, r_d, t_d, (521 + (8 * 8) - 1) / (8 * 8));
  res = bn_sub_words(t_d, r_d, _nist_p_521, (521 + (8 * 8) - 1) / (8 * 8)) ? r_d : t_d;
  nist_cp_bn(r_d, res, (521 + (8 * 8) - 1) / (8 * 8));
  r->top = (521 + (8 * 8) - 1) / (8 * 8);
  bn_correct_top(r);
  return 1;
}

c_typedef int (*c2lean_fnret_1)(BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *);

c_fn c2lean_fnret_1 BN_nist_mod_func(const BIGNUM * p) {
  if (BN_ucmp(&ossl_bignum_nist_p_192, p) == 0)
    return BN_nist_mod_192;
  if (BN_ucmp(&ossl_bignum_nist_p_224, p) == 0)
    return BN_nist_mod_224;
  if (BN_ucmp(&ossl_bignum_nist_p_256, p) == 0)
    return BN_nist_mod_256;
  if (BN_ucmp(&ossl_bignum_nist_p_384, p) == 0)
    return BN_nist_mod_384;
  if (BN_ucmp(&ossl_bignum_nist_p_521, p) == 0)
    return BN_nist_mod_521;
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnNist
