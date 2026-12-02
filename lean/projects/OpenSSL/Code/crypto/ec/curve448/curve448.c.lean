import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEcCurve448.Curve448

open C99

c_tu_begin sourceTU "crypto/ec/curve448/curve448.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef uint64_t c448_word_t;

c_typedef int64_t c448_sword_t;

c_typedef uint64_t c448_bool_t;

c_typedef enum { C448_SUCCESS = -1, C448_FAILURE = 0 } c448_error_t;

c_fn static inline c448_error_t c448_succeed_if(c448_bool_t x) {
  return (c448_error_t)x;
}

c_proto static inline uint64_t constant_time_msb_64(uint64_t a);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline unsigned char constant_time_select_8(unsigned char mask, unsigned char a, unsigned char b);

c_proto static inline uint64_t constant_time_select_64(uint64_t mask, uint64_t a, uint64_t b);

c_fn static inline uint64_t constant_time_msb_64(uint64_t a) {
  return 0 - (a >> 63);
}

c_fn static inline size_t constant_time_msb_s(size_t a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline size_t constant_time_is_zero_s(size_t a) {
  return constant_time_msb_s(~a & (a - 1));
}

c_fn static inline uint64_t constant_time_is_zero_64(uint64_t a) {
  return constant_time_msb_64(~a & (a - 1));
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline uint64_t value_barrier_64(uint64_t a) {
  uint64_t r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_fn static inline unsigned char constant_time_select_8(unsigned char mask, unsigned char a, unsigned char b) {
  return (unsigned char)constant_time_select(mask, a, b);
}

c_fn static inline uint64_t constant_time_select_64(uint64_t mask, uint64_t a, uint64_t b) {
  return (value_barrier_64(mask) & a) | (value_barrier_64(~mask) & b);
}

c_fn static inline void constant_time_cond_swap_64(uint64_t mask, uint64_t * a, uint64_t * b) {
  uint64_t xor = *a ^ *b;
  xor &= value_barrier_64(mask);
  *a ^= xor;
  *b ^= xor;
}

c_fn static inline void constant_time_lookup(void * out, const void * table, size_t rowsize, size_t numrows, size_t idx) {
  size_t i;
  size_t j;
  const unsigned char * tablec = (const unsigned char *)table;
  unsigned char * outc = (unsigned char *)out;
  unsigned char mask;
  memset(out, 0, rowsize);
  for (i = 0; i < numrows; i++, idx.-) {
    mask = (unsigned char)constant_time_is_zero_s(idx);
    for (j = 0; j < rowsize; j++)
      *(outc + j) |= constant_time_select_8(mask, *(tablec++), 0);
  }
}

c_typedef uint64_t word_t;

c_typedef uint64_t mask_t;

c_typedef int64_t sword_t;

c_fn static inline c448_bool_t mask_to_bool(mask_t m) {
  return (c448_sword_t)(sword_t)m;
}

c_struct gf_s {
  word_t limb[8];
} c_aligned(16);

c_typedef struct gf_s gf_s;

c_typedef struct gf_s gf[1];

c_pp "static inline void gf_copy(struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void gf_copy(struct gf_s * out, const struct gf_s * a) {
  *out = *a;
}

c_pp "static inline void gf_add_RAW(struct gf_s *, const struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_proto static inline void gf_add_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_pp "static inline void gf_sub_RAW(struct gf_s *, const struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_proto static inline void gf_sub_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_pp "static inline void gf_bias(struct gf_s *, int) __attribute__((always_inline));"
c_proto static inline void gf_bias(struct gf_s * inout, int amount);

c_pp "static inline void gf_weak_reduce(struct gf_s *) __attribute__((always_inline));"
c_proto static inline void gf_weak_reduce(struct gf_s * inout);

c_proto void gf_add(struct gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_proto void gf_sub(struct gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_proto void ossl_gf_mul(gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_proto void ossl_gf_mulw_unsigned(gf_s * out, const struct gf_s * a, uint32_t b);

c_proto void ossl_gf_sqr(gf_s * out, const struct gf_s * a);

c_proto mask_t gf_isr(struct gf_s * a, const struct gf_s * x);

c_proto mask_t gf_eq(const struct gf_s * x, const struct gf_s * y);

c_proto mask_t gf_lobit(const struct gf_s * x);

c_proto void gf_serialize(uint8_t * serial, const struct gf_s * x, int with_highbit);

c_proto mask_t gf_deserialize(struct gf_s * x, const uint8_t * serial, int with_hibit, uint8_t hi_nmask);

c_pp "__attribute__((unused))"
c_fn static inline void gf_add_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b) {
  unsigned int i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++)
    out->limb[i] = a->limb[i] + b->limb[i];
  gf_weak_reduce(out);
}

c_pp "__attribute__((unused))"
c_fn static inline void gf_sub_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b) {
  uint64_t co1 = ((1ULL << 56) - 1) * 2;
  uint64_t co2 = co1 - 2;
  unsigned int i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++)
    out->limb[i] = a->limb[i] - b->limb[i] + ((i == (64 / (sizeof(word_t))) / 2) ? co2 : co1);
  gf_weak_reduce(out);
}

c_pp "__attribute__((unused))"
c_fn static inline void gf_bias(struct gf_s * a, int amt) {
}

c_pp "__attribute__((unused))"
c_fn static inline void gf_weak_reduce(struct gf_s * a) {
  uint64_t mask = (1ULL << 56) - 1;
  uint64_t tmp = a->limb[(64 / (sizeof(word_t))) - 1] >> 56;
  unsigned int i;
  a->limb[(64 / (sizeof(word_t))) / 2] += tmp;
  for (i = (64 / (sizeof(word_t))) - 1; i > 0; i.-)
    a->limb[i] = (a->limb[i] & mask) + (a->limb[i - 1] >> 56);
  a->limb[0] = (a->limb[0] & mask) + tmp;
}

c_global static const gf ZERO = { { { 0 } } };

c_global static const gf ONE = { { { 1 } } };

c_fn static inline void gf_sub_nr(struct gf_s * c, const struct gf_s * a, const struct gf_s * b) {
  gf_sub_RAW(c, a, b);
  gf_bias(c, 2);
  if (9999 < 3)
    gf_weak_reduce(c);
}

c_fn static inline void gf_subx_nr(struct gf_s * c, const struct gf_s * a, const struct gf_s * b, int amt) {
  gf_sub_RAW(c, a, b);
  gf_bias(c, amt);
  if (9999 < amt + 1)
    gf_weak_reduce(c);
}

c_fn static inline void gf_mulw(struct gf_s * c, const struct gf_s * a, int32_t w) {
  if (w > 0) {
    ossl_gf_mulw_unsigned(c, a, w);
  } else {
    ossl_gf_mulw_unsigned(c, a, -w);
    gf_sub(c, ZERO, c);
  }
}

c_fn static inline void gf_cond_sel(struct gf_s * x, const struct gf_s * y, const struct gf_s * z, mask_t is_z) {
  size_t i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++) {
    x[0].limb[i] = constant_time_select_64(is_z, z[0].limb[i], y[0].limb[i]);
  }
}

c_fn static inline void gf_cond_neg(struct gf_s * x, mask_t neg) {
  gf y;
  gf_sub(y, ZERO, x);
  gf_cond_sel(x, x, y, neg);
}

c_fn static inline void gf_cond_swap(struct gf_s * x, gf_s * restrict y, mask_t swap) {
  size_t i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++) {
    constant_time_cond_swap_64(swap, &(x[0].limb[i]), &(y->limb[i]));
  }
}

c_typedef struct {
  gf a;
  gf b;
  gf c;
} niels_s;

c_typedef niels_s niels_t[1];

c_struct c2lean_anon_1 {
  niels_t n;
  gf z;
};

c_typedef struct c2lean_anon_1 pniels_t[1];

c_struct curve448_precomputed_s {
  niels_t table[80];
};

c_struct curve448_point_s {
  gf x;
  gf y;
  gf z;
  gf t;
};

c_typedef struct curve448_point_s curve448_point_t[1];

c_typedef struct curve448_precomputed_s curve448_precomputed_s;

c_struct curve448_scalar_s {
  c448_word_t limb[7];
};

c_typedef struct curve448_scalar_s curve448_scalar_t[1];

c_global extern const curve448_point_t ossl_curve448_point_identity;

c_global extern const struct curve448_precomputed_s * ossl_curve448_precomputed_base;

c_global extern const niels_t * ossl_curve448_wnaf_base;

c_proto void ossl_curve448_scalar_decode_long(struct curve448_scalar_s * out, const unsigned char * ser, size_t ser_len);

c_proto void ossl_curve448_scalar_add(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b);

c_proto void ossl_curve448_scalar_halve(struct curve448_scalar_s * out, const struct curve448_scalar_s * a);

c_fn static inline void curve448_point_copy(struct curve448_point_s * a, const struct curve448_point_s * b) {
  *a = *b;
}

c_proto void ossl_curve448_point_double(struct curve448_point_s * two_a, const struct curve448_point_s * a);

c_proto c448_error_t ossl_x448_int(uint8_t * out, const uint8_t * base, const uint8_t * scalar);

c_proto void ossl_curve448_point_mul_by_ratio_and_encode_like_x448(uint8_t * out, const struct curve448_point_s * p);

c_proto void ossl_x448_derive_public_key(uint8_t * out, const uint8_t * scalar);

c_proto void ossl_curve448_precomputed_scalarmul(struct curve448_point_s * scaled, const curve448_precomputed_s * base, const struct curve448_scalar_s * scalar);

c_proto void ossl_curve448_point_destroy(struct curve448_point_s * point);

c_global static const curve448_scalar_t precomputed_scalarmul_adjustment = { { { (14444124641473310927ULL), (16804013053177170605ULL), (13479919532149348093ULL), (35221520739ULL) } } };

c_fn static void gf_invert(struct gf_s * y, const struct gf_s * x, int assert_nonzero) {
  mask_t ret;
  gf t1;
  gf t2;
  ossl_gf_sqr(t1, x);
  ret = gf_isr(t2, t1);
  (void)ret;
  if (assert_nonzero)
    ((void)(0));
  ossl_gf_sqr(t1, t2);
  ossl_gf_mul(t2, t1, x);
  gf_copy(y, t2);
}

c_global const curve448_point_t ossl_curve448_point_identity = { { { { { 0 } } }, { { { 1 } } }, { { { 1 } } }, { { { 0 } } } } };

c_fn static void point_double_internal(struct curve448_point_s * p, const struct curve448_point_s * q, int before_double) {
  gf a;
  gf b;
  gf c;
  gf d;
  ossl_gf_sqr(c, q->x);
  ossl_gf_sqr(a, q->y);
  gf_add_RAW(d, c, a);
  gf_add_RAW(p->t, q->y, q->x);
  ossl_gf_sqr(b, p->t);
  gf_subx_nr(b, b, d, 3);
  gf_sub_nr(p->t, a, c);
  ossl_gf_sqr(p->x, q->z);
  gf_add_RAW(p->z, p->x, p->x);
  gf_subx_nr(a, p->z, p->t, 4);
  if (9999 == 5)
    gf_weak_reduce(a);
  ossl_gf_mul(p->x, a, b);
  ossl_gf_mul(p->z, p->t, a);
  ossl_gf_mul(p->y, p->t, d);
  if (!before_double)
    ossl_gf_mul(p->t, b, d);
}

c_fn void ossl_curve448_point_double(struct curve448_point_s * p, const struct curve448_point_s * q) {
  point_double_internal(p, q, 0);
}

c_fn static inline void cond_neg_niels(niels_s * n, mask_t neg) {
  gf_cond_swap(n->a, n->b, neg);
  gf_cond_neg(n->c, neg);
}

c_fn static void pt_to_pniels(struct c2lean_anon_1 * b, const struct curve448_point_s * a) {
  gf_sub(b->n->a, a->y, a->x);
  gf_add(b->n->b, a->x, a->y);
  gf_mulw(b->n->c, a->t, 2 * ((-39081) - 1));
  gf_add(b->z, a->z, a->z);
}

c_fn static void pniels_to_pt(struct curve448_point_s * e, const struct c2lean_anon_1 * d) {
  gf eu;
  gf_add(eu, d->n->b, d->n->a);
  gf_sub(e->y, d->n->b, d->n->a);
  ossl_gf_mul(e->t, e->y, eu);
  ossl_gf_mul(e->x, d->z, e->y);
  ossl_gf_mul(e->y, d->z, eu);
  ossl_gf_sqr(e->z, d->z);
}

c_fn static void niels_to_pt(struct curve448_point_s * e, const niels_s * n) {
  gf_add(e->y, n->b, n->a);
  gf_sub(e->x, n->b, n->a);
  ossl_gf_mul(e->t, e->y, e->x);
  gf_copy(e->z, ONE);
}

c_fn static void add_niels_to_pt(struct curve448_point_s * d, const niels_s * e, int before_double) {
  gf a;
  gf b;
  gf c;
  gf_sub_nr(b, d->y, d->x);
  ossl_gf_mul(a, e->a, b);
  gf_add_RAW(b, d->x, d->y);
  ossl_gf_mul(d->y, e->b, b);
  ossl_gf_mul(d->x, e->c, d->t);
  gf_add_RAW(c, a, d->y);
  gf_sub_nr(b, d->y, a);
  gf_sub_nr(d->y, d->z, d->x);
  gf_add_RAW(a, d->x, d->z);
  ossl_gf_mul(d->z, a, d->y);
  ossl_gf_mul(d->x, d->y, b);
  ossl_gf_mul(d->y, a, c);
  if (!before_double)
    ossl_gf_mul(d->t, b, c);
}

c_fn static void sub_niels_from_pt(struct curve448_point_s * d, const niels_s * e, int before_double) {
  gf a;
  gf b;
  gf c;
  gf_sub_nr(b, d->y, d->x);
  ossl_gf_mul(a, e->b, b);
  gf_add_RAW(b, d->x, d->y);
  ossl_gf_mul(d->y, e->a, b);
  ossl_gf_mul(d->x, e->c, d->t);
  gf_add_RAW(c, a, d->y);
  gf_sub_nr(b, d->y, a);
  gf_add_RAW(d->y, d->z, d->x);
  gf_sub_nr(a, d->z, d->x);
  ossl_gf_mul(d->z, a, d->y);
  ossl_gf_mul(d->x, d->y, b);
  ossl_gf_mul(d->y, a, c);
  if (!before_double)
    ossl_gf_mul(d->t, b, c);
}

c_fn static void add_pniels_to_pt(struct curve448_point_s * p, const struct c2lean_anon_1 * pn, int before_double) {
  gf L0;
  ossl_gf_mul(L0, p->z, pn->z);
  gf_copy(p->z, L0);
  add_niels_to_pt(p, pn->n, before_double);
}

c_fn static void sub_pniels_from_pt(struct curve448_point_s * p, const struct c2lean_anon_1 * pn, int before_double) {
  gf L0;
  ossl_gf_mul(L0, p->z, pn->z);
  gf_copy(p->z, L0);
  sub_niels_from_pt(p, pn->n, before_double);
}

c_fn c448_bool_t ossl_curve448_point_eq(const struct curve448_point_s * p, const struct curve448_point_s * q) {
  mask_t succ;
  gf a;
  gf b;
  ossl_gf_mul(a, p->y, q->x);
  ossl_gf_mul(b, q->y, p->x);
  succ = gf_eq(a, b);
  return mask_to_bool(succ);
}

c_fn c448_bool_t ossl_curve448_point_valid(const struct curve448_point_s * p) {
  mask_t out;
  gf a;
  gf b;
  gf c;
  ossl_gf_mul(a, p->x, p->y);
  ossl_gf_mul(b, p->z, p->t);
  out = gf_eq(a, b);
  ossl_gf_sqr(a, p->x);
  ossl_gf_sqr(b, p->y);
  gf_sub(a, b, a);
  ossl_gf_sqr(b, p->t);
  gf_mulw(c, b, ((-39081) - 1));
  ossl_gf_sqr(b, p->z);
  gf_add(b, b, c);
  out &= gf_eq(a, b);
  out &= ~gf_eq(p->z, ZERO);
  return mask_to_bool(out);
}

c_fn static inline void constant_time_lookup_niels(niels_s * restrict ni, const niels_t * table, int nelts, int idx) {
  constant_time_lookup(ni, table, (sizeof(niels_s)), nelts, idx);
}

c_fn void ossl_curve448_precomputed_scalarmul(struct curve448_point_s * out, const curve448_precomputed_s * table, const struct curve448_scalar_s * scalar) {
  unsigned int i;
  unsigned int j;
  unsigned int k;
  const unsigned int n = 5;
  const unsigned int t = 5;
  const unsigned int s = 18;
  niels_t ni;
  curve448_scalar_t scalar1x;
  ossl_curve448_scalar_add(scalar1x, scalar, precomputed_scalarmul_adjustment);
  ossl_curve448_scalar_halve(scalar1x, scalar1x);
  for (i = s; i > 0; i.-) {
    if (i != s)
      point_double_internal(out, out, 0);
    for (j = 0; j < n; j++) {
      int tab = 0;
      mask_t invert;
      for (k = 0; k < t; k++) {
        unsigned int bit = (i - 1) + s * (k + j * t);
        if (bit < 446)
          tab |= (scalar1x->limb[bit / 64] >> (bit % 64) & 1) << k;
      }
      invert = (tab >> (t - 1)) - 1;
      tab ^= invert;
      tab &= (1 << (t - 1)) - 1;
      constant_time_lookup_niels(ni, &table->table[j << (t - 1)], 1 << (t - 1), tab);
      cond_neg_niels(ni, invert);
      if ((i != s) || j != 0)
        add_niels_to_pt(out, ni, j == n - 1 && i != 1);
      else
        niels_to_pt(out, ni);
    }
  }
  OPENSSL_cleanse(ni, (sizeof((ni))));
  OPENSSL_cleanse(scalar1x, (sizeof((scalar1x))));
}

c_fn void ossl_curve448_point_mul_by_ratio_and_encode_like_eddsa(uint8_t * enc, const struct curve448_point_s * p) {
  gf x;
  gf y;
  gf z;
  gf t;
  curve448_point_t q;
  curve448_point_copy(q, p);
  {
    gf u;
    ossl_gf_sqr(x, q->x);
    ossl_gf_sqr(t, q->y);
    gf_add(u, x, t);
    gf_add(z, q->y, q->x);
    ossl_gf_sqr(y, z);
    gf_sub(y, y, u);
    gf_sub(z, t, x);
    ossl_gf_sqr(x, q->z);
    gf_add(t, x, x);
    gf_sub(t, t, z);
    ossl_gf_mul(x, t, y);
    ossl_gf_mul(y, z, u);
    ossl_gf_mul(z, u, t);
    OPENSSL_cleanse(u, (sizeof((u))));
  }
  gf_invert(z, z, 1);
  ossl_gf_mul(t, x, z);
  ossl_gf_mul(x, y, z);
  enc[57 - 1] = 0;
  gf_serialize(enc, x, 1);
  enc[57 - 1] |= 128 & gf_lobit(t);
  OPENSSL_cleanse(x, (sizeof((x))));
  OPENSSL_cleanse(y, (sizeof((y))));
  OPENSSL_cleanse(z, (sizeof((z))));
  OPENSSL_cleanse(t, (sizeof((t))));
  ossl_curve448_point_destroy(q);
}

c_fn c448_error_t ossl_curve448_point_decode_like_eddsa_and_mul_by_ratio(struct curve448_point_s * p, const uint8_t * enc) {
  uint8_t enc2[57];
  mask_t low;
  mask_t succ;
  memcpy(enc2, enc, (sizeof((enc2))));
  low = ~constant_time_is_zero_64(enc2[57 - 1] & 128);
  enc2[57 - 1] &= ~128;
  succ = gf_deserialize(p->y, enc2, 1, 0);
  succ &= constant_time_is_zero_64(enc2[57 - 1]);
  ossl_gf_sqr(p->x, p->y);
  gf_sub(p->z, ONE, p->x);
  gf_mulw(p->t, p->x, (-39081));
  gf_sub(p->t, ONE, p->t);
  ossl_gf_mul(p->x, p->z, p->t);
  succ &= gf_isr(p->t, p->x);
  ossl_gf_mul(p->x, p->t, p->z);
  gf_cond_neg(p->x, gf_lobit(p->x) ^ low);
  gf_copy(p->z, ONE);
  {
    gf a;
    gf b;
    gf c;
    gf d;
    ossl_gf_sqr(c, p->x);
    ossl_gf_sqr(a, p->y);
    gf_add(d, c, a);
    gf_add(p->t, p->y, p->x);
    ossl_gf_sqr(b, p->t);
    gf_sub(b, b, d);
    gf_sub(p->t, a, c);
    ossl_gf_sqr(p->x, p->z);
    gf_add(p->z, p->x, p->x);
    gf_sub(a, p->z, d);
    ossl_gf_mul(p->x, a, b);
    ossl_gf_mul(p->z, p->t, a);
    ossl_gf_mul(p->y, p->t, d);
    ossl_gf_mul(p->t, b, d);
    OPENSSL_cleanse(a, (sizeof((a))));
    OPENSSL_cleanse(b, (sizeof((b))));
    OPENSSL_cleanse(c, (sizeof((c))));
    OPENSSL_cleanse(d, (sizeof((d))));
  }
  OPENSSL_cleanse(enc2, (sizeof((enc2))));
  ((void)(0));
  return c448_succeed_if(mask_to_bool(succ));
}

c_fn c448_error_t ossl_x448_int(uint8_t * out, const uint8_t * base, const uint8_t * scalar) {
  gf x1;
  gf x2;
  gf z2;
  gf x3;
  gf z3;
  gf t1;
  gf t2;
  int t;
  mask_t swap = 0;
  mask_t nz;
  (void)gf_deserialize(x1, base, 1, 0);
  gf_copy(x2, ONE);
  gf_copy(z2, ZERO);
  gf_copy(x3, x1);
  gf_copy(z3, ONE);
  for (t = 448 - 1; t >= 0; t.-) {
    uint8_t sb = scalar[t / 8];
    mask_t k_t;
    if (t / 8 == 0)
      sb &= -(uint8_t)4;
    else
      if (t == 448 - 1)
        sb = -1;
    k_t = (sb >> (t % 8)) & 1;
    k_t = 0 - k_t;
    swap ^= k_t;
    gf_cond_swap(x2, x3, swap);
    gf_cond_swap(z2, z3, swap);
    swap = k_t;
    gf_add_RAW(t1, x2, z2);
    gf_sub_nr(t2, x2, z2);
    gf_sub_nr(z2, x3, z3);
    ossl_gf_mul(x2, t1, z2);
    gf_add_RAW(z2, z3, x3);
    ossl_gf_mul(x3, t2, z2);
    gf_sub_nr(z3, x2, x3);
    ossl_gf_sqr(z2, z3);
    ossl_gf_mul(z3, x1, z2);
    gf_add_RAW(z2, x2, x3);
    ossl_gf_sqr(x3, z2);
    ossl_gf_sqr(z2, t1);
    ossl_gf_sqr(t1, t2);
    ossl_gf_mul(x2, z2, t1);
    gf_sub_nr(t2, z2, t1);
    gf_mulw(t1, t2, -(-39081));
    gf_add_RAW(t1, t1, z2);
    ossl_gf_mul(z2, t2, t1);
  }
  gf_cond_swap(x2, x3, swap);
  gf_cond_swap(z2, z3, swap);
  gf_invert(z2, z2, 0);
  ossl_gf_mul(x1, x2, z2);
  gf_serialize(out, x1, 1);
  nz = ~gf_eq(x1, ZERO);
  OPENSSL_cleanse(x1, (sizeof((x1))));
  OPENSSL_cleanse(x2, (sizeof((x2))));
  OPENSSL_cleanse(z2, (sizeof((z2))));
  OPENSSL_cleanse(x3, (sizeof((x3))));
  OPENSSL_cleanse(z3, (sizeof((z3))));
  OPENSSL_cleanse(t1, (sizeof((t1))));
  OPENSSL_cleanse(t2, (sizeof((t2))));
  return c448_succeed_if(mask_to_bool(nz));
}

c_fn void ossl_curve448_point_mul_by_ratio_and_encode_like_x448(uint8_t * out, const struct curve448_point_s * p) {
  curve448_point_t q;
  curve448_point_copy(q, p);
  gf_invert(q->t, q->x, 0);
  ossl_gf_mul(q->z, q->t, q->y);
  ossl_gf_sqr(q->y, q->z);
  gf_serialize(out, q->y, 1);
  ossl_curve448_point_destroy(q);
}

c_fn void ossl_x448_derive_public_key(uint8_t * out, const uint8_t * scalar) {
  uint8_t scalar2[56];
  curve448_scalar_t the_scalar;
  curve448_point_t p;
  unsigned int i;
  memcpy(scalar2, scalar, (sizeof((scalar2))));
  scalar2[0] &= -(uint8_t)4;
  scalar2[56 - 1] &= ~((0U - 1U) << ((448 + 7) % 8));
  scalar2[56 - 1] |= 1 << ((448 + 7) % 8);
  ossl_curve448_scalar_decode_long(the_scalar, scalar2, (sizeof((scalar2))));
  for (i = 1; i < 2; i <<= 1)
    ossl_curve448_scalar_halve(the_scalar, the_scalar);
  ossl_curve448_precomputed_scalarmul(p, ossl_curve448_precomputed_base, the_scalar);
  ossl_curve448_point_mul_by_ratio_and_encode_like_x448(out, p);
  ossl_curve448_point_destroy(p);
}

c_struct smvt_control {
  int power;
  int addend;
};

c_fn static int recode_wnaf(struct smvt_control * control, const struct curve448_scalar_s * scalar, unsigned int table_bits) {
  unsigned int table_size = 446 / (table_bits + 1) + 3;
  int position = table_size - 1;
  uint64_t current = scalar->limb[0] & 65535;
  uint32_t mask = (1 << (table_bits + 1)) - 1;
  unsigned int w;
  const unsigned int B_OVER_16 = (sizeof((scalar->limb[0]))) / 2;
  unsigned int n;
  unsigned int i;
  control[position].power = -1;
  control[position].addend = 0;
  position.-;
  for (w = 1; w < (446 - 1) / 16 + 3; w++) {
    if (w < (446 - 1) / 16 + 1) {
      current += (uint32_t)((scalar->limb[w / B_OVER_16] >> (16 * (w % B_OVER_16))) << 16);
    }
    while (current & 65535) {
      uint32_t pos = __builtin_ctz((uint32_t)current);
      uint32_t odd = (uint32_t)current >> pos;
      int32_t delta = odd & mask;
      ((void)(0));
      if (odd & (1 << (table_bits + 1)))
        delta -= (1 << (table_bits + 1));
      current -= delta * (1 << pos);
      control[position].power = pos + 16 * (w - 1);
      control[position].addend = delta;
      position.-;
    }
    current >>= 16;
  }
  ((void)(0));
  position++;
  n = table_size - position;
  for (i = 0; i < n; i++)
    control[i] = control[i + position];
  return n - 1;
}

c_fn static void prepare_wnaf_table(pniels_t * output, const struct curve448_point_s * working, unsigned int tbits) {
  curve448_point_t tmp;
  int i;
  pniels_t twop;
  pt_to_pniels(output[0], working);
  if (tbits == 0)
    return;
  ossl_curve448_point_double(tmp, working);
  pt_to_pniels(twop, tmp);
  add_pniels_to_pt(tmp, output[0], 0);
  pt_to_pniels(output[1], tmp);
  for (i = 2; i < 1 << tbits; i++) {
    add_pniels_to_pt(tmp, twop, 0);
    pt_to_pniels(output[i], tmp);
  }
  ossl_curve448_point_destroy(tmp);
  OPENSSL_cleanse(twop, (sizeof((twop))));
}

c_fn void ossl_curve448_base_double_scalarmul_non_secret(struct curve448_point_s * combo, const struct curve448_scalar_s * scalar1, const struct curve448_point_s * base2, const struct curve448_scalar_s * scalar2) {
  const int table_bits_var = 3;
  const int table_bits_pre = 5;
  struct smvt_control control_var[114];
  struct smvt_control control_pre[77];
  int ncb_pre = recode_wnaf(control_pre, scalar1, table_bits_pre);
  int ncb_var = recode_wnaf(control_var, scalar2, table_bits_var);
  pniels_t precmp_var[8];
  int contp = 0;
  int contv = 0;
  int i;
  prepare_wnaf_table(precmp_var, base2, table_bits_var);
  i = control_var[0].power;
  if (i < 0) {
    curve448_point_copy(combo, ossl_curve448_point_identity);
    return;
  }
  if (i > control_pre[0].power) {
    pniels_to_pt(combo, precmp_var[control_var[0].addend >> 1]);
    contv++;
  } else
    if (i == control_pre[0].power && i >= 0) {
      pniels_to_pt(combo, precmp_var[control_var[0].addend >> 1]);
      add_niels_to_pt(combo, ossl_curve448_wnaf_base[control_pre[0].addend >> 1], i);
      contv++;
      contp++;
    } else {
      i = control_pre[0].power;
      niels_to_pt(combo, ossl_curve448_wnaf_base[control_pre[0].addend >> 1]);
      contp++;
    }
  for (i.-; i >= 0; i.-) {
    int cv = (i == control_var[contv].power);
    int cp = (i == control_pre[contp].power);
    point_double_internal(combo, combo, i && !(cv || cp));
    if (cv) {
      ((void)(0));
      if (control_var[contv].addend > 0)
        add_pniels_to_pt(combo, precmp_var[control_var[contv].addend >> 1], i && !cp);
      else
        sub_pniels_from_pt(combo, precmp_var[(-control_var[contv].addend) >> 1], i && !cp);
      contv++;
    }
    if (cp) {
      ((void)(0));
      if (control_pre[contp].addend > 0)
        add_niels_to_pt(combo, ossl_curve448_wnaf_base[control_pre[contp].addend >> 1], i);
      else
        sub_niels_from_pt(combo, ossl_curve448_wnaf_base[(-control_pre[contp].addend) >> 1], i);
      contp++;
    }
  }
  OPENSSL_cleanse(control_var, (sizeof((control_var))));
  OPENSSL_cleanse(control_pre, (sizeof((control_pre))));
  OPENSSL_cleanse(precmp_var, (sizeof((precmp_var))));
  ((void)(0));
  (void)ncb_var;
  ((void)(0));
  (void)ncb_pre;
}

c_fn void ossl_curve448_point_destroy(struct curve448_point_s * point) {
  OPENSSL_cleanse(point, (sizeof(curve448_point_t)));
}

c_fn int ossl_x448(uint8_t * out_shared_key, const uint8_t * private_key, const uint8_t * peer_public_value) {
  return ossl_x448_int(out_shared_key, peer_public_value, private_key) == C448_SUCCESS;
}

c_fn void ossl_x448_public_from_private(uint8_t * out_public_value, const uint8_t * private_key) {
  ossl_x448_derive_public_key(out_public_value, private_key);
}

c_tu_end sourceTU

end OpenSSL.CryptoEcCurve448.Curve448
