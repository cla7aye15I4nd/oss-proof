import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMlDsa.MlDsaMatrix

open C99

c_tu_begin sourceTU "crypto/ml_dsa/ml_dsa_matrix.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct poly_st;

c_typedef struct poly_st POLY;

c_fwd struct vector_st;

c_typedef struct vector_st VECTOR;

c_fwd struct matrix_st;

c_typedef struct matrix_st MATRIX;

c_proto void ossl_ml_dsa_poly_ntt_mult(const POLY * lhs, const POLY * rhs, POLY * out);

c_pp "__attribute__((unused))"
c_fn static inline uint32_t reduce_once(uint32_t x) {
  const uint32_t subtracted = x - 8380417;
  uint32_t mask = (0U - (subtracted >> 31));
  return (mask & x) | (~mask & subtracted);
}

c_struct poly_st {
  uint32_t coeff[256];
};

c_pp "__attribute__((unused))"
c_fn static inline void poly_add(const POLY * lhs, const POLY * rhs, POLY * out) {
  int i;
  for (i = 0; i < 256; i++)
    out->coeff[i] = reduce_once(lhs->coeff[i] + rhs->coeff[i]);
}

c_struct vector_st {
  POLY * poly;
  size_t num_poly;
};

c_pp "__attribute__((unused))"
c_fn static inline void vector_zero(VECTOR * va) {
  if (va->poly != ((void *)0))
    memset(va->poly, 0, va->num_poly * (sizeof((va->poly[0]))));
}

c_struct matrix_st {
  POLY * m_poly;
  size_t k;
  size_t l;
};

c_fn void ossl_ml_dsa_matrix_mult_vector(const MATRIX * a, const VECTOR * s, VECTOR * t) {
  size_t i;
  size_t j;
  POLY * poly = a->m_poly;
  POLY product;
  vector_zero(t);
  for (i = 0; i < a->k; i++) {
    for (j = 0; j < a->l; j++) {
      ossl_ml_dsa_poly_ntt_mult(poly++, &s->poly[j], &product);
      poly_add(&product, &t->poly[i], &t->poly[i]);
    }
  }
  OPENSSL_cleanse(&product, (sizeof((product))));
}

c_tu_end sourceTU

end OpenSSL.CryptoMlDsa.MlDsaMatrix
