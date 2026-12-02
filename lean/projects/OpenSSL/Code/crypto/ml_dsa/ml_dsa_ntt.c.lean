import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMlDsa.MlDsaNtt

open C99

c_tu_begin sourceTU "crypto/ml_dsa/ml_dsa_ntt.c"

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef int pthread_once_t;

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_fwd struct poly_st;

c_typedef struct poly_st POLY;

c_pp "__attribute__((unused))"
c_fn static inline uint32_t reduce_once(uint32_t x) {
  const uint32_t subtracted = x - 8380417;
  uint32_t mask = (0U - (subtracted >> 31));
  return (mask & x) | (~mask & subtracted);
}

c_pp "__attribute__((unused))"
c_fn static inline uint32_t mod_sub(uint32_t a, uint32_t b) {
  return reduce_once(8380417 + a - b);
}

c_struct poly_st {
  uint32_t coeff[256];
};

c_proto int ml_dsa_ntt_avx2_capable(void);

c_proto void ml_dsa_poly_ntt_avx2(uint32_t * p_coeff, const uint32_t * p_zetas);

c_proto void ml_dsa_poly_ntt_inverse_avx2(uint32_t * p_coeff);

c_proto void ml_dsa_poly_ntt_mult_avx2(const uint32_t * a, const uint32_t * b, uint32_t * out);

c_typedef void (*ml_dsa_poly_ntt_fn)(POLY *);

c_typedef void (*ml_dsa_poly_ntt_inverse_fn)(POLY *);

c_typedef void (*ml_dsa_poly_ntt_mult_fn)(const POLY *, const POLY *, POLY *);

c_proto void ossl_ml_dsa_poly_ntt_scalar(POLY * p);

c_proto static void poly_ntt_inverse_scalar(POLY * p);

c_proto static void poly_ntt_mult_scalar(const POLY * lhs, const POLY * rhs, POLY * out);

c_global static ml_dsa_poly_ntt_fn poly_ntt_impl = ossl_ml_dsa_poly_ntt_scalar;

c_global static ml_dsa_poly_ntt_inverse_fn poly_ntt_inverse_impl = poly_ntt_inverse_scalar;

c_global static ml_dsa_poly_ntt_mult_fn poly_ntt_mult_impl = poly_ntt_mult_scalar;

c_global static CRYPTO_ONCE ml_dsa_ntt_once = 0;

c_global static const uint32_t zetas_montgomery[256] = {
  4193792, 25847, 5771523, 7861508, 237124, 7602457, 7504169, 466468,
  1826347, 2353451, 8021166, 6288512, 3119733, 5495562, 3111497, 2680103,
  2725464, 1024112, 7300517, 3585928, 7830929, 7260833, 2619752, 6271868,
  6262231, 4520680, 6980856, 5102745, 1757237, 8360995, 4010497, 280005,
  2706023, 95776, 3077325, 3530437, 6718724, 4788269, 5842901, 3915439,
  4519302, 5336701, 3574422, 5512770, 3539968, 8079950, 2348700, 7841118,
  6681150, 6736599, 3505694, 4558682, 3507263, 6239768, 6779997, 3699596,
  811944, 531354, 954230, 3881043, 3900724, 5823537, 2071892, 5582638,
  4450022, 6851714, 4702672, 5339162, 6927966, 3475950, 2176455, 6795196,
  7122806, 1939314, 4296819, 7380215, 5190273, 5223087, 4747489, 126922,
  3412210, 7396998, 2147896, 2715295, 5412772, 4686924, 7969390, 5903370,
  7709315, 7151892, 8357436, 7072248, 7998430, 1349076, 1852771, 6949987,
  5037034, 264944, 508951, 3097992, 44288, 7280319, 904516, 3958618,
  4656075, 8371839, 1653064, 5130689, 2389356, 8169440, 759969, 7063561,
  189548, 4827145, 3159746, 6529015, 5971092, 8202977, 1315589, 1341330,
  1285669, 6795489, 7567685, 6940675, 5361315, 4499357, 4751448, 3839961,
  2091667, 3407706, 2316500, 3817976, 5037939, 2244091, 5933984, 4817955,
  266997, 2434439, 7144689, 3513181, 4860065, 4621053, 7183191, 5187039,
  900702, 1859098, 909542, 819034, 495491, 6767243, 8337157, 7857917,
  7725090, 5257975, 2031748, 3207046, 4823422, 7855319, 7611795, 4784579,
  342297, 286988, 5942594, 4108315, 3437287, 5038140, 1735879, 203044,
  2842341, 2691481, 5790267, 1265009, 4055324, 1247620, 2486353, 1595974,
  4613401, 1250494, 2635921, 4832145, 5386378, 1869119, 1903435, 7329447,
  7047359, 1237275, 5062207, 6950192, 7929317, 1312455, 3306115, 6417775,
  7100756, 1917081, 5834105, 7005614, 1500165, 777191, 2235880, 3406031,
  7838005, 5548557, 6709241, 6533464, 5796124, 4656147, 594136, 4603424,
  6366809, 2432395, 2454455, 8215696, 1957272, 3369112, 185531, 7173032,
  5196991, 162844, 1616392, 3014001, 810149, 1652634, 4686184, 6581310,
  5341501, 3523897, 3866901, 269760, 2213111, 7404533, 1717735, 472078,
  7953734, 1723600, 6577327, 1910376, 6712985, 7276084, 8119771, 4546524,
  5441381, 6144432, 7959518, 6094090, 183443, 7403526, 1612842, 4834730,
  7826001, 3919660, 8332111, 7018208, 3937738, 1400424, 7534263, 1976782
};

c_fn static uint32_t reduce_montgomery(uint64_t a) {
  uint64_t t = (uint32_t)a * (uint32_t)4236238847L;
  uint64_t b = a + t * 8380417;
  uint32_t c = b >> 32;
  return reduce_once(c);
}

c_fn static void poly_ntt_mult_scalar(const POLY * lhs, const POLY * rhs, POLY * out) {
  int i;
  for (i = 0; i < 256; i++)
    out->coeff[i] = reduce_montgomery((uint64_t)lhs->coeff[i] * (uint64_t)rhs->coeff[i]);
}

c_fn void ossl_ml_dsa_poly_ntt_scalar(POLY * p) {
  int i;
  int j;
  int k;
  int step;
  int offset = 256;
  for (step = 1; step < 256; step <<= 1) {
    k = 0;
    offset >>= 1;
    for (i = 0; i < step; i++) {
      const uint32_t z_step_root = zetas_montgomery[step + i];
      for (j = k; j < k + offset; j++) {
        uint32_t w_even = p->coeff[j];
        uint32_t t_odd = reduce_montgomery((uint64_t)z_step_root * (uint64_t)p->coeff[j + offset]);
        p->coeff[j] = reduce_once(w_even + t_odd);
        p->coeff[j + offset] = mod_sub(w_even, t_odd);
      }
      k += 2 * offset;
    }
  }
}

c_fn static void poly_ntt_inverse_scalar(POLY * p) {
  int i;
  int j;
  int k;
  int offset;
  int step = 256;
  static const uint32_t inverse_degree_montgomery = 41978;
  for (offset = 1; offset < 256; offset <<= 1) {
    step >>= 1;
    k = 0;
    for (i = 0; i < step; i++) {
      const uint32_t step_root = 8380417 - zetas_montgomery[step + (step - 1 - i)];
      for (j = k; j < k + offset; j++) {
        uint32_t even = p->coeff[j];
        uint32_t odd = p->coeff[j + offset];
        p->coeff[j] = reduce_once(odd + even);
        p->coeff[j + offset] = reduce_montgomery((uint64_t)step_root * (uint64_t)(8380417 + even - odd));
      }
      k += 2 * offset;
    }
  }
  for (i = 0; i < 256; i++)
    p->coeff[i] = reduce_montgomery((uint64_t)p->coeff[i] * (uint64_t)inverse_degree_montgomery);
}

c_fn static void poly_ntt_mult_avx2_wrapper(const POLY * lhs, const POLY * rhs, POLY * out) {
  ml_dsa_poly_ntt_mult_avx2(&lhs->coeff[0], &rhs->coeff[0], &out->coeff[0]);
}

c_fn static void poly_ntt_avx2_wrapper(POLY * p) {
  ml_dsa_poly_ntt_avx2(&p->coeff[0], zetas_montgomery);
}

c_fn static void poly_ntt_inverse_avx2_wrapper(POLY * p) {
  ml_dsa_poly_ntt_inverse_avx2(&p->coeff[0]);
}

c_fn static void ml_dsa_ntt_init(void) {
  if (ml_dsa_ntt_avx2_capable()) {
    poly_ntt_impl = poly_ntt_avx2_wrapper;
    poly_ntt_inverse_impl = poly_ntt_inverse_avx2_wrapper;
    poly_ntt_mult_impl = poly_ntt_mult_avx2_wrapper;
  }
}

c_fn void ossl_ml_dsa_poly_ntt_mult(const POLY * lhs, const POLY * rhs, POLY * out) {
  (void)CRYPTO_THREAD_run_once(&ml_dsa_ntt_once, ml_dsa_ntt_init);
  poly_ntt_mult_impl(lhs, rhs, out);
}

c_fn void ossl_ml_dsa_poly_ntt(POLY * p) {
  (void)CRYPTO_THREAD_run_once(&ml_dsa_ntt_once, ml_dsa_ntt_init);
  poly_ntt_impl(p);
}

c_fn void ossl_ml_dsa_poly_ntt_inverse(POLY * p) {
  (void)CRYPTO_THREAD_run_once(&ml_dsa_ntt_once, ml_dsa_ntt_init);
  poly_ntt_inverse_impl(p);
}

c_tu_end sourceTU

end OpenSSL.CryptoMlDsa.MlDsaNtt
