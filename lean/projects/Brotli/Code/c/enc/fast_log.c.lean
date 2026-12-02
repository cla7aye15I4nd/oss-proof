import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.FastLog

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/enc/fast_log.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern double log2(double) __attribute__((nothrow));"
c_proto extern double log2(double __x);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "static inline uint16_t BrotliUnalignedRead16(const void *) __attribute__((always_inline));"
c_fn static inline uint16_t BrotliUnalignedRead16(const void * p) {
  uint16_t t;
  memcpy(&t, p, (sizeof(t)));
  return t;
}

c_pp "static inline uint32_t BrotliUnalignedRead32(const void *) __attribute__((always_inline));"
c_fn static inline uint32_t BrotliUnalignedRead32(const void * p) {
  uint32_t t;
  memcpy(&t, p, (sizeof(t)));
  return t;
}

c_pp "static inline uint64_t BrotliUnalignedRead64(const void *) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliUnalignedRead64(const void * p) {
  uint64_t t;
  memcpy(&t, p, (sizeof(t)));
  return t;
}

c_pp "static inline size_t BrotliUnalignedReadSizeT(const void *) __attribute__((always_inline));"
c_fn static inline size_t BrotliUnalignedReadSizeT(const void * p) {
  size_t t;
  memcpy(&t, p, (sizeof(t)));
  return t;
}

c_pp "static inline void BrotliUnalignedWrite64(void *, uint64_t) __attribute__((always_inline));"
c_fn static inline void BrotliUnalignedWrite64(void * p, uint64_t v) {
  memcpy(p, &v, (sizeof(v)));
}

c_pp "static inline void * BROTLI_UNALIGNED_LOAD_PTR(const void *) __attribute__((always_inline));"
c_fn static inline void * BROTLI_UNALIGNED_LOAD_PTR(const void * p) {
  void * v;
  memcpy(&v, p, (sizeof(void *)));
  return v;
}

c_pp "static inline void BROTLI_UNALIGNED_STORE_PTR(void *, const void *) __attribute__((always_inline));"
c_fn static inline void BROTLI_UNALIGNED_STORE_PTR(void * p, const void * v) {
  memcpy(p, &v, (sizeof(void *)));
}

c_pp "static inline void BrotliRBit(void) __attribute__((always_inline));"
c_fn static inline void BrotliRBit(void) {
}

c_pp "static inline double brotli_min_double(double, double) __attribute__((always_inline));"
c_fn static inline double brotli_min_double(double a, double b) {
  return a < b ? a : b;
}

c_pp "static inline double brotli_max_double(double, double) __attribute__((always_inline));"
c_fn static inline double brotli_max_double(double a, double b) {
  return a > b ? a : b;
}

c_pp "static inline float brotli_min_float(float, float) __attribute__((always_inline));"
c_fn static inline float brotli_min_float(float a, float b) {
  return a < b ? a : b;
}

c_pp "static inline float brotli_max_float(float, float) __attribute__((always_inline));"
c_fn static inline float brotli_max_float(float a, float b) {
  return a > b ? a : b;
}

c_pp "static inline int brotli_min_int(int, int) __attribute__((always_inline));"
c_fn static inline int brotli_min_int(int a, int b) {
  return a < b ? a : b;
}

c_pp "static inline int brotli_max_int(int, int) __attribute__((always_inline));"
c_fn static inline int brotli_max_int(int a, int b) {
  return a > b ? a : b;
}

c_pp "static inline size_t brotli_min_size_t(size_t, size_t) __attribute__((always_inline));"
c_fn static inline size_t brotli_min_size_t(size_t a, size_t b) {
  return a < b ? a : b;
}

c_pp "static inline size_t brotli_max_size_t(size_t, size_t) __attribute__((always_inline));"
c_fn static inline size_t brotli_max_size_t(size_t a, size_t b) {
  return a > b ? a : b;
}

c_pp "static inline uint32_t brotli_min_uint32_t(uint32_t, uint32_t) __attribute__((always_inline));"
c_fn static inline uint32_t brotli_min_uint32_t(uint32_t a, uint32_t b) {
  return a < b ? a : b;
}

c_pp "static inline uint32_t brotli_max_uint32_t(uint32_t, uint32_t) __attribute__((always_inline));"
c_fn static inline uint32_t brotli_max_uint32_t(uint32_t a, uint32_t b) {
  return a > b ? a : b;
}

c_pp "static inline uint8_t brotli_min_uint8_t(uint8_t, uint8_t) __attribute__((always_inline));"
c_fn static inline uint8_t brotli_min_uint8_t(uint8_t a, uint8_t b) {
  return a < b ? a : b;
}

c_pp "static inline uint8_t brotli_max_uint8_t(uint8_t, uint8_t) __attribute__((always_inline));"
c_fn static inline uint8_t brotli_max_uint8_t(uint8_t a, uint8_t b) {
  return a > b ? a : b;
}

c_pp "static inline int brotli_safe_add_int(int, int, int *) __attribute__((always_inline));"
c_fn static inline int brotli_safe_add_int(int a, int b, int * result) {
  if (b > 0 && a > 2147483647 - b)
    return 0;
  if (b < 0 && a < (-2147483647 - 1) - b)
    return 0;
  *result = a + b;
  return 1;
}

c_proto void * BrotliDefaultAllocFunc(void * opaque, size_t size);

c_proto void BrotliDefaultFreeFunc(void * opaque, void * address);

c_pp "static inline uint16_t BrotliRotateRight16(const uint16_t, size_t) __attribute__((always_inline));"
c_fn static inline uint16_t BrotliRotateRight16(const uint16_t value, size_t count) {
  count &= 15;
  return (value >> count) | (uint16_t)(value << ((0U - count) & 15));
}

c_pp "static inline uint32_t BrotliRotateRight32(const uint32_t, size_t) __attribute__((always_inline));"
c_fn static inline uint32_t BrotliRotateRight32(const uint32_t value, size_t count) {
  count &= 31;
  return (value >> count) | (uint32_t)(value << ((0U - count) & 31));
}

c_pp "static inline uint64_t BrotliRotateRight64(const uint64_t, size_t) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliRotateRight64(const uint64_t value, size_t count) {
  count &= 63;
  return (value >> count) | (uint64_t)(value << ((0U - count) & 63));
}

c_pp "static inline void BrotliSuppressUnusedFunctions(void) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void BrotliSuppressUnusedFunctions(void) {
  (void)(&BrotliSuppressUnusedFunctions);
  (void)(&BrotliUnalignedRead16);
  (void)(&BrotliUnalignedRead32);
  (void)(&BrotliUnalignedRead64);
  (void)(&BrotliUnalignedReadSizeT);
  (void)(&BrotliUnalignedWrite64);
  (void)(&BrotliUnalignedRead16);
  (void)(&BrotliUnalignedRead32);
  (void)(&BrotliUnalignedRead64);
  (void)(&BrotliUnalignedWrite64);
  (void)(&BROTLI_UNALIGNED_LOAD_PTR);
  (void)(&BROTLI_UNALIGNED_STORE_PTR);
  (void)(&BrotliRBit);
  (void)(&brotli_min_double);
  (void)(&brotli_max_double);
  (void)(&brotli_min_float);
  (void)(&brotli_max_float);
  (void)(&brotli_min_int);
  (void)(&brotli_max_int);
  (void)(&brotli_min_size_t);
  (void)(&brotli_max_size_t);
  (void)(&brotli_min_uint32_t);
  (void)(&brotli_max_uint32_t);
  (void)(&brotli_min_uint8_t);
  (void)(&brotli_max_uint8_t);
  (void)(&brotli_safe_add_int);
  (void)(&BrotliDefaultAllocFunc);
  (void)(&BrotliDefaultFreeFunc);
  (void)(&BrotliRotateRight16);
  (void)(&BrotliRotateRight32);
  (void)(&BrotliRotateRight64);
}

c_pp "static inline uint32_t Log2FloorNonZero(size_t) __attribute__((always_inline));"
c_fn static inline uint32_t Log2FloorNonZero(size_t n) {
  return (31U ^ (uint32_t)__builtin_clz((uint32_t)n));
}

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const double kBrotliLog2Table[256];
c_pp "#pragma GCC visibility pop"

c_pp "static inline double FastLog2(size_t) __attribute__((always_inline));"
c_fn static inline double FastLog2(size_t v) {
  if (v < 256) {
    return kBrotliLog2Table[v];
  }
  return log2((double)v);
}

c_global C2L_HIDDEN const double kBrotliLog2Table[256] = {
  __c_flt "0.0f", __c_flt "0.0f", __c_flt "1.0f", __c_flt "1.58496249f", __c_flt "2.0f", __c_flt "2.32192802f", __c_flt "2.58496261f", __c_flt "2.80735493f",
  __c_flt "3.0f", __c_flt "3.16992497f", __c_flt "3.32192802f", __c_flt "3.45943165f", __c_flt "3.58496261f", __c_flt "3.70043969f", __c_flt "3.80735493f", __c_flt "3.90689063f",
  __c_flt "4.0f", __c_flt "4.0874629f", __c_flt "4.16992521f", __c_flt "4.24792767f", __c_flt "4.32192802f", __c_flt "4.3923173f", __c_flt "4.45943165f", __c_flt "4.52356195f",
  __c_flt "4.58496237f", __c_flt "4.64385605f", __c_flt "4.70043993f", __c_flt "4.75488758f", __c_flt "4.80735493f", __c_flt "4.8579812f", __c_flt "4.90689039f", __c_flt "4.95419645f",
  __c_flt "5.0f", __c_flt "5.04439402f", __c_flt "5.0874629f", __c_flt "5.12928295f", __c_flt "5.16992521f", __c_flt "5.20945358f", __c_flt "5.24792767f", __c_flt "5.2854023f",
  __c_flt "5.32192802f", __c_flt "5.35755205f", __c_flt "5.3923173f", __c_flt "5.42626476f", __c_flt "5.45943165f", __c_flt "5.49185324f", __c_flt "5.52356195f", __c_flt "5.55458879f",
  __c_flt "5.58496237f", __c_flt "5.61470985f", __c_flt "5.64385605f", __c_flt "5.67242527f", __c_flt "5.70043993f", __c_flt "5.72792053f", __c_flt "5.75488758f", __c_flt "5.78135967f",
  __c_flt "5.80735493f", __c_flt "5.83289003f", __c_flt "5.8579812f", __c_flt "5.88264322f", __c_flt "5.90689039f", __c_flt "5.93073749f", __c_flt "5.95419645f", __c_flt "5.97728014f",
  __c_flt "6.0f", __c_flt "6.02236795f", __c_flt "6.04439402f", __c_flt "6.06608915f", __c_flt "6.0874629f", __c_flt "6.10852432f", __c_flt "6.12928295f", __c_flt "6.14974689f",
  __c_flt "6.16992521f", __c_flt "6.18982458f", __c_flt "6.20945358f", __c_flt "6.22881889f", __c_flt "6.24792766f", __c_flt "6.26678658f", __c_flt "6.2854023f", __c_flt "6.30378055f",
  __c_flt "6.32192802f", __c_flt "6.33984995f", __c_flt "6.35755205f", __c_flt "6.37503958f", __c_flt "6.3923173f", __c_flt "6.40939093f", __c_flt "6.42626476f", __c_flt "6.44294357f",
  __c_flt "6.45943164f", __c_flt "6.47573328f", __c_flt "6.49185324f", __c_flt "6.50779486f", __c_flt "6.52356195f", __c_flt "6.53915882f", __c_flt "6.55458879f", __c_flt "6.56985569f",
  __c_flt "6.58496237f", __c_flt "6.59991264f", __c_flt "6.61470985f", __c_flt "6.62935638f", __c_flt "6.64385605f", __c_flt "6.6582117f", __c_flt "6.67242527f", __c_flt "6.68650054f",
  __c_flt "6.70043993f", __c_flt "6.71424532f", __c_flt "6.72792053f", __c_flt "6.741467f", __c_flt "6.75488758f", __c_flt "6.76818419f", __c_flt "6.78135967f", __c_flt "6.79441595f",
  __c_flt "6.80735492f", __c_flt "6.82017899f", __c_flt "6.83289003f", __c_flt "6.84548998f", __c_flt "6.8579812f", __c_flt "6.87036467f", __c_flt "6.88264322f", __c_flt "6.89481783f",
  __c_flt "6.90689039f", __c_flt "6.9188633f", __c_flt "6.93073749f", __c_flt "6.94251442f", __c_flt "6.95419645f", __c_flt "6.96578407f", __c_flt "6.97728014f", __c_flt "6.98868465f",
  __c_flt "7.0f", __c_flt "7.01122713f", __c_flt "7.02236795f", __c_flt "7.03342295f", __c_flt "7.04439402f", __c_flt "7.05528259f", __c_flt "7.06608915f", __c_flt "7.0768156f",
  __c_flt "7.0874629f", __c_flt "7.098032f", __c_flt "7.10852432f", __c_flt "7.1189413f", __c_flt "7.12928295f", __c_flt "7.13955116f", __c_flt "7.14974689f", __c_flt "7.1598711f",
  __c_flt "7.16992521f", __c_flt "7.17990923f", __c_flt "7.18982458f", __c_flt "7.19967222f", __c_flt "7.20945358f", __c_flt "7.21916866f", __c_flt "7.22881889f", __c_flt "7.23840475f",
  __c_flt "7.24792766f", __c_flt "7.25738764f", __c_flt "7.26678658f", __c_flt "7.27612448f", __c_flt "7.2854023f", __c_flt "7.29462051f", __c_flt "7.30378055f", __c_flt "7.3128829f",
  __c_flt "7.32192802f", __c_flt "7.33091688f", __c_flt "7.33984995f", __c_flt "7.34872818f", __c_flt "7.35755205f", __c_flt "7.36632204f", __c_flt "7.37503958f", __c_flt "7.38370418f",
  __c_flt "7.3923173f", __c_flt "7.40087938f", __c_flt "7.40939093f", __c_flt "7.4178524f", __c_flt "7.42626476f", __c_flt "7.43462801f", __c_flt "7.44294357f", __c_flt "7.45121097f",
  __c_flt "7.45943164f", __c_flt "7.46760559f", __c_flt "7.47573328f", __c_flt "7.48381567f", __c_flt "7.49185324f", __c_flt "7.49984598f", __c_flt "7.50779486f", __c_flt "7.51569986f",
  __c_flt "7.52356195f", __c_flt "7.5313816f", __c_flt "7.53915882f", __c_flt "7.54689455f", __c_flt "7.55458879f", __c_flt "7.5622425f", __c_flt "7.56985569f", __c_flt "7.57742881f",
  __c_flt "7.58496237f", __c_flt "7.59245682f", __c_flt "7.59991264f", __c_flt "7.60733032f", __c_flt "7.61470985f", __c_flt "7.62205172f", __c_flt "7.62935638f", __c_flt "7.63662481f",
  __c_flt "7.64385605f", __c_flt "7.65105152f", __c_flt "7.6582117f", __c_flt "7.66533613f", __c_flt "7.67242527f", __c_flt "7.67948008f", __c_flt "7.68650054f", __c_flt "7.69348716f",
  __c_flt "7.70043993f", __c_flt "7.70735931f", __c_flt "7.71424532f", __c_flt "7.72109938f", __c_flt "7.72792053f", __c_flt "7.73470973f", __c_flt "7.741467f", __c_flt "7.74819278f",
  __c_flt "7.75488758f", __c_flt "7.76155138f", __c_flt "7.76818419f", __c_flt "7.77478694f", __c_flt "7.78135967f", __c_flt "7.78790236f", __c_flt "7.79441595f", __c_flt "7.80089998f",
  __c_flt "7.80735492f", __c_flt "7.81378126f", __c_flt "7.82017899f", __c_flt "7.82654857f", __c_flt "7.83289003f", __c_flt "7.83920383f", __c_flt "7.84548998f", __c_flt "7.85174894f",
  __c_flt "7.8579812f", __c_flt "7.86418628f", __c_flt "7.87036467f", __c_flt "7.87651682f", __c_flt "7.88264322f", __c_flt "7.8887434f", __c_flt "7.89481783f", __c_flt "7.90086699f",
  __c_flt "7.90689039f", __c_flt "7.91288948f", __c_flt "7.91886329f", __c_flt "7.92481231f", __c_flt "7.93073749f", __c_flt "7.93663787f", __c_flt "7.94251441f", __c_flt "7.94836711f",
  __c_flt "7.95419645f", __c_flt "7.96000194f", __c_flt "7.96578407f", __c_flt "7.97154379f", __c_flt "7.97728014f", __c_flt "7.9829936f", __c_flt "7.98868465f", __c_flt "7.99435329f"
};

c_tu_end sourceTU

end Brotli.FastLog
