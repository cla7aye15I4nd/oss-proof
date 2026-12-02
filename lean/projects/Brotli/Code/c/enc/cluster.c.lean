import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.Cluster

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/enc/cluster.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef void * (*brotli_alloc_func)(void *, size_t);

c_typedef void (*brotli_free_func)(void *, void *);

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

c_struct BrotliDistanceCodeLimit {
  uint32_t max_alphabet_size;
  uint32_t max_distance;
};

c_typedef struct BrotliDistanceCodeLimit BrotliDistanceCodeLimit;

c_pp "static inline BrotliDistanceCodeLimit BrotliCalculateDistanceCodeLimit(uint32_t, uint32_t, uint32_t) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline BrotliDistanceCodeLimit BrotliCalculateDistanceCodeLimit(uint32_t max_distance, uint32_t npostfix, uint32_t ndirect) {
  BrotliDistanceCodeLimit result;
  (void)(&BrotliCalculateDistanceCodeLimit);
  if (max_distance <= ndirect) {
    result.max_alphabet_size = max_distance + 16;
    result.max_distance = max_distance;
    return result;
  } else {
    uint32_t forbidden_distance = max_distance + 1;
    uint32_t offset = forbidden_distance - ndirect - 1;
    uint32_t ndistbits = 0;
    uint32_t tmp;
    uint32_t half;
    uint32_t group;
    uint32_t postfix = (1U << npostfix) - 1;
    uint32_t extra;
    uint32_t start;
    offset = (offset >> npostfix) + 4;
    tmp = offset / 2;
    while (tmp != 0) {
      ndistbits++;
      tmp = tmp >> 1;
    }
    ndistbits.-;
    half = (offset >> ndistbits) & 1;
    group = ((ndistbits - 1) << 1) | half;
    if (group == 0) {
      result.max_alphabet_size = ndirect + 16;
      result.max_distance = ndirect;
      return result;
    }
    group.-;
    ndistbits = (group >> 1) + 1;
    extra = (1U << ndistbits) - 1;
    start = (1U << (ndistbits + 1)) - 4;
    start += (group & 1) << ndistbits;
    result.max_alphabet_size = ((group << npostfix) | postfix) + ndirect + 16 + 1;
    result.max_distance = ((start + extra) << npostfix) + postfix + ndirect + 1;
    return result;
  }
}

c_pp "extern double log2(double) __attribute__((nothrow));"
c_proto extern double log2(double __x);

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

c_struct MemoryManager {
  brotli_alloc_func alloc_func;
  brotli_free_func free_func;
  void * opaque;
};

c_typedef struct MemoryManager MemoryManager;

c_proto void * C2L_HIDDEN BrotliAllocate(MemoryManager * m, size_t n);

c_proto void C2L_HIDDEN BrotliFree(MemoryManager * m, void * p);

c_global static const uint32_t kPreparedDictionaryMagic = 3736923616U;

c_global static const uint32_t kSharedDictionaryMagic = 3736923617U;

c_global static const uint32_t kManagedDictionaryMagic = 3736923618U;

c_global static const uint32_t kLeanPreparedDictionaryMagic = 3736923619U;

c_global static const uint64_t kPreparedDictionaryHashMul64Long = ((((uint64_t)(534993531U)) << 32) | 3545734099U);

c_struct BrotliDistanceParams {
  uint32_t distance_postfix_bits;
  uint32_t num_direct_distance_codes;
  uint32_t alphabet_size_max;
  uint32_t alphabet_size_limit;
  size_t max_distance;
};

c_typedef struct BrotliDistanceParams BrotliDistanceParams;

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const uint32_t kBrotliInsBase[24];
c_pp "#pragma GCC visibility pop"

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const uint32_t kBrotliInsExtra[24];
c_pp "#pragma GCC visibility pop"

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const uint32_t kBrotliCopyBase[24];
c_pp "#pragma GCC visibility pop"

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const uint32_t kBrotliCopyExtra[24];
c_pp "#pragma GCC visibility pop"

c_pp "static inline uint16_t GetInsertLengthCode(size_t) __attribute__((always_inline));"
c_fn static inline uint16_t GetInsertLengthCode(size_t insertlen) {
  if (insertlen < 6) {
    return (uint16_t)insertlen;
  } else
    if (insertlen < 130) {
      uint32_t nbits = Log2FloorNonZero(insertlen - 2) - 1U;
      return (uint16_t)((nbits << 1) + ((insertlen - 2) >> nbits) + 2);
    } else
      if (insertlen < 2114) {
        return (uint16_t)(Log2FloorNonZero(insertlen - 66) + 10);
      } else
        if (insertlen < 6210) {
          return 21U;
        } else
          if (insertlen < 22594) {
            return 22U;
          } else {
            return 23U;
          }
}

c_pp "static inline uint16_t GetCopyLengthCode(size_t) __attribute__((always_inline));"
c_fn static inline uint16_t GetCopyLengthCode(size_t copylen) {
  if (copylen < 10) {
    return (uint16_t)(copylen - 2);
  } else
    if (copylen < 134) {
      uint32_t nbits = Log2FloorNonZero(copylen - 6) - 1U;
      return (uint16_t)((nbits << 1) + ((copylen - 6) >> nbits) + 4);
    } else
      if (copylen < 2118) {
        return (uint16_t)(Log2FloorNonZero(copylen - 70) + 12);
      } else {
        return 23U;
      }
}

c_pp "static inline uint16_t CombineLengthCodes(uint16_t, uint16_t, int) __attribute__((always_inline));"
c_fn static inline uint16_t CombineLengthCodes(uint16_t inscode, uint16_t copycode, int use_last_distance) {
  uint16_t bits64 = (uint16_t)((copycode & 7U) | ((inscode & 7U) << 3U));
  if (use_last_distance && inscode < 8U && copycode < 16U) {
    return (copycode < 8U) ? bits64 : (bits64 | 64U);
  } else {
    uint32_t offset = 2U * ((copycode >> 3U) + 3U * (inscode >> 3U));
    offset = (offset << 5U) + 64U + ((5377344U >> offset) & 192U);
    return (uint16_t)(offset | bits64);
  }
}

c_pp "static inline void PrefixEncodeCopyDistance(size_t, size_t, size_t, uint16_t *, uint32_t *) __attribute__((always_inline));"
c_fn static inline void PrefixEncodeCopyDistance(size_t distance_code, size_t num_direct_codes, size_t postfix_bits, uint16_t * code, uint32_t * extra_bits) {
  if (distance_code < 16 + num_direct_codes) {
    *code = (uint16_t)distance_code;
    *extra_bits = 0;
    return;
  } else {
    size_t dist = ((size_t)1 << (postfix_bits + 2U)) + (distance_code - 16 - num_direct_codes);
    size_t bucket = Log2FloorNonZero(dist) - 1;
    size_t postfix_mask = (1U << postfix_bits) - 1;
    size_t postfix = dist & postfix_mask;
    size_t prefix = (dist >> bucket) & 1;
    size_t offset = (2 + prefix) << bucket;
    size_t nbits = bucket - postfix_bits;
    *code = (uint16_t)((nbits << 10) | (16 + num_direct_codes + ((2 * (nbits - 1) + prefix) << postfix_bits) + postfix));
    *extra_bits = (uint32_t)((dist - offset) >> postfix_bits);
  }
}

c_pp "static inline void GetLengthCode(size_t, size_t, int, uint16_t *) __attribute__((always_inline));"
c_fn static inline void GetLengthCode(size_t insertlen, size_t copylen, int use_last_distance, uint16_t * code) {
  uint16_t inscode = GetInsertLengthCode(insertlen);
  uint16_t copycode = GetCopyLengthCode(copylen);
  *code = CombineLengthCodes(inscode, copycode, use_last_distance);
}

c_pp "static inline uint32_t GetInsertBase(uint16_t) __attribute__((always_inline));"
c_fn static inline uint32_t GetInsertBase(uint16_t inscode) {
  return kBrotliInsBase[inscode];
}

c_pp "static inline uint32_t GetInsertExtra(uint16_t) __attribute__((always_inline));"
c_fn static inline uint32_t GetInsertExtra(uint16_t inscode) {
  return kBrotliInsExtra[inscode];
}

c_pp "static inline uint32_t GetCopyBase(uint16_t) __attribute__((always_inline));"
c_fn static inline uint32_t GetCopyBase(uint16_t copycode) {
  return kBrotliCopyBase[copycode];
}

c_pp "static inline uint32_t GetCopyExtra(uint16_t) __attribute__((always_inline));"
c_fn static inline uint32_t GetCopyExtra(uint16_t copycode) {
  return kBrotliCopyExtra[copycode];
}

c_struct Command {
  uint32_t insert_len_;
  uint32_t copy_len_;
  uint32_t dist_extra_;
  uint16_t cmd_prefix_;
  uint16_t dist_prefix_;
};

c_typedef struct Command Command;

c_pp "static inline void InitCommand(Command *, const BrotliDistanceParams *, size_t, size_t, int, size_t) __attribute__((always_inline));"
c_fn static inline void InitCommand(Command * self, const BrotliDistanceParams * dist, size_t insertlen, size_t copylen, int copylen_code_delta, size_t distance_code) {
  uint32_t delta = (uint8_t)((int8_t)copylen_code_delta);
  self->insert_len_ = (uint32_t)insertlen;
  self->copy_len_ = (uint32_t)(copylen | (delta << 25));
  PrefixEncodeCopyDistance(distance_code, dist->num_direct_distance_codes, dist->distance_postfix_bits, &self->dist_prefix_, &self->dist_extra_);
  GetLengthCode(insertlen, (size_t)((int)copylen + copylen_code_delta), (!!((self->dist_prefix_ & 1023) == 0) ? 1 : 0), &self->cmd_prefix_);
}

c_pp "static inline void InitInsertCommand(Command *, size_t) __attribute__((always_inline));"
c_fn static inline void InitInsertCommand(Command * self, size_t insertlen) {
  self->insert_len_ = (uint32_t)insertlen;
  self->copy_len_ = 4 << 25;
  self->dist_extra_ = 0;
  self->dist_prefix_ = 16;
  GetLengthCode(insertlen, 4, 0, &self->cmd_prefix_);
}

c_pp "static inline uint32_t CommandRestoreDistanceCode(const Command *, const BrotliDistanceParams *) __attribute__((always_inline));"
c_fn static inline uint32_t CommandRestoreDistanceCode(const Command * self, const BrotliDistanceParams * dist) {
  if ((self->dist_prefix_ & 1023U) < 16 + dist->num_direct_distance_codes) {
    return self->dist_prefix_ & 1023U;
  } else {
    uint32_t dcode = self->dist_prefix_ & 1023U;
    uint32_t nbits = self->dist_prefix_ >> 10;
    uint32_t extra = self->dist_extra_;
    uint32_t postfix_mask = (1U << dist->distance_postfix_bits) - 1U;
    uint32_t hcode = (dcode - dist->num_direct_distance_codes - 16) >> dist->distance_postfix_bits;
    uint32_t lcode = (dcode - dist->num_direct_distance_codes - 16) & postfix_mask;
    uint32_t offset = ((2U + (hcode & 1U)) << nbits) - 4U;
    return ((offset + extra) << dist->distance_postfix_bits) + lcode + dist->num_direct_distance_codes + 16;
  }
}

c_pp "static inline uint32_t CommandDistanceContext(const Command *) __attribute__((always_inline));"
c_fn static inline uint32_t CommandDistanceContext(const Command * self) {
  uint32_t r = self->cmd_prefix_ >> 6;
  uint32_t c = self->cmd_prefix_ & 7;
  if ((r == 0 || r == 2 || r == 4 || r == 7) && (c <= 2)) {
    return c;
  }
  return 3;
}

c_pp "static inline uint32_t CommandCopyLen(const Command *) __attribute__((always_inline));"
c_fn static inline uint32_t CommandCopyLen(const Command * self) {
  return self->copy_len_ & 33554431;
}

c_pp "static inline uint32_t CommandCopyLenCode(const Command *) __attribute__((always_inline));"
c_fn static inline uint32_t CommandCopyLenCode(const Command * self) {
  uint32_t modifier = self->copy_len_ >> 25;
  int32_t delta = (int8_t)((uint8_t)(modifier | ((modifier & 64) << 1)));
  return (uint32_t)((int32_t)(self->copy_len_ & 33554431) + delta);
}

c_struct HistogramLiteral {
  uint32_t data_[256];
  size_t total_count_;
  double bit_cost_;
};

c_typedef struct HistogramLiteral HistogramLiteral;

c_pp "static inline void HistogramClearLiteral(HistogramLiteral *) __attribute__((always_inline));"
c_fn static inline void HistogramClearLiteral(HistogramLiteral * self) {
  memset(self->data_, 0, (sizeof((self->data_))));
  self->total_count_ = 0;
  self->bit_cost_ = (__builtin_huge_val());
}

c_pp "static inline void ClearHistogramsLiteral(HistogramLiteral *, size_t) __attribute__((always_inline));"
c_fn static inline void ClearHistogramsLiteral(HistogramLiteral * array, size_t length) {
  size_t i;
  for (i = 0; i < length; ++i)
    HistogramClearLiteral(array + i);
}

c_pp "static inline void HistogramAddLiteral(HistogramLiteral *, size_t) __attribute__((always_inline));"
c_fn static inline void HistogramAddLiteral(HistogramLiteral * self, size_t val) {
  ++self->data_[val];
  ++self->total_count_;
}

c_pp "static inline void HistogramAddVectorLiteral(HistogramLiteral *, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void HistogramAddVectorLiteral(HistogramLiteral * self, const uint8_t * p, size_t n) {
  self->total_count_ += n;
  n += 1;
  while (.-n)
    ++self->data_[*p++];
}

c_pp "static inline void HistogramAddHistogramLiteral(HistogramLiteral *, const HistogramLiteral *) __attribute__((always_inline));"
c_fn static inline void HistogramAddHistogramLiteral(HistogramLiteral * self, const HistogramLiteral * v) {
  size_t i;
  self->total_count_ += v->total_count_;
  for (i = 0; i < 256; ++i) {
    self->data_[i] += v->data_[i];
  }
}

c_pp "static inline size_t HistogramDataSizeLiteral(void) __attribute__((always_inline));"
c_fn static inline size_t HistogramDataSizeLiteral(void) {
  return 256;
}

c_struct HistogramCommand {
  uint32_t data_[704];
  size_t total_count_;
  double bit_cost_;
};

c_typedef struct HistogramCommand HistogramCommand;

c_pp "static inline void HistogramClearCommand(HistogramCommand *) __attribute__((always_inline));"
c_fn static inline void HistogramClearCommand(HistogramCommand * self) {
  memset(self->data_, 0, (sizeof((self->data_))));
  self->total_count_ = 0;
  self->bit_cost_ = (__builtin_huge_val());
}

c_pp "static inline void ClearHistogramsCommand(HistogramCommand *, size_t) __attribute__((always_inline));"
c_fn static inline void ClearHistogramsCommand(HistogramCommand * array, size_t length) {
  size_t i;
  for (i = 0; i < length; ++i)
    HistogramClearCommand(array + i);
}

c_pp "static inline void HistogramAddCommand(HistogramCommand *, size_t) __attribute__((always_inline));"
c_fn static inline void HistogramAddCommand(HistogramCommand * self, size_t val) {
  ++self->data_[val];
  ++self->total_count_;
}

c_pp "static inline void HistogramAddVectorCommand(HistogramCommand *, const uint16_t *, size_t) __attribute__((always_inline));"
c_fn static inline void HistogramAddVectorCommand(HistogramCommand * self, const uint16_t * p, size_t n) {
  self->total_count_ += n;
  n += 1;
  while (.-n)
    ++self->data_[*p++];
}

c_pp "static inline void HistogramAddHistogramCommand(HistogramCommand *, const HistogramCommand *) __attribute__((always_inline));"
c_fn static inline void HistogramAddHistogramCommand(HistogramCommand * self, const HistogramCommand * v) {
  size_t i;
  self->total_count_ += v->total_count_;
  for (i = 0; i < 704; ++i) {
    self->data_[i] += v->data_[i];
  }
}

c_pp "static inline size_t HistogramDataSizeCommand(void) __attribute__((always_inline));"
c_fn static inline size_t HistogramDataSizeCommand(void) {
  return 704;
}

c_struct HistogramDistance {
  uint32_t data_[544];
  size_t total_count_;
  double bit_cost_;
};

c_typedef struct HistogramDistance HistogramDistance;

c_pp "static inline void HistogramClearDistance(HistogramDistance *) __attribute__((always_inline));"
c_fn static inline void HistogramClearDistance(HistogramDistance * self) {
  memset(self->data_, 0, (sizeof((self->data_))));
  self->total_count_ = 0;
  self->bit_cost_ = (__builtin_huge_val());
}

c_pp "static inline void ClearHistogramsDistance(HistogramDistance *, size_t) __attribute__((always_inline));"
c_fn static inline void ClearHistogramsDistance(HistogramDistance * array, size_t length) {
  size_t i;
  for (i = 0; i < length; ++i)
    HistogramClearDistance(array + i);
}

c_pp "static inline void HistogramAddDistance(HistogramDistance *, size_t) __attribute__((always_inline));"
c_fn static inline void HistogramAddDistance(HistogramDistance * self, size_t val) {
  ++self->data_[val];
  ++self->total_count_;
}

c_pp "static inline void HistogramAddVectorDistance(HistogramDistance *, const uint16_t *, size_t) __attribute__((always_inline));"
c_fn static inline void HistogramAddVectorDistance(HistogramDistance * self, const uint16_t * p, size_t n) {
  self->total_count_ += n;
  n += 1;
  while (.-n)
    ++self->data_[*p++];
}

c_pp "static inline void HistogramAddHistogramDistance(HistogramDistance *, const HistogramDistance *) __attribute__((always_inline));"
c_fn static inline void HistogramAddHistogramDistance(HistogramDistance * self, const HistogramDistance * v) {
  size_t i;
  self->total_count_ += v->total_count_;
  for (i = 0; i < 544; ++i) {
    self->data_[i] += v->data_[i];
  }
}

c_pp "static inline size_t HistogramDataSizeDistance(void) __attribute__((always_inline));"
c_fn static inline size_t HistogramDataSizeDistance(void) {
  return 544;
}

c_struct HistogramPair {
  uint32_t idx1;
  uint32_t idx2;
  double cost_combo;
  double cost_diff;
};

c_typedef struct HistogramPair HistogramPair;

c_proto void C2L_HIDDEN BrotliCompareAndPushToQueueLiteral(const HistogramLiteral * out, HistogramLiteral * tmp, const uint32_t * cluster_size, uint32_t idx1, uint32_t idx2, size_t max_num_pairs, HistogramPair * pairs, size_t * num_pairs);

c_proto size_t C2L_HIDDEN BrotliHistogramCombineLiteral(HistogramLiteral * out, HistogramLiteral * tmp, uint32_t * cluster_size, uint32_t * symbols, uint32_t * clusters, HistogramPair * pairs, size_t num_clusters, size_t symbols_size, size_t max_clusters, size_t max_num_pairs);

c_proto double C2L_HIDDEN BrotliHistogramBitCostDistanceLiteral(const HistogramLiteral * histogram, const HistogramLiteral * candidate, HistogramLiteral * tmp);

c_proto void C2L_HIDDEN BrotliHistogramRemapLiteral(const HistogramLiteral * in, size_t in_size, const uint32_t * clusters, size_t num_clusters, HistogramLiteral * out, HistogramLiteral * tmp, uint32_t * symbols);

c_proto size_t C2L_HIDDEN BrotliHistogramReindexLiteral(MemoryManager * m, HistogramLiteral * out, uint32_t * symbols, size_t length);

c_proto void C2L_HIDDEN BrotliClusterHistogramsLiteral(MemoryManager * m, const HistogramLiteral * in, const size_t in_size, size_t max_histograms, HistogramLiteral * out, size_t * out_size, uint32_t * histogram_symbols);

c_proto void C2L_HIDDEN BrotliCompareAndPushToQueueCommand(const HistogramCommand * out, HistogramCommand * tmp, const uint32_t * cluster_size, uint32_t idx1, uint32_t idx2, size_t max_num_pairs, HistogramPair * pairs, size_t * num_pairs);

c_proto size_t C2L_HIDDEN BrotliHistogramCombineCommand(HistogramCommand * out, HistogramCommand * tmp, uint32_t * cluster_size, uint32_t * symbols, uint32_t * clusters, HistogramPair * pairs, size_t num_clusters, size_t symbols_size, size_t max_clusters, size_t max_num_pairs);

c_proto double C2L_HIDDEN BrotliHistogramBitCostDistanceCommand(const HistogramCommand * histogram, const HistogramCommand * candidate, HistogramCommand * tmp);

c_proto void C2L_HIDDEN BrotliHistogramRemapCommand(const HistogramCommand * in, size_t in_size, const uint32_t * clusters, size_t num_clusters, HistogramCommand * out, HistogramCommand * tmp, uint32_t * symbols);

c_proto size_t C2L_HIDDEN BrotliHistogramReindexCommand(MemoryManager * m, HistogramCommand * out, uint32_t * symbols, size_t length);

c_proto void C2L_HIDDEN BrotliClusterHistogramsCommand(MemoryManager * m, const HistogramCommand * in, const size_t in_size, size_t max_histograms, HistogramCommand * out, size_t * out_size, uint32_t * histogram_symbols);

c_proto void C2L_HIDDEN BrotliCompareAndPushToQueueDistance(const HistogramDistance * out, HistogramDistance * tmp, const uint32_t * cluster_size, uint32_t idx1, uint32_t idx2, size_t max_num_pairs, HistogramPair * pairs, size_t * num_pairs);

c_proto size_t C2L_HIDDEN BrotliHistogramCombineDistance(HistogramDistance * out, HistogramDistance * tmp, uint32_t * cluster_size, uint32_t * symbols, uint32_t * clusters, HistogramPair * pairs, size_t num_clusters, size_t symbols_size, size_t max_clusters, size_t max_num_pairs);

c_proto double C2L_HIDDEN BrotliHistogramBitCostDistanceDistance(const HistogramDistance * histogram, const HistogramDistance * candidate, HistogramDistance * tmp);

c_proto void C2L_HIDDEN BrotliHistogramRemapDistance(const HistogramDistance * in, size_t in_size, const uint32_t * clusters, size_t num_clusters, HistogramDistance * out, HistogramDistance * tmp, uint32_t * symbols);

c_proto size_t C2L_HIDDEN BrotliHistogramReindexDistance(MemoryManager * m, HistogramDistance * out, uint32_t * symbols, size_t length);

c_proto void C2L_HIDDEN BrotliClusterHistogramsDistance(MemoryManager * m, const HistogramDistance * in, const size_t in_size, size_t max_histograms, HistogramDistance * out, size_t * out_size, uint32_t * histogram_symbols);

c_proto double C2L_HIDDEN BrotliPopulationCostLiteral(const HistogramLiteral * histogram);

c_proto double C2L_HIDDEN BrotliPopulationCostCommand(const HistogramCommand * histogram);

c_proto double C2L_HIDDEN BrotliPopulationCostDistance(const HistogramDistance * histogram);

c_pp "static inline int HistogramPairIsLess(const HistogramPair *, const HistogramPair *) __attribute__((always_inline));"
c_fn static inline int HistogramPairIsLess(const HistogramPair * p1, const HistogramPair * p2) {
  if (p1->cost_diff != p2->cost_diff) {
    return (!!(p1->cost_diff > p2->cost_diff) ? 1 : 0);
  }
  return (!!((p1->idx2 - p1->idx1) > (p2->idx2 - p2->idx1)) ? 1 : 0);
}

c_pp "static inline double ClusterCostDiff(size_t, size_t) __attribute__((always_inline));"
c_fn static inline double ClusterCostDiff(size_t size_a, size_t size_b) {
  size_t size_c = size_a + size_b;
  return (double)size_a * FastLog2(size_a) + (double)size_b * FastLog2(size_b) - (double)size_c * FastLog2(size_c);
}

c_fn void C2L_HIDDEN BrotliCompareAndPushToQueueLiteral(const HistogramLiteral * out, HistogramLiteral * tmp, const uint32_t * cluster_size, uint32_t idx1, uint32_t idx2, size_t max_num_pairs, HistogramPair * pairs, size_t * num_pairs) {
  int is_good_pair = 0;
  HistogramPair p;
  p.idx1 = p.idx2 = 0;
  p.cost_diff = p.cost_combo = 0;
  if (idx1 == idx2) {
    return;
  }
  if (idx2 < idx1) {
    uint32_t t = idx2;
    idx2 = idx1;
    idx1 = t;
  }
  p.idx1 = idx1;
  p.idx2 = idx2;
  p.cost_diff = __c_flt "0.5" * ClusterCostDiff(cluster_size[idx1], cluster_size[idx2]);
  p.cost_diff -= out[idx1].bit_cost_;
  p.cost_diff -= out[idx2].bit_cost_;
  if (out[idx1].total_count_ == 0) {
    p.cost_combo = out[idx2].bit_cost_;
    is_good_pair = 1;
  } else
    if (out[idx2].total_count_ == 0) {
      p.cost_combo = out[idx1].bit_cost_;
      is_good_pair = 1;
    } else {
      double threshold = *num_pairs == 0 ? __c_flt "9.9999999999999997E+98" : (brotli_max_double((__c_flt "0.0"), (pairs[0].cost_diff)));
      double cost_combo;
      *tmp = out[idx1];
      HistogramAddHistogramLiteral(tmp, &out[idx2]);
      cost_combo = BrotliPopulationCostLiteral(tmp);
      if (cost_combo < threshold - p.cost_diff) {
        p.cost_combo = cost_combo;
        is_good_pair = 1;
      }
    }
  if (is_good_pair) {
    p.cost_diff += p.cost_combo;
    if (*num_pairs > 0 && HistogramPairIsLess(&pairs[0], &p)) {
      if (*num_pairs < max_num_pairs) {
        pairs[*num_pairs] = pairs[0];
        ++(*num_pairs);
      }
      pairs[0] = p;
    } else
      if (*num_pairs < max_num_pairs) {
        pairs[*num_pairs] = p;
        ++(*num_pairs);
      }
  }
}

c_fn size_t C2L_HIDDEN BrotliHistogramCombineLiteral(HistogramLiteral * out, HistogramLiteral * tmp, uint32_t * cluster_size, uint32_t * symbols, uint32_t * clusters, HistogramPair * pairs, size_t num_clusters, size_t symbols_size, size_t max_clusters, size_t max_num_pairs) {
  double cost_diff_threshold = __c_flt "0.0";
  size_t min_cluster_size = 1;
  size_t num_pairs = 0;
  {
    size_t idx1;
    for (idx1 = 0; idx1 < num_clusters; ++idx1) {
      size_t idx2;
      for (idx2 = idx1 + 1; idx2 < num_clusters; ++idx2) {
        BrotliCompareAndPushToQueueLiteral(out, tmp, cluster_size, clusters[idx1], clusters[idx2], max_num_pairs, &pairs[0], &num_pairs);
      }
    }
  }
  while (num_clusters > min_cluster_size) {
    uint32_t best_idx1;
    uint32_t best_idx2;
    size_t i;
    if (pairs[0].cost_diff >= cost_diff_threshold) {
      cost_diff_threshold = __c_flt "9.9999999999999997E+98";
      min_cluster_size = max_clusters;
      continue;
    }
    best_idx1 = pairs[0].idx1;
    best_idx2 = pairs[0].idx2;
    HistogramAddHistogramLiteral(&out[best_idx1], &out[best_idx2]);
    out[best_idx1].bit_cost_ = pairs[0].cost_combo;
    cluster_size[best_idx1] += cluster_size[best_idx2];
    for (i = 0; i < symbols_size; ++i) {
      if (symbols[i] == best_idx2) {
        symbols[i] = best_idx1;
      }
    }
    for (i = 0; i < num_clusters; ++i) {
      if (clusters[i] == best_idx2) {
        memmove(&clusters[i], &clusters[i + 1], (num_clusters - i - 1) * (sizeof((clusters[0]))));
        break;
      }
    }
    .-num_clusters;
    {
      size_t copy_to_idx = 0;
      for (i = 0; i < num_pairs; ++i) {
        HistogramPair * p = &pairs[i];
        if (p->idx1 == best_idx1 || p->idx2 == best_idx1 || p->idx1 == best_idx2 || p->idx2 == best_idx2) {
          continue;
        }
        if (HistogramPairIsLess(&pairs[0], p)) {
          HistogramPair front = pairs[0];
          pairs[0] = *p;
          pairs[copy_to_idx] = front;
        } else {
          pairs[copy_to_idx] = *p;
        }
        ++copy_to_idx;
      }
      num_pairs = copy_to_idx;
    }
    for (i = 0; i < num_clusters; ++i) {
      BrotliCompareAndPushToQueueLiteral(out, tmp, cluster_size, best_idx1, clusters[i], max_num_pairs, &pairs[0], &num_pairs);
    }
  }
  return num_clusters;
}

c_fn double C2L_HIDDEN BrotliHistogramBitCostDistanceLiteral(const HistogramLiteral * histogram, const HistogramLiteral * candidate, HistogramLiteral * tmp) {
  if (histogram->total_count_ == 0) {
    return __c_flt "0.0";
  } else {
    *tmp = *histogram;
    HistogramAddHistogramLiteral(tmp, candidate);
    return BrotliPopulationCostLiteral(tmp) - candidate->bit_cost_;
  }
}

c_fn void C2L_HIDDEN BrotliHistogramRemapLiteral(const HistogramLiteral * in, size_t in_size, const uint32_t * clusters, size_t num_clusters, HistogramLiteral * out, HistogramLiteral * tmp, uint32_t * symbols) {
  size_t i;
  for (i = 0; i < in_size; ++i) {
    uint32_t best_out = i == 0 ? symbols[0] : symbols[i - 1];
    double best_bits = BrotliHistogramBitCostDistanceLiteral(&in[i], &out[best_out], tmp);
    size_t j;
    for (j = 0; j < num_clusters; ++j) {
      const double cur_bits = BrotliHistogramBitCostDistanceLiteral(&in[i], &out[clusters[j]], tmp);
      if (cur_bits < best_bits) {
        best_bits = cur_bits;
        best_out = clusters[j];
      }
    }
    symbols[i] = best_out;
  }
  for (i = 0; i < num_clusters; ++i) {
    HistogramClearLiteral(&out[clusters[i]]);
  }
  for (i = 0; i < in_size; ++i) {
    HistogramAddHistogramLiteral(&out[symbols[i]], &in[i]);
  }
}

c_fn size_t C2L_HIDDEN BrotliHistogramReindexLiteral(MemoryManager * m, HistogramLiteral * out, uint32_t * symbols, size_t length) {
  static const uint32_t kInvalidIndex = (~((uint32_t)0));
  uint32_t * new_index = ((length) > 0 ? ((uint32_t *)BrotliAllocate((m), (length) * (sizeof(uint32_t)))) : ((void *)0));
  uint32_t next_index;
  HistogramLiteral * tmp;
  size_t i;
  if ((!!0) || (!!0))
    return 0;
  for (i = 0; i < length; ++i) {
    new_index[i] = kInvalidIndex;
  }
  next_index = 0;
  for (i = 0; i < length; ++i) {
    if (new_index[symbols[i]] == kInvalidIndex) {
      new_index[symbols[i]] = next_index;
      ++next_index;
    }
  }
  tmp = ((next_index) > 0 ? ((HistogramLiteral *)BrotliAllocate((m), (next_index) * (sizeof(HistogramLiteral)))) : ((void *)0));
  if ((!!0) || (!!0))
    return 0;
  next_index = 0;
  for (i = 0; i < length; ++i) {
    if (new_index[symbols[i]] == next_index) {
      tmp[next_index] = out[symbols[i]];
      ++next_index;
    }
    symbols[i] = new_index[symbols[i]];
  }
  {
    BrotliFree((m), (new_index));
    new_index = ((void *)0);
  }
  ;
  for (i = 0; i < next_index; ++i) {
    out[i] = tmp[i];
  }
  {
    BrotliFree((m), (tmp));
    tmp = ((void *)0);
  }
  ;
  return next_index;
}

c_fn void C2L_HIDDEN BrotliClusterHistogramsLiteral(MemoryManager * m, const HistogramLiteral * in, const size_t in_size, size_t max_histograms, HistogramLiteral * out, size_t * out_size, uint32_t * histogram_symbols) {
  uint32_t * cluster_size = ((in_size) > 0 ? ((uint32_t *)BrotliAllocate((m), (in_size) * (sizeof(uint32_t)))) : ((void *)0));
  uint32_t * clusters = ((in_size) > 0 ? ((uint32_t *)BrotliAllocate((m), (in_size) * (sizeof(uint32_t)))) : ((void *)0));
  size_t num_clusters = 0;
  const size_t max_input_histograms = 64;
  size_t pairs_capacity = max_input_histograms * max_input_histograms / 2;
  HistogramPair * pairs = ((pairs_capacity + 1) > 0 ? ((HistogramPair *)BrotliAllocate((m), (pairs_capacity + 1) * (sizeof(HistogramPair)))) : ((void *)0));
  HistogramLiteral * tmp = ((1) > 0 ? ((HistogramLiteral *)BrotliAllocate((m), (1) * (sizeof(HistogramLiteral)))) : ((void *)0));
  size_t i;
  if ((!!0) || (!!0) || (!!0) || (!!0) || (!!0)) {
    return;
  }
  for (i = 0; i < in_size; ++i) {
    cluster_size[i] = 1;
  }
  for (i = 0; i < in_size; ++i) {
    out[i] = in[i];
    out[i].bit_cost_ = BrotliPopulationCostLiteral(&in[i]);
    histogram_symbols[i] = (uint32_t)i;
  }
  for (i = 0; i < in_size; i += max_input_histograms) {
    size_t num_to_combine = (brotli_min_size_t((in_size - i), (max_input_histograms)));
    size_t num_new_clusters;
    size_t j;
    for (j = 0; j < num_to_combine; ++j) {
      clusters[num_clusters + j] = (uint32_t)(i + j);
    }
    num_new_clusters = BrotliHistogramCombineLiteral(out, tmp, cluster_size, &histogram_symbols[i], &clusters[num_clusters], pairs, num_to_combine, num_to_combine, max_histograms, pairs_capacity);
    num_clusters += num_new_clusters;
  }
  {
    size_t max_num_pairs = (brotli_min_size_t((64 * num_clusters), ((num_clusters / 2) * num_clusters)));
    {
      if (pairs_capacity < (max_num_pairs + 1)) {
        size_t _new_size = (pairs_capacity == 0) ? (max_num_pairs + 1) : pairs_capacity;
        HistogramPair * new_array;
        while (_new_size < (max_num_pairs + 1))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((HistogramPair *)BrotliAllocate(((m)), (_new_size) * (sizeof(HistogramPair)))) : ((void *)0));
        if (!(!!0) && !(!!0) && pairs_capacity != 0)
          memcpy(new_array, pairs, pairs_capacity * (sizeof(HistogramPair)));
        {
          BrotliFree(((m)), (pairs));
          pairs = ((void *)0);
        }
        ;
        pairs = new_array;
        pairs_capacity = _new_size;
      }
    }
    ;
    if ((!!0))
      return;
    num_clusters = BrotliHistogramCombineLiteral(out, tmp, cluster_size, histogram_symbols, clusters, pairs, num_clusters, in_size, max_histograms, max_num_pairs);
  }
  {
    BrotliFree((m), (pairs));
    pairs = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (cluster_size));
    cluster_size = ((void *)0);
  }
  ;
  BrotliHistogramRemapLiteral(in, in_size, clusters, num_clusters, out, tmp, histogram_symbols);
  {
    BrotliFree((m), (tmp));
    tmp = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (clusters));
    clusters = ((void *)0);
  }
  ;
  *out_size = BrotliHistogramReindexLiteral(m, out, histogram_symbols, in_size);
  if ((!!0))
    return;
}

c_fn void C2L_HIDDEN BrotliCompareAndPushToQueueCommand(const HistogramCommand * out, HistogramCommand * tmp, const uint32_t * cluster_size, uint32_t idx1, uint32_t idx2, size_t max_num_pairs, HistogramPair * pairs, size_t * num_pairs) {
  int is_good_pair = 0;
  HistogramPair p;
  p.idx1 = p.idx2 = 0;
  p.cost_diff = p.cost_combo = 0;
  if (idx1 == idx2) {
    return;
  }
  if (idx2 < idx1) {
    uint32_t t = idx2;
    idx2 = idx1;
    idx1 = t;
  }
  p.idx1 = idx1;
  p.idx2 = idx2;
  p.cost_diff = __c_flt "0.5" * ClusterCostDiff(cluster_size[idx1], cluster_size[idx2]);
  p.cost_diff -= out[idx1].bit_cost_;
  p.cost_diff -= out[idx2].bit_cost_;
  if (out[idx1].total_count_ == 0) {
    p.cost_combo = out[idx2].bit_cost_;
    is_good_pair = 1;
  } else
    if (out[idx2].total_count_ == 0) {
      p.cost_combo = out[idx1].bit_cost_;
      is_good_pair = 1;
    } else {
      double threshold = *num_pairs == 0 ? __c_flt "9.9999999999999997E+98" : (brotli_max_double((__c_flt "0.0"), (pairs[0].cost_diff)));
      double cost_combo;
      *tmp = out[idx1];
      HistogramAddHistogramCommand(tmp, &out[idx2]);
      cost_combo = BrotliPopulationCostCommand(tmp);
      if (cost_combo < threshold - p.cost_diff) {
        p.cost_combo = cost_combo;
        is_good_pair = 1;
      }
    }
  if (is_good_pair) {
    p.cost_diff += p.cost_combo;
    if (*num_pairs > 0 && HistogramPairIsLess(&pairs[0], &p)) {
      if (*num_pairs < max_num_pairs) {
        pairs[*num_pairs] = pairs[0];
        ++(*num_pairs);
      }
      pairs[0] = p;
    } else
      if (*num_pairs < max_num_pairs) {
        pairs[*num_pairs] = p;
        ++(*num_pairs);
      }
  }
}

c_fn size_t C2L_HIDDEN BrotliHistogramCombineCommand(HistogramCommand * out, HistogramCommand * tmp, uint32_t * cluster_size, uint32_t * symbols, uint32_t * clusters, HistogramPair * pairs, size_t num_clusters, size_t symbols_size, size_t max_clusters, size_t max_num_pairs) {
  double cost_diff_threshold = __c_flt "0.0";
  size_t min_cluster_size = 1;
  size_t num_pairs = 0;
  {
    size_t idx1;
    for (idx1 = 0; idx1 < num_clusters; ++idx1) {
      size_t idx2;
      for (idx2 = idx1 + 1; idx2 < num_clusters; ++idx2) {
        BrotliCompareAndPushToQueueCommand(out, tmp, cluster_size, clusters[idx1], clusters[idx2], max_num_pairs, &pairs[0], &num_pairs);
      }
    }
  }
  while (num_clusters > min_cluster_size) {
    uint32_t best_idx1;
    uint32_t best_idx2;
    size_t i;
    if (pairs[0].cost_diff >= cost_diff_threshold) {
      cost_diff_threshold = __c_flt "9.9999999999999997E+98";
      min_cluster_size = max_clusters;
      continue;
    }
    best_idx1 = pairs[0].idx1;
    best_idx2 = pairs[0].idx2;
    HistogramAddHistogramCommand(&out[best_idx1], &out[best_idx2]);
    out[best_idx1].bit_cost_ = pairs[0].cost_combo;
    cluster_size[best_idx1] += cluster_size[best_idx2];
    for (i = 0; i < symbols_size; ++i) {
      if (symbols[i] == best_idx2) {
        symbols[i] = best_idx1;
      }
    }
    for (i = 0; i < num_clusters; ++i) {
      if (clusters[i] == best_idx2) {
        memmove(&clusters[i], &clusters[i + 1], (num_clusters - i - 1) * (sizeof((clusters[0]))));
        break;
      }
    }
    .-num_clusters;
    {
      size_t copy_to_idx = 0;
      for (i = 0; i < num_pairs; ++i) {
        HistogramPair * p = &pairs[i];
        if (p->idx1 == best_idx1 || p->idx2 == best_idx1 || p->idx1 == best_idx2 || p->idx2 == best_idx2) {
          continue;
        }
        if (HistogramPairIsLess(&pairs[0], p)) {
          HistogramPair front = pairs[0];
          pairs[0] = *p;
          pairs[copy_to_idx] = front;
        } else {
          pairs[copy_to_idx] = *p;
        }
        ++copy_to_idx;
      }
      num_pairs = copy_to_idx;
    }
    for (i = 0; i < num_clusters; ++i) {
      BrotliCompareAndPushToQueueCommand(out, tmp, cluster_size, best_idx1, clusters[i], max_num_pairs, &pairs[0], &num_pairs);
    }
  }
  return num_clusters;
}

c_fn double C2L_HIDDEN BrotliHistogramBitCostDistanceCommand(const HistogramCommand * histogram, const HistogramCommand * candidate, HistogramCommand * tmp) {
  if (histogram->total_count_ == 0) {
    return __c_flt "0.0";
  } else {
    *tmp = *histogram;
    HistogramAddHistogramCommand(tmp, candidate);
    return BrotliPopulationCostCommand(tmp) - candidate->bit_cost_;
  }
}

c_fn void C2L_HIDDEN BrotliHistogramRemapCommand(const HistogramCommand * in, size_t in_size, const uint32_t * clusters, size_t num_clusters, HistogramCommand * out, HistogramCommand * tmp, uint32_t * symbols) {
  size_t i;
  for (i = 0; i < in_size; ++i) {
    uint32_t best_out = i == 0 ? symbols[0] : symbols[i - 1];
    double best_bits = BrotliHistogramBitCostDistanceCommand(&in[i], &out[best_out], tmp);
    size_t j;
    for (j = 0; j < num_clusters; ++j) {
      const double cur_bits = BrotliHistogramBitCostDistanceCommand(&in[i], &out[clusters[j]], tmp);
      if (cur_bits < best_bits) {
        best_bits = cur_bits;
        best_out = clusters[j];
      }
    }
    symbols[i] = best_out;
  }
  for (i = 0; i < num_clusters; ++i) {
    HistogramClearCommand(&out[clusters[i]]);
  }
  for (i = 0; i < in_size; ++i) {
    HistogramAddHistogramCommand(&out[symbols[i]], &in[i]);
  }
}

c_fn size_t C2L_HIDDEN BrotliHistogramReindexCommand(MemoryManager * m, HistogramCommand * out, uint32_t * symbols, size_t length) {
  static const uint32_t kInvalidIndex = (~((uint32_t)0));
  uint32_t * new_index = ((length) > 0 ? ((uint32_t *)BrotliAllocate((m), (length) * (sizeof(uint32_t)))) : ((void *)0));
  uint32_t next_index;
  HistogramCommand * tmp;
  size_t i;
  if ((!!0) || (!!0))
    return 0;
  for (i = 0; i < length; ++i) {
    new_index[i] = kInvalidIndex;
  }
  next_index = 0;
  for (i = 0; i < length; ++i) {
    if (new_index[symbols[i]] == kInvalidIndex) {
      new_index[symbols[i]] = next_index;
      ++next_index;
    }
  }
  tmp = ((next_index) > 0 ? ((HistogramCommand *)BrotliAllocate((m), (next_index) * (sizeof(HistogramCommand)))) : ((void *)0));
  if ((!!0) || (!!0))
    return 0;
  next_index = 0;
  for (i = 0; i < length; ++i) {
    if (new_index[symbols[i]] == next_index) {
      tmp[next_index] = out[symbols[i]];
      ++next_index;
    }
    symbols[i] = new_index[symbols[i]];
  }
  {
    BrotliFree((m), (new_index));
    new_index = ((void *)0);
  }
  ;
  for (i = 0; i < next_index; ++i) {
    out[i] = tmp[i];
  }
  {
    BrotliFree((m), (tmp));
    tmp = ((void *)0);
  }
  ;
  return next_index;
}

c_fn void C2L_HIDDEN BrotliClusterHistogramsCommand(MemoryManager * m, const HistogramCommand * in, const size_t in_size, size_t max_histograms, HistogramCommand * out, size_t * out_size, uint32_t * histogram_symbols) {
  uint32_t * cluster_size = ((in_size) > 0 ? ((uint32_t *)BrotliAllocate((m), (in_size) * (sizeof(uint32_t)))) : ((void *)0));
  uint32_t * clusters = ((in_size) > 0 ? ((uint32_t *)BrotliAllocate((m), (in_size) * (sizeof(uint32_t)))) : ((void *)0));
  size_t num_clusters = 0;
  const size_t max_input_histograms = 64;
  size_t pairs_capacity = max_input_histograms * max_input_histograms / 2;
  HistogramPair * pairs = ((pairs_capacity + 1) > 0 ? ((HistogramPair *)BrotliAllocate((m), (pairs_capacity + 1) * (sizeof(HistogramPair)))) : ((void *)0));
  HistogramCommand * tmp = ((1) > 0 ? ((HistogramCommand *)BrotliAllocate((m), (1) * (sizeof(HistogramCommand)))) : ((void *)0));
  size_t i;
  if ((!!0) || (!!0) || (!!0) || (!!0) || (!!0)) {
    return;
  }
  for (i = 0; i < in_size; ++i) {
    cluster_size[i] = 1;
  }
  for (i = 0; i < in_size; ++i) {
    out[i] = in[i];
    out[i].bit_cost_ = BrotliPopulationCostCommand(&in[i]);
    histogram_symbols[i] = (uint32_t)i;
  }
  for (i = 0; i < in_size; i += max_input_histograms) {
    size_t num_to_combine = (brotli_min_size_t((in_size - i), (max_input_histograms)));
    size_t num_new_clusters;
    size_t j;
    for (j = 0; j < num_to_combine; ++j) {
      clusters[num_clusters + j] = (uint32_t)(i + j);
    }
    num_new_clusters = BrotliHistogramCombineCommand(out, tmp, cluster_size, &histogram_symbols[i], &clusters[num_clusters], pairs, num_to_combine, num_to_combine, max_histograms, pairs_capacity);
    num_clusters += num_new_clusters;
  }
  {
    size_t max_num_pairs = (brotli_min_size_t((64 * num_clusters), ((num_clusters / 2) * num_clusters)));
    {
      if (pairs_capacity < (max_num_pairs + 1)) {
        size_t _new_size = (pairs_capacity == 0) ? (max_num_pairs + 1) : pairs_capacity;
        HistogramPair * new_array;
        while (_new_size < (max_num_pairs + 1))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((HistogramPair *)BrotliAllocate(((m)), (_new_size) * (sizeof(HistogramPair)))) : ((void *)0));
        if (!(!!0) && !(!!0) && pairs_capacity != 0)
          memcpy(new_array, pairs, pairs_capacity * (sizeof(HistogramPair)));
        {
          BrotliFree(((m)), (pairs));
          pairs = ((void *)0);
        }
        ;
        pairs = new_array;
        pairs_capacity = _new_size;
      }
    }
    ;
    if ((!!0))
      return;
    num_clusters = BrotliHistogramCombineCommand(out, tmp, cluster_size, histogram_symbols, clusters, pairs, num_clusters, in_size, max_histograms, max_num_pairs);
  }
  {
    BrotliFree((m), (pairs));
    pairs = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (cluster_size));
    cluster_size = ((void *)0);
  }
  ;
  BrotliHistogramRemapCommand(in, in_size, clusters, num_clusters, out, tmp, histogram_symbols);
  {
    BrotliFree((m), (tmp));
    tmp = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (clusters));
    clusters = ((void *)0);
  }
  ;
  *out_size = BrotliHistogramReindexCommand(m, out, histogram_symbols, in_size);
  if ((!!0))
    return;
}

c_fn void C2L_HIDDEN BrotliCompareAndPushToQueueDistance(const HistogramDistance * out, HistogramDistance * tmp, const uint32_t * cluster_size, uint32_t idx1, uint32_t idx2, size_t max_num_pairs, HistogramPair * pairs, size_t * num_pairs) {
  int is_good_pair = 0;
  HistogramPair p;
  p.idx1 = p.idx2 = 0;
  p.cost_diff = p.cost_combo = 0;
  if (idx1 == idx2) {
    return;
  }
  if (idx2 < idx1) {
    uint32_t t = idx2;
    idx2 = idx1;
    idx1 = t;
  }
  p.idx1 = idx1;
  p.idx2 = idx2;
  p.cost_diff = __c_flt "0.5" * ClusterCostDiff(cluster_size[idx1], cluster_size[idx2]);
  p.cost_diff -= out[idx1].bit_cost_;
  p.cost_diff -= out[idx2].bit_cost_;
  if (out[idx1].total_count_ == 0) {
    p.cost_combo = out[idx2].bit_cost_;
    is_good_pair = 1;
  } else
    if (out[idx2].total_count_ == 0) {
      p.cost_combo = out[idx1].bit_cost_;
      is_good_pair = 1;
    } else {
      double threshold = *num_pairs == 0 ? __c_flt "9.9999999999999997E+98" : (brotli_max_double((__c_flt "0.0"), (pairs[0].cost_diff)));
      double cost_combo;
      *tmp = out[idx1];
      HistogramAddHistogramDistance(tmp, &out[idx2]);
      cost_combo = BrotliPopulationCostDistance(tmp);
      if (cost_combo < threshold - p.cost_diff) {
        p.cost_combo = cost_combo;
        is_good_pair = 1;
      }
    }
  if (is_good_pair) {
    p.cost_diff += p.cost_combo;
    if (*num_pairs > 0 && HistogramPairIsLess(&pairs[0], &p)) {
      if (*num_pairs < max_num_pairs) {
        pairs[*num_pairs] = pairs[0];
        ++(*num_pairs);
      }
      pairs[0] = p;
    } else
      if (*num_pairs < max_num_pairs) {
        pairs[*num_pairs] = p;
        ++(*num_pairs);
      }
  }
}

c_fn size_t C2L_HIDDEN BrotliHistogramCombineDistance(HistogramDistance * out, HistogramDistance * tmp, uint32_t * cluster_size, uint32_t * symbols, uint32_t * clusters, HistogramPair * pairs, size_t num_clusters, size_t symbols_size, size_t max_clusters, size_t max_num_pairs) {
  double cost_diff_threshold = __c_flt "0.0";
  size_t min_cluster_size = 1;
  size_t num_pairs = 0;
  {
    size_t idx1;
    for (idx1 = 0; idx1 < num_clusters; ++idx1) {
      size_t idx2;
      for (idx2 = idx1 + 1; idx2 < num_clusters; ++idx2) {
        BrotliCompareAndPushToQueueDistance(out, tmp, cluster_size, clusters[idx1], clusters[idx2], max_num_pairs, &pairs[0], &num_pairs);
      }
    }
  }
  while (num_clusters > min_cluster_size) {
    uint32_t best_idx1;
    uint32_t best_idx2;
    size_t i;
    if (pairs[0].cost_diff >= cost_diff_threshold) {
      cost_diff_threshold = __c_flt "9.9999999999999997E+98";
      min_cluster_size = max_clusters;
      continue;
    }
    best_idx1 = pairs[0].idx1;
    best_idx2 = pairs[0].idx2;
    HistogramAddHistogramDistance(&out[best_idx1], &out[best_idx2]);
    out[best_idx1].bit_cost_ = pairs[0].cost_combo;
    cluster_size[best_idx1] += cluster_size[best_idx2];
    for (i = 0; i < symbols_size; ++i) {
      if (symbols[i] == best_idx2) {
        symbols[i] = best_idx1;
      }
    }
    for (i = 0; i < num_clusters; ++i) {
      if (clusters[i] == best_idx2) {
        memmove(&clusters[i], &clusters[i + 1], (num_clusters - i - 1) * (sizeof((clusters[0]))));
        break;
      }
    }
    .-num_clusters;
    {
      size_t copy_to_idx = 0;
      for (i = 0; i < num_pairs; ++i) {
        HistogramPair * p = &pairs[i];
        if (p->idx1 == best_idx1 || p->idx2 == best_idx1 || p->idx1 == best_idx2 || p->idx2 == best_idx2) {
          continue;
        }
        if (HistogramPairIsLess(&pairs[0], p)) {
          HistogramPair front = pairs[0];
          pairs[0] = *p;
          pairs[copy_to_idx] = front;
        } else {
          pairs[copy_to_idx] = *p;
        }
        ++copy_to_idx;
      }
      num_pairs = copy_to_idx;
    }
    for (i = 0; i < num_clusters; ++i) {
      BrotliCompareAndPushToQueueDistance(out, tmp, cluster_size, best_idx1, clusters[i], max_num_pairs, &pairs[0], &num_pairs);
    }
  }
  return num_clusters;
}

c_fn double C2L_HIDDEN BrotliHistogramBitCostDistanceDistance(const HistogramDistance * histogram, const HistogramDistance * candidate, HistogramDistance * tmp) {
  if (histogram->total_count_ == 0) {
    return __c_flt "0.0";
  } else {
    *tmp = *histogram;
    HistogramAddHistogramDistance(tmp, candidate);
    return BrotliPopulationCostDistance(tmp) - candidate->bit_cost_;
  }
}

c_fn void C2L_HIDDEN BrotliHistogramRemapDistance(const HistogramDistance * in, size_t in_size, const uint32_t * clusters, size_t num_clusters, HistogramDistance * out, HistogramDistance * tmp, uint32_t * symbols) {
  size_t i;
  for (i = 0; i < in_size; ++i) {
    uint32_t best_out = i == 0 ? symbols[0] : symbols[i - 1];
    double best_bits = BrotliHistogramBitCostDistanceDistance(&in[i], &out[best_out], tmp);
    size_t j;
    for (j = 0; j < num_clusters; ++j) {
      const double cur_bits = BrotliHistogramBitCostDistanceDistance(&in[i], &out[clusters[j]], tmp);
      if (cur_bits < best_bits) {
        best_bits = cur_bits;
        best_out = clusters[j];
      }
    }
    symbols[i] = best_out;
  }
  for (i = 0; i < num_clusters; ++i) {
    HistogramClearDistance(&out[clusters[i]]);
  }
  for (i = 0; i < in_size; ++i) {
    HistogramAddHistogramDistance(&out[symbols[i]], &in[i]);
  }
}

c_fn size_t C2L_HIDDEN BrotliHistogramReindexDistance(MemoryManager * m, HistogramDistance * out, uint32_t * symbols, size_t length) {
  static const uint32_t kInvalidIndex = (~((uint32_t)0));
  uint32_t * new_index = ((length) > 0 ? ((uint32_t *)BrotliAllocate((m), (length) * (sizeof(uint32_t)))) : ((void *)0));
  uint32_t next_index;
  HistogramDistance * tmp;
  size_t i;
  if ((!!0) || (!!0))
    return 0;
  for (i = 0; i < length; ++i) {
    new_index[i] = kInvalidIndex;
  }
  next_index = 0;
  for (i = 0; i < length; ++i) {
    if (new_index[symbols[i]] == kInvalidIndex) {
      new_index[symbols[i]] = next_index;
      ++next_index;
    }
  }
  tmp = ((next_index) > 0 ? ((HistogramDistance *)BrotliAllocate((m), (next_index) * (sizeof(HistogramDistance)))) : ((void *)0));
  if ((!!0) || (!!0))
    return 0;
  next_index = 0;
  for (i = 0; i < length; ++i) {
    if (new_index[symbols[i]] == next_index) {
      tmp[next_index] = out[symbols[i]];
      ++next_index;
    }
    symbols[i] = new_index[symbols[i]];
  }
  {
    BrotliFree((m), (new_index));
    new_index = ((void *)0);
  }
  ;
  for (i = 0; i < next_index; ++i) {
    out[i] = tmp[i];
  }
  {
    BrotliFree((m), (tmp));
    tmp = ((void *)0);
  }
  ;
  return next_index;
}

c_fn void C2L_HIDDEN BrotliClusterHistogramsDistance(MemoryManager * m, const HistogramDistance * in, const size_t in_size, size_t max_histograms, HistogramDistance * out, size_t * out_size, uint32_t * histogram_symbols) {
  uint32_t * cluster_size = ((in_size) > 0 ? ((uint32_t *)BrotliAllocate((m), (in_size) * (sizeof(uint32_t)))) : ((void *)0));
  uint32_t * clusters = ((in_size) > 0 ? ((uint32_t *)BrotliAllocate((m), (in_size) * (sizeof(uint32_t)))) : ((void *)0));
  size_t num_clusters = 0;
  const size_t max_input_histograms = 64;
  size_t pairs_capacity = max_input_histograms * max_input_histograms / 2;
  HistogramPair * pairs = ((pairs_capacity + 1) > 0 ? ((HistogramPair *)BrotliAllocate((m), (pairs_capacity + 1) * (sizeof(HistogramPair)))) : ((void *)0));
  HistogramDistance * tmp = ((1) > 0 ? ((HistogramDistance *)BrotliAllocate((m), (1) * (sizeof(HistogramDistance)))) : ((void *)0));
  size_t i;
  if ((!!0) || (!!0) || (!!0) || (!!0) || (!!0)) {
    return;
  }
  for (i = 0; i < in_size; ++i) {
    cluster_size[i] = 1;
  }
  for (i = 0; i < in_size; ++i) {
    out[i] = in[i];
    out[i].bit_cost_ = BrotliPopulationCostDistance(&in[i]);
    histogram_symbols[i] = (uint32_t)i;
  }
  for (i = 0; i < in_size; i += max_input_histograms) {
    size_t num_to_combine = (brotli_min_size_t((in_size - i), (max_input_histograms)));
    size_t num_new_clusters;
    size_t j;
    for (j = 0; j < num_to_combine; ++j) {
      clusters[num_clusters + j] = (uint32_t)(i + j);
    }
    num_new_clusters = BrotliHistogramCombineDistance(out, tmp, cluster_size, &histogram_symbols[i], &clusters[num_clusters], pairs, num_to_combine, num_to_combine, max_histograms, pairs_capacity);
    num_clusters += num_new_clusters;
  }
  {
    size_t max_num_pairs = (brotli_min_size_t((64 * num_clusters), ((num_clusters / 2) * num_clusters)));
    {
      if (pairs_capacity < (max_num_pairs + 1)) {
        size_t _new_size = (pairs_capacity == 0) ? (max_num_pairs + 1) : pairs_capacity;
        HistogramPair * new_array;
        while (_new_size < (max_num_pairs + 1))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((HistogramPair *)BrotliAllocate(((m)), (_new_size) * (sizeof(HistogramPair)))) : ((void *)0));
        if (!(!!0) && !(!!0) && pairs_capacity != 0)
          memcpy(new_array, pairs, pairs_capacity * (sizeof(HistogramPair)));
        {
          BrotliFree(((m)), (pairs));
          pairs = ((void *)0);
        }
        ;
        pairs = new_array;
        pairs_capacity = _new_size;
      }
    }
    ;
    if ((!!0))
      return;
    num_clusters = BrotliHistogramCombineDistance(out, tmp, cluster_size, histogram_symbols, clusters, pairs, num_clusters, in_size, max_histograms, max_num_pairs);
  }
  {
    BrotliFree((m), (pairs));
    pairs = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (cluster_size));
    cluster_size = ((void *)0);
  }
  ;
  BrotliHistogramRemapDistance(in, in_size, clusters, num_clusters, out, tmp, histogram_symbols);
  {
    BrotliFree((m), (tmp));
    tmp = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (clusters));
    clusters = ((void *)0);
  }
  ;
  *out_size = BrotliHistogramReindexDistance(m, out, histogram_symbols, in_size);
  if ((!!0))
    return;
}

c_tu_end sourceTU

end Brotli.Cluster
