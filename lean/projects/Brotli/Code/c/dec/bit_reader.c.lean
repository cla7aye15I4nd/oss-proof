import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.BitReader

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/dec/bit_reader.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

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

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const uint64_t kBrotliBitMask[33];
c_pp "#pragma GCC visibility pop"

c_pp "static inline uint64_t BitMask(uint64_t) __attribute__((always_inline));"
c_fn static inline uint64_t BitMask(uint64_t n) {
  if ((!!__builtin_constant_p(n)) || (!!0)) {
    return ~(~((uint64_t)0) << n);
  } else {
    return kBrotliBitMask[n];
  }
}

c_typedef struct {
  uint64_t val_;
  uint64_t bit_pos_;
  const uint8_t * next_in;
  const uint8_t * guard_in;
  const uint8_t * last_in;
} BrotliBitReader;

c_typedef struct {
  uint64_t val_;
  uint64_t bit_pos_;
  const uint8_t * next_in;
  size_t avail_in;
} BrotliBitReaderState;

c_proto void C2L_HIDDEN BrotliInitBitReader(BrotliBitReader * br);

c_proto int C2L_HIDDEN BrotliWarmupBitReader(BrotliBitReader * br);

c_pp "int BrotliSafeReadBits32Slow(BrotliBitReader *, uint64_t, uint64_t *) __attribute__((noinline));"
c_proto int C2L_HIDDEN BrotliSafeReadBits32Slow(BrotliBitReader * br, uint64_t n_bits, uint64_t * val);

c_pp "static inline size_t BrotliBitReaderGetAvailIn(BrotliBitReader *const) __attribute__((always_inline));"
c_fn static inline size_t BrotliBitReaderGetAvailIn(BrotliBitReader *const br) {
  return (size_t)(br->last_in - br->next_in);
}

c_pp "static inline void BrotliBitReaderSaveState(BrotliBitReader *const, BrotliBitReaderState *) __attribute__((always_inline));"
c_fn static inline void BrotliBitReaderSaveState(BrotliBitReader *const from, BrotliBitReaderState * to) {
  to->val_ = from->val_;
  to->bit_pos_ = from->bit_pos_;
  to->next_in = from->next_in;
  to->avail_in = BrotliBitReaderGetAvailIn(from);
}

c_pp "static inline void BrotliBitReaderSetInput(BrotliBitReader *const, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void BrotliBitReaderSetInput(BrotliBitReader *const br, const uint8_t * next_in, size_t avail_in) {
  br->next_in = next_in;
  br->last_in = (avail_in == 0) ? next_in : (next_in + avail_in);
  if (avail_in + 1 > 28) {
    br->guard_in = next_in + (avail_in + 1 - 28);
  } else {
    br->guard_in = next_in;
  }
}

c_pp "static inline void BrotliBitReaderRestoreState(BrotliBitReader *const, BrotliBitReaderState *) __attribute__((always_inline));"
c_fn static inline void BrotliBitReaderRestoreState(BrotliBitReader *const to, BrotliBitReaderState * from) {
  to->val_ = from->val_;
  to->bit_pos_ = from->bit_pos_;
  to->next_in = from->next_in;
  BrotliBitReaderSetInput(to, from->next_in, from->avail_in);
}

c_pp "static inline uint64_t BrotliGetAvailableBits(const BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliGetAvailableBits(const BrotliBitReader * br) {
  return br->bit_pos_;
}

c_pp "static inline size_t BrotliGetRemainingBytes(BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline size_t BrotliGetRemainingBytes(BrotliBitReader * br) {
  static const size_t kCap = (size_t)1 << 30;
  size_t avail_in = BrotliBitReaderGetAvailIn(br);
  if (avail_in > kCap)
    return kCap;
  return avail_in + (BrotliGetAvailableBits(br) >> 3);
}

c_pp "static inline int BrotliCheckInputAmount(BrotliBitReader *const) __attribute__((always_inline));"
c_fn static inline int BrotliCheckInputAmount(BrotliBitReader *const br) {
  return (!!(br->next_in < br->guard_in) ? 1 : 0);
}

c_pp "static inline uint64_t BrotliBitReaderLoadBits(uint64_t, uint64_t, uint64_t, uint64_t) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliBitReaderLoadBits(uint64_t val, uint64_t new_bits, uint64_t count, uint64_t offset) {
  ;
  (void)count;
  return val | (new_bits << offset);
}

c_pp "static inline void BrotliFillBitWindow(BrotliBitReader *const, uint64_t) __attribute__((always_inline));"
c_fn static inline void BrotliFillBitWindow(BrotliBitReader *const br, uint64_t n_bits) {
  if ((!!1) && (!!__builtin_constant_p(n_bits)) && (n_bits <= 8)) {
    uint64_t bit_pos = br->bit_pos_;
    if (bit_pos <= 8) {
      br->val_ = BrotliBitReaderLoadBits(br->val_, BrotliUnalignedRead64(br->next_in), 56, bit_pos);
      br->bit_pos_ = bit_pos + 56;
      br->next_in += 7;
    }
  } else
    if ((!!1) && (!!__builtin_constant_p(n_bits)) && (n_bits <= 16)) {
      uint64_t bit_pos = br->bit_pos_;
      if (bit_pos <= 16) {
        br->val_ = BrotliBitReaderLoadBits(br->val_, BrotliUnalignedRead64(br->next_in), 48, bit_pos);
        br->bit_pos_ = bit_pos + 48;
        br->next_in += 6;
      }
    } else {
      uint64_t bit_pos = br->bit_pos_;
      if (bit_pos <= 32) {
        br->val_ = BrotliBitReaderLoadBits(br->val_, (uint64_t)BrotliUnalignedRead32(br->next_in), 32, bit_pos);
        br->bit_pos_ = bit_pos + 32;
        br->next_in += ((sizeof(uint64_t)) >> 1);
      }
    }
}

c_pp "static inline void BrotliFillBitWindow16(BrotliBitReader *const) __attribute__((always_inline));"
c_fn static inline void BrotliFillBitWindow16(BrotliBitReader *const br) {
  BrotliFillBitWindow(br, 17);
}

c_pp "static inline int BrotliPullByte(BrotliBitReader *const) __attribute__((always_inline));"
c_fn static inline int BrotliPullByte(BrotliBitReader *const br) {
  if (br->next_in == br->last_in) {
    return 0;
  }
  br->val_ = BrotliBitReaderLoadBits(br->val_, (uint64_t)*br->next_in, 8, br->bit_pos_);
  br->bit_pos_ += 8;
  ++br->next_in;
  return 1;
}

c_pp "static inline uint64_t BrotliGetBitsUnmasked(BrotliBitReader *const) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliGetBitsUnmasked(BrotliBitReader *const br) {
  return br->val_;
}

c_pp "static inline uint64_t BrotliGet16BitsUnmasked(BrotliBitReader *const) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliGet16BitsUnmasked(BrotliBitReader *const br) {
  BrotliFillBitWindow(br, 16);
  return (uint64_t)BrotliGetBitsUnmasked(br);
}

c_pp "static inline uint64_t BrotliGetBits(BrotliBitReader *const, uint64_t) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliGetBits(BrotliBitReader *const br, uint64_t n_bits) {
  BrotliFillBitWindow(br, n_bits);
  return BrotliGetBitsUnmasked(br) & BitMask(n_bits);
}

c_pp "static inline int BrotliSafeGetBits(BrotliBitReader *const, uint64_t, uint64_t *) __attribute__((always_inline));"
c_fn static inline int BrotliSafeGetBits(BrotliBitReader *const br, uint64_t n_bits, uint64_t * val) {
  while (BrotliGetAvailableBits(br) < n_bits) {
    if (!BrotliPullByte(br)) {
      return 0;
    }
  }
  *val = BrotliGetBitsUnmasked(br) & BitMask(n_bits);
  return 1;
}

c_pp "static inline void BrotliDropBits(BrotliBitReader *const, uint64_t) __attribute__((always_inline));"
c_fn static inline void BrotliDropBits(BrotliBitReader *const br, uint64_t n_bits) {
  br->bit_pos_ -= n_bits;
  br->val_ >>= n_bits;
}

c_pp "static inline void BrotliBitReaderNormalize(BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline void BrotliBitReaderNormalize(BrotliBitReader * br) {
  if (br->bit_pos_ < ((sizeof(uint64_t)) << 3U)) {
    br->val_ &= (((uint64_t)1) << br->bit_pos_) - 1;
  }
}

c_pp "static inline void BrotliBitReaderUnload(BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline void BrotliBitReaderUnload(BrotliBitReader * br) {
  uint64_t unused_bytes = BrotliGetAvailableBits(br) >> 3;
  uint64_t unused_bits = unused_bytes << 3;
  br->next_in = (unused_bytes == 0) ? br->next_in : (br->next_in - unused_bytes);
  br->bit_pos_ -= unused_bits;
  BrotliBitReaderNormalize(br);
}

c_pp "static inline void BrotliTakeBits(BrotliBitReader *const, uint64_t, uint64_t *) __attribute__((always_inline));"
c_fn static inline void BrotliTakeBits(BrotliBitReader *const br, uint64_t n_bits, uint64_t * val) {
  *val = BrotliGetBitsUnmasked(br) & BitMask(n_bits);
  ;
  BrotliDropBits(br, n_bits);
}

c_pp "static inline uint64_t BrotliReadBits24(BrotliBitReader *const, uint64_t) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliReadBits24(BrotliBitReader *const br, uint64_t n_bits) {
  ;
  if (1 || (n_bits <= 16)) {
    uint64_t val;
    BrotliFillBitWindow(br, n_bits);
    BrotliTakeBits(br, n_bits, &val);
    return val;
  } else {
    uint64_t low_val;
    uint64_t high_val;
    BrotliFillBitWindow(br, 16);
    BrotliTakeBits(br, 16, &low_val);
    BrotliFillBitWindow(br, 8);
    BrotliTakeBits(br, n_bits - 16, &high_val);
    return low_val | (high_val << 16);
  }
}

c_pp "static inline uint64_t BrotliReadBits32(BrotliBitReader *const, uint64_t) __attribute__((always_inline));"
c_fn static inline uint64_t BrotliReadBits32(BrotliBitReader *const br, uint64_t n_bits) {
  ;
  if (1 || (n_bits <= 16)) {
    uint64_t val;
    BrotliFillBitWindow(br, n_bits);
    BrotliTakeBits(br, n_bits, &val);
    return val;
  } else {
    uint64_t low_val;
    uint64_t high_val;
    BrotliFillBitWindow(br, 16);
    BrotliTakeBits(br, 16, &low_val);
    BrotliFillBitWindow(br, 16);
    BrotliTakeBits(br, n_bits - 16, &high_val);
    return low_val | (high_val << 16);
  }
}

c_pp "static inline int BrotliSafeReadBits(BrotliBitReader *const, uint64_t, uint64_t *) __attribute__((always_inline));"
c_fn static inline int BrotliSafeReadBits(BrotliBitReader *const br, uint64_t n_bits, uint64_t * val) {
  ;
  while (BrotliGetAvailableBits(br) < n_bits) {
    if (!BrotliPullByte(br)) {
      return 0;
    }
  }
  BrotliTakeBits(br, n_bits, val);
  return 1;
}

c_pp "static inline int BrotliSafeReadBits32(BrotliBitReader *const, uint64_t, uint64_t *) __attribute__((always_inline));"
c_fn static inline int BrotliSafeReadBits32(BrotliBitReader *const br, uint64_t n_bits, uint64_t * val) {
  ;
  if (1 || (n_bits <= 24)) {
    while (BrotliGetAvailableBits(br) < n_bits) {
      if (!BrotliPullByte(br)) {
        return 0;
      }
    }
    BrotliTakeBits(br, n_bits, val);
    return 1;
  } else {
    return BrotliSafeReadBits32Slow(br, n_bits, val);
  }
}

c_pp "static inline int BrotliJumpToByteBoundary(BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline int BrotliJumpToByteBoundary(BrotliBitReader * br) {
  uint64_t pad_bits_count = BrotliGetAvailableBits(br) & 7;
  uint64_t pad_bits = 0;
  if (pad_bits_count != 0) {
    BrotliTakeBits(br, pad_bits_count, &pad_bits);
  }
  BrotliBitReaderNormalize(br);
  return (!!(pad_bits == 0) ? 1 : 0);
}

c_pp "static inline void BrotliDropBytes(BrotliBitReader *, size_t) __attribute__((always_inline));"
c_fn static inline void BrotliDropBytes(BrotliBitReader * br, size_t num) {
  ;
  ;
  br->next_in += num;
}

c_pp "static inline void BrotliCopyBytes(uint8_t *, BrotliBitReader *, size_t) __attribute__((always_inline));"
c_fn static inline void BrotliCopyBytes(uint8_t * dest, BrotliBitReader * br, size_t num) {
  while (BrotliGetAvailableBits(br) >= 8 && num > 0) {
    *dest = (uint8_t)BrotliGetBitsUnmasked(br);
    BrotliDropBits(br, 8);
    ++dest;
    .-num;
  }
  BrotliBitReaderNormalize(br);
  if (num > 0) {
    memcpy(dest, br->next_in, num);
    BrotliDropBytes(br, num);
  }
}

c_pp "static inline void BrotliBitReaderSuppressUnusedFunctions(void) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void BrotliBitReaderSuppressUnusedFunctions(void) {
  (void)(&BrotliBitReaderSuppressUnusedFunctions);
  (void)(&BrotliBitReaderGetAvailIn);
  (void)(&BrotliBitReaderLoadBits);
  (void)(&BrotliBitReaderRestoreState);
  (void)(&BrotliBitReaderSaveState);
  (void)(&BrotliBitReaderSetInput);
  (void)(&BrotliBitReaderUnload);
  (void)(&BrotliCheckInputAmount);
  (void)(&BrotliCopyBytes);
  (void)(&BrotliFillBitWindow16);
  (void)(&BrotliGet16BitsUnmasked);
  (void)(&BrotliGetBits);
  (void)(&BrotliGetRemainingBytes);
  (void)(&BrotliJumpToByteBoundary);
  (void)(&BrotliReadBits24);
  (void)(&BrotliReadBits32);
  (void)(&BrotliSafeGetBits);
  (void)(&BrotliSafeReadBits);
  (void)(&BrotliSafeReadBits32);
}

c_global C2L_HIDDEN const uint64_t kBrotliBitMask[33] = {
  0, 1, 3, 7, 15, 31, 63, 127,
  255, 511, 1023, 2047, 4095, 8191, 16383, 32767,
  65535, 131071, 262143, 524287, 1048575, 2097151, 4194303, 8388607,
  16777215, 33554431, 67108863, 134217727, 268435455, 536870911, 1073741823, 2147483647,
  4294967295U
};

c_fn void C2L_HIDDEN BrotliInitBitReader(BrotliBitReader * br) {
  br->val_ = 0;
  br->bit_pos_ = 0;
}

c_fn int C2L_HIDDEN BrotliWarmupBitReader(BrotliBitReader * br) {
  size_t aligned_read_mask = ((sizeof((br->val_))) >> 1) - 1;
  if ((!!1)) {
    aligned_read_mask = 0;
  }
  if (BrotliGetAvailableBits(br) == 0) {
    br->val_ = 0;
    if (!BrotliPullByte(br)) {
      return 0;
    }
  }
  while ((((size_t)br->next_in) & aligned_read_mask) != 0) {
    if (!BrotliPullByte(br)) {
      return 1;
    }
  }
  return 1;
}

c_fn int C2L_HIDDEN BrotliSafeReadBits32Slow(BrotliBitReader * br, uint64_t n_bits, uint64_t * val) {
  uint64_t low_val;
  uint64_t high_val;
  BrotliBitReaderState memento;
  ;
  ;
  BrotliBitReaderSaveState(br, &memento);
  if (!BrotliSafeReadBits(br, 16, &low_val) || !BrotliSafeReadBits(br, n_bits - 16, &high_val)) {
    BrotliBitReaderRestoreState(br, &memento);
    return 0;
  }
  *val = low_val | (high_val << 16);
  return 1;
}

c_tu_end sourceTU

end Brotli.BitReader
