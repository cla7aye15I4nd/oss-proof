import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.State

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/dec/state.c"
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

c_fwd struct BrotliSharedDictionaryStruct;

c_typedef struct BrotliSharedDictionaryStruct BrotliSharedDictionary;

c_proto BrotliSharedDictionary * BrotliSharedDictionaryCreateInstance(brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque);

c_proto void BrotliSharedDictionaryDestroyInstance(BrotliSharedDictionary * dict);

c_fwd struct BrotliDecoderStateStruct;

c_typedef void (*brotli_decoder_metadata_start_func)(void *, size_t);

c_typedef void (*brotli_decoder_metadata_chunk_func)(void *, const uint8_t *, size_t);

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

c_typedef struct {
  uint8_t bits;
  uint16_t value;
} HuffmanCode;

c_pp "static inline HuffmanCode ConstructHuffmanCode(const uint8_t, const uint16_t) __attribute__((always_inline));"
c_fn static inline HuffmanCode ConstructHuffmanCode(const uint8_t bits, const uint16_t value) {
  HuffmanCode h;
  h.bits = bits;
  h.value = value;
  return h;
}

c_typedef struct {
  HuffmanCode * * htrees;
  HuffmanCode * codes;
  uint16_t alphabet_size_max;
  uint16_t alphabet_size_limit;
  uint16_t num_htrees;
} HuffmanTreeGroup;

c_typedef enum { BROTLI_STATE_UNINITED, BROTLI_STATE_LARGE_WINDOW_BITS, BROTLI_STATE_INITIALIZE, BROTLI_STATE_METABLOCK_BEGIN, BROTLI_STATE_METABLOCK_HEADER, BROTLI_STATE_METABLOCK_HEADER_2, BROTLI_STATE_CONTEXT_MODES, BROTLI_STATE_COMMAND_BEGIN, BROTLI_STATE_COMMAND_INNER, BROTLI_STATE_COMMAND_POST_DECODE_LITERALS, BROTLI_STATE_COMMAND_POST_WRAP_COPY, BROTLI_STATE_UNCOMPRESSED, BROTLI_STATE_METADATA, BROTLI_STATE_COMMAND_INNER_WRITE, BROTLI_STATE_METABLOCK_DONE, BROTLI_STATE_COMMAND_POST_WRITE_1, BROTLI_STATE_COMMAND_POST_WRITE_2, BROTLI_STATE_BEFORE_COMPRESSED_METABLOCK_HEADER, BROTLI_STATE_HUFFMAN_CODE_0, BROTLI_STATE_HUFFMAN_CODE_1, BROTLI_STATE_HUFFMAN_CODE_2, BROTLI_STATE_HUFFMAN_CODE_3, BROTLI_STATE_CONTEXT_MAP_1, BROTLI_STATE_CONTEXT_MAP_2, BROTLI_STATE_TREE_GROUP, BROTLI_STATE_BEFORE_COMPRESSED_METABLOCK_BODY, BROTLI_STATE_DONE } BrotliRunningState;

c_typedef enum { BROTLI_STATE_METABLOCK_HEADER_NONE, BROTLI_STATE_METABLOCK_HEADER_EMPTY, BROTLI_STATE_METABLOCK_HEADER_NIBBLES, BROTLI_STATE_METABLOCK_HEADER_SIZE, BROTLI_STATE_METABLOCK_HEADER_UNCOMPRESSED, BROTLI_STATE_METABLOCK_HEADER_RESERVED, BROTLI_STATE_METABLOCK_HEADER_BYTES, BROTLI_STATE_METABLOCK_HEADER_METADATA } BrotliRunningMetablockHeaderState;

c_typedef enum { BROTLI_STATE_UNCOMPRESSED_NONE, BROTLI_STATE_UNCOMPRESSED_WRITE } BrotliRunningUncompressedState;

c_typedef enum { BROTLI_STATE_TREE_GROUP_NONE, BROTLI_STATE_TREE_GROUP_LOOP } BrotliRunningTreeGroupState;

c_typedef enum { BROTLI_STATE_CONTEXT_MAP_NONE, BROTLI_STATE_CONTEXT_MAP_READ_PREFIX, BROTLI_STATE_CONTEXT_MAP_HUFFMAN, BROTLI_STATE_CONTEXT_MAP_DECODE, BROTLI_STATE_CONTEXT_MAP_TRANSFORM } BrotliRunningContextMapState;

c_typedef enum { BROTLI_STATE_HUFFMAN_NONE, BROTLI_STATE_HUFFMAN_SIMPLE_SIZE, BROTLI_STATE_HUFFMAN_SIMPLE_READ, BROTLI_STATE_HUFFMAN_SIMPLE_BUILD, BROTLI_STATE_HUFFMAN_COMPLEX, BROTLI_STATE_HUFFMAN_LENGTH_SYMBOLS } BrotliRunningHuffmanState;

c_typedef enum { BROTLI_STATE_DECODE_UINT8_NONE, BROTLI_STATE_DECODE_UINT8_SHORT, BROTLI_STATE_DECODE_UINT8_LONG } BrotliRunningDecodeUint8State;

c_typedef enum { BROTLI_STATE_READ_BLOCK_LENGTH_NONE, BROTLI_STATE_READ_BLOCK_LENGTH_SUFFIX } BrotliRunningReadBlockLengthState;

c_struct BrotliDecoderCompoundDictionary {
  uint8_t num_chunks;
  uint8_t block_bits;
  uint16_t br_index;
  uint32_t total_size;
  uint32_t br_offset;
  uint32_t br_length;
  uint32_t br_copied;
  const uint8_t * chunks[16];
  uint32_t chunk_offsets[16];
  uint8_t block_map[256];
};

c_typedef struct BrotliDecoderCompoundDictionary BrotliDecoderCompoundDictionary;

c_struct BrotliMetablockHeaderArena {
  BrotliRunningTreeGroupState substate_tree_group;
  BrotliRunningContextMapState substate_context_map;
  BrotliRunningHuffmanState substate_huffman;
  uint64_t sub_loop_counter;
  uint64_t repeat_code_len;
  uint64_t prev_code_len;
  uint64_t symbol;
  uint64_t repeat;
  uint64_t space;
  HuffmanCode table[32];
  uint16_t * symbol_lists;
  uint16_t symbols_lists_array[720];
  int next_symbol[32];
  uint8_t code_length_code_lengths[18];
  uint16_t code_length_histo[16];
  int htree_index;
  HuffmanCode * next;
  uint64_t context_index;
  uint64_t max_run_length_prefix;
  uint64_t code;
  HuffmanCode context_map_table[646];
};

c_typedef struct BrotliMetablockHeaderArena BrotliMetablockHeaderArena;

c_struct BrotliMetablockBodyArena {
  uint8_t dist_extra_bits[544];
  uint64_t dist_offset[544];
};

c_typedef struct BrotliMetablockBodyArena BrotliMetablockBodyArena;

c_struct BrotliDecoderStateStruct {
  BrotliRunningState state;
  int loop_counter;
  BrotliBitReader br;
  brotli_alloc_func alloc_func;
  brotli_free_func free_func;
  void * memory_manager_opaque;
  union {
    uint64_t u64;
    uint8_t u8[8];
  } buffer;
  uint64_t buffer_length;
  int pos;
  int max_backward_distance;
  int max_distance;
  int ringbuffer_size;
  int ringbuffer_mask;
  int dist_rb_idx;
  int dist_rb[4];
  int error_code;
  int meta_block_remaining_len;
  uint8_t * ringbuffer;
  uint8_t * ringbuffer_end;
  HuffmanCode * htree_command;
  const uint8_t * context_lookup;
  uint8_t * context_map_slice;
  uint8_t * dist_context_map_slice;
  HuffmanTreeGroup literal_hgroup;
  HuffmanTreeGroup insert_copy_hgroup;
  HuffmanTreeGroup distance_hgroup;
  HuffmanCode * block_type_trees;
  HuffmanCode * block_len_trees;
  int trivial_literal_context;
  int distance_context;
  uint64_t block_length[3];
  uint64_t block_length_index;
  uint64_t num_block_types[3];
  uint64_t block_type_rb[6];
  uint64_t distance_postfix_bits;
  uint64_t num_direct_distance_codes;
  uint64_t num_dist_htrees;
  uint8_t * dist_context_map;
  HuffmanCode * literal_htree;
  size_t rb_roundtrips;
  size_t partial_pos_out;
  uint64_t mtf_upper_bound;
  uint32_t mtf[65];
  int copy_length;
  int distance_code;
  uint8_t dist_htree_index;
  brotli_decoder_metadata_start_func metadata_start_func;
  brotli_decoder_metadata_chunk_func metadata_chunk_func;
  void * metadata_callback_opaque;
  uint64_t used_input;
  BrotliRunningMetablockHeaderState substate_metablock_header;
  BrotliRunningUncompressedState substate_uncompressed;
  BrotliRunningDecodeUint8State substate_decode_uint8;
  BrotliRunningReadBlockLengthState substate_read_block_length;
  int new_ringbuffer_size;
  unsigned int is_last_metablock : 1;
  unsigned int is_uncompressed : 1;
  unsigned int is_metadata : 1;
  unsigned int should_wrap_ringbuffer : 1;
  unsigned int canny_ringbuffer_allocation : 1;
  unsigned int large_window : 1;
  unsigned int window_bits : 6;
  unsigned int size_nibbles : 8;
  uint64_t num_literal_htrees;
  uint8_t * context_map;
  uint8_t * context_modes;
  BrotliSharedDictionary * dictionary;
  BrotliDecoderCompoundDictionary * compound_dictionary;
  uint32_t trivial_literal_contexts[8];
  union {
    BrotliMetablockHeaderArena header;
    BrotliMetablockBodyArena body;
  } arena;
};

c_typedef struct BrotliDecoderStateStruct BrotliDecoderStateInternal;

c_proto int C2L_HIDDEN BrotliDecoderStateInit(BrotliDecoderStateInternal * s, brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque);

c_proto void C2L_HIDDEN BrotliDecoderStateCleanup(BrotliDecoderStateInternal * s);

c_proto void C2L_HIDDEN BrotliDecoderStateMetablockBegin(BrotliDecoderStateInternal * s);

c_proto void C2L_HIDDEN BrotliDecoderStateCleanupAfterMetablock(BrotliDecoderStateInternal * s);

c_proto int C2L_HIDDEN BrotliDecoderHuffmanTreeGroupInit(BrotliDecoderStateInternal * s, HuffmanTreeGroup * group, uint64_t alphabet_size_max, uint64_t alphabet_size_limit, uint64_t ntrees);

c_proto int C2L_HIDDEN BrotliDecoderEnsureStaticInit(void);

c_fn int C2L_HIDDEN BrotliDecoderStateInit(BrotliDecoderStateInternal * s, brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque) {
  if (!BrotliDecoderEnsureStaticInit()) {
    return 0;
  }
  (void)(s);
  ;
  if (!alloc_func) {
    s->alloc_func = BrotliDefaultAllocFunc;
    s->free_func = BrotliDefaultFreeFunc;
    s->memory_manager_opaque = 0;
  } else {
    s->alloc_func = alloc_func;
    s->free_func = free_func;
    s->memory_manager_opaque = opaque;
  }
  s->error_code = 0;
  BrotliInitBitReader(&s->br);
  s->state = BROTLI_STATE_UNINITED;
  s->large_window = 0;
  s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_NONE;
  s->substate_uncompressed = BROTLI_STATE_UNCOMPRESSED_NONE;
  s->substate_decode_uint8 = BROTLI_STATE_DECODE_UINT8_NONE;
  s->substate_read_block_length = BROTLI_STATE_READ_BLOCK_LENGTH_NONE;
  s->buffer_length = 0;
  s->loop_counter = 0;
  s->pos = 0;
  s->rb_roundtrips = 0;
  s->partial_pos_out = 0;
  s->used_input = 0;
  s->block_type_trees = ((void *)0);
  s->block_len_trees = ((void *)0);
  s->ringbuffer = ((void *)0);
  s->ringbuffer_size = 0;
  s->new_ringbuffer_size = 0;
  s->ringbuffer_mask = 0;
  s->context_map = ((void *)0);
  s->context_modes = ((void *)0);
  s->dist_context_map = ((void *)0);
  s->context_map_slice = ((void *)0);
  s->dist_context_map_slice = ((void *)0);
  s->literal_hgroup.codes = ((void *)0);
  s->literal_hgroup.htrees = ((void *)0);
  s->insert_copy_hgroup.codes = ((void *)0);
  s->insert_copy_hgroup.htrees = ((void *)0);
  s->distance_hgroup.codes = ((void *)0);
  s->distance_hgroup.htrees = ((void *)0);
  s->is_last_metablock = 0;
  s->is_uncompressed = 0;
  s->is_metadata = 0;
  s->should_wrap_ringbuffer = 0;
  s->canny_ringbuffer_allocation = 1;
  s->window_bits = 0;
  s->max_distance = 0;
  s->dist_rb[0] = 16;
  s->dist_rb[1] = 15;
  s->dist_rb[2] = 11;
  s->dist_rb[3] = 4;
  s->dist_rb_idx = 0;
  s->block_type_trees = ((void *)0);
  s->block_len_trees = ((void *)0);
  s->mtf_upper_bound = 63;
  s->compound_dictionary = ((void *)0);
  s->dictionary = BrotliSharedDictionaryCreateInstance(alloc_func, free_func, opaque);
  if (!s->dictionary)
    return 0;
  s->metadata_start_func = ((void *)0);
  s->metadata_chunk_func = ((void *)0);
  s->metadata_callback_opaque = 0;
  return 1;
}

c_fn void C2L_HIDDEN BrotliDecoderStateMetablockBegin(BrotliDecoderStateInternal * s) {
  s->meta_block_remaining_len = 0;
  s->block_length[0] = (1U << 24);
  s->block_length[1] = (1U << 24);
  s->block_length[2] = (1U << 24);
  s->num_block_types[0] = 1;
  s->num_block_types[1] = 1;
  s->num_block_types[2] = 1;
  s->block_type_rb[0] = 1;
  s->block_type_rb[1] = 0;
  s->block_type_rb[2] = 1;
  s->block_type_rb[3] = 0;
  s->block_type_rb[4] = 1;
  s->block_type_rb[5] = 0;
  s->context_map = ((void *)0);
  s->context_modes = ((void *)0);
  s->dist_context_map = ((void *)0);
  s->context_map_slice = ((void *)0);
  s->literal_htree = ((void *)0);
  s->dist_context_map_slice = ((void *)0);
  s->dist_htree_index = 0;
  s->context_lookup = ((void *)0);
  s->literal_hgroup.codes = ((void *)0);
  s->literal_hgroup.htrees = ((void *)0);
  s->insert_copy_hgroup.codes = ((void *)0);
  s->insert_copy_hgroup.htrees = ((void *)0);
  s->distance_hgroup.codes = ((void *)0);
  s->distance_hgroup.htrees = ((void *)0);
}

c_fn void C2L_HIDDEN BrotliDecoderStateCleanupAfterMetablock(BrotliDecoderStateInternal * s) {
  {
    s->free_func(s->memory_manager_opaque, s->context_modes);
    s->context_modes = ((void *)0);
  }
  ;
  {
    s->free_func(s->memory_manager_opaque, s->context_map);
    s->context_map = ((void *)0);
  }
  ;
  {
    s->free_func(s->memory_manager_opaque, s->dist_context_map);
    s->dist_context_map = ((void *)0);
  }
  ;
  {
    s->free_func(s->memory_manager_opaque, s->literal_hgroup.htrees);
    s->literal_hgroup.htrees = ((void *)0);
  }
  ;
  {
    s->free_func(s->memory_manager_opaque, s->insert_copy_hgroup.htrees);
    s->insert_copy_hgroup.htrees = ((void *)0);
  }
  ;
  {
    s->free_func(s->memory_manager_opaque, s->distance_hgroup.htrees);
    s->distance_hgroup.htrees = ((void *)0);
  }
  ;
}

c_fn void C2L_HIDDEN BrotliDecoderStateCleanup(BrotliDecoderStateInternal * s) {
  BrotliDecoderStateCleanupAfterMetablock(s);
  (void)(s);
  ;
  {
    s->free_func(s->memory_manager_opaque, s->compound_dictionary);
    s->compound_dictionary = ((void *)0);
  }
  ;
  BrotliSharedDictionaryDestroyInstance(s->dictionary);
  s->dictionary = ((void *)0);
  {
    s->free_func(s->memory_manager_opaque, s->ringbuffer);
    s->ringbuffer = ((void *)0);
  }
  ;
  {
    s->free_func(s->memory_manager_opaque, s->block_type_trees);
    s->block_type_trees = ((void *)0);
  }
  ;
}

c_fn int C2L_HIDDEN BrotliDecoderHuffmanTreeGroupInit(BrotliDecoderStateInternal * s, HuffmanTreeGroup * group, uint64_t alphabet_size_max, uint64_t alphabet_size_limit, uint64_t ntrees) {
  const size_t max_table_size = alphabet_size_limit + 376;
  const size_t code_size = (sizeof(HuffmanCode)) * ntrees * max_table_size;
  const size_t htree_size = (sizeof(HuffmanCode *)) * ntrees;
  HuffmanCode * * p = (HuffmanCode * *)s->alloc_func(s->memory_manager_opaque, code_size + htree_size);
  group->alphabet_size_max = (uint16_t)alphabet_size_max;
  group->alphabet_size_limit = (uint16_t)alphabet_size_limit;
  group->num_htrees = (uint16_t)ntrees;
  group->htrees = p;
  group->codes = p ? (HuffmanCode *)(&p[ntrees]) : ((void *)0);
  return !!p;
}

c_tu_end sourceTU

end Brotli.State
