import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.Decode

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/dec/decode.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef void * (*brotli_alloc_func)(void *, size_t);

c_typedef void (*brotli_free_func)(void *, void *);

c_fwd struct BrotliSharedDictionaryStruct;

c_typedef struct BrotliSharedDictionaryStruct BrotliSharedDictionary;

c_enum BrotliSharedDictionaryType { BROTLI_SHARED_DICTIONARY_RAW = 0, BROTLI_SHARED_DICTIONARY_SERIALIZED = 1 };

c_typedef enum BrotliSharedDictionaryType BrotliSharedDictionaryType;

c_proto int BrotliSharedDictionaryAttach(BrotliSharedDictionary * dict, BrotliSharedDictionaryType type, size_t data_size, const uint8_t * data);

c_fwd struct BrotliDecoderStateStruct;

c_typedef struct BrotliDecoderStateStruct BrotliDecoderState;

c_typedef enum { BROTLI_DECODER_RESULT_ERROR = 0, BROTLI_DECODER_RESULT_SUCCESS = 1, BROTLI_DECODER_RESULT_NEEDS_MORE_INPUT = 2, BROTLI_DECODER_RESULT_NEEDS_MORE_OUTPUT = 3 } BrotliDecoderResult;

c_typedef enum { BROTLI_DECODER_NO_ERROR = 0, BROTLI_DECODER_SUCCESS = 1, BROTLI_DECODER_NEEDS_MORE_INPUT = 2, BROTLI_DECODER_NEEDS_MORE_OUTPUT = 3, BROTLI_DECODER_ERROR_FORMAT_EXUBERANT_NIBBLE = -1, BROTLI_DECODER_ERROR_FORMAT_RESERVED = -2, BROTLI_DECODER_ERROR_FORMAT_EXUBERANT_META_NIBBLE = -3, BROTLI_DECODER_ERROR_FORMAT_SIMPLE_HUFFMAN_ALPHABET = -4, BROTLI_DECODER_ERROR_FORMAT_SIMPLE_HUFFMAN_SAME = -5, BROTLI_DECODER_ERROR_FORMAT_CL_SPACE = -6, BROTLI_DECODER_ERROR_FORMAT_HUFFMAN_SPACE = -7, BROTLI_DECODER_ERROR_FORMAT_CONTEXT_MAP_REPEAT = -8, BROTLI_DECODER_ERROR_FORMAT_BLOCK_LENGTH_1 = -9, BROTLI_DECODER_ERROR_FORMAT_BLOCK_LENGTH_2 = -10, BROTLI_DECODER_ERROR_FORMAT_TRANSFORM = -11, BROTLI_DECODER_ERROR_FORMAT_DICTIONARY = -12, BROTLI_DECODER_ERROR_FORMAT_WINDOW_BITS = -13, BROTLI_DECODER_ERROR_FORMAT_PADDING_1 = -14, BROTLI_DECODER_ERROR_FORMAT_PADDING_2 = -15, BROTLI_DECODER_ERROR_FORMAT_DISTANCE = -16, BROTLI_DECODER_ERROR_FORMAT_BLOCK_SWITCH = -17, BROTLI_DECODER_ERROR_COMPOUND_DICTIONARY = -18, BROTLI_DECODER_ERROR_DICTIONARY_NOT_SET = -19, BROTLI_DECODER_ERROR_INVALID_ARGUMENTS = -20, BROTLI_DECODER_ERROR_ALLOC_CONTEXT_MODES = -21, BROTLI_DECODER_ERROR_ALLOC_TREE_GROUPS = -22, BROTLI_DECODER_ERROR_ALLOC_CONTEXT_MAP = -25, BROTLI_DECODER_ERROR_ALLOC_RING_BUFFER_1 = -26, BROTLI_DECODER_ERROR_ALLOC_RING_BUFFER_2 = -27, BROTLI_DECODER_ERROR_ALLOC_BLOCK_TYPE_TREES = -30, BROTLI_DECODER_ERROR_UNREACHABLE = -31 } BrotliDecoderErrorCode;

c_enum BrotliDecoderParameter { BROTLI_DECODER_PARAM_DISABLE_RING_BUFFER_REALLOCATION = 0, BROTLI_DECODER_PARAM_LARGE_WINDOW = 1 };

c_typedef enum BrotliDecoderParameter BrotliDecoderParameter;

c_proto int BrotliDecoderSetParameter(BrotliDecoderState * state, BrotliDecoderParameter param, uint32_t value);

c_proto int BrotliDecoderAttachDictionary(BrotliDecoderState * state, BrotliSharedDictionaryType type, size_t data_size, const uint8_t * data);

c_proto BrotliDecoderState * BrotliDecoderCreateInstance(brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque);

c_proto void BrotliDecoderDestroyInstance(BrotliDecoderState * state);

c_proto BrotliDecoderResult BrotliDecoderDecompress(size_t encoded_size, const uint8_t * encoded_buffer, size_t * decoded_size, uint8_t * decoded_buffer);

c_proto BrotliDecoderResult BrotliDecoderDecompressStream(BrotliDecoderState * state, size_t * available_in, const uint8_t * * next_in, size_t * available_out, uint8_t * * next_out, size_t * total_out);

c_proto int BrotliDecoderHasMoreOutput(const BrotliDecoderState * state);

c_proto const uint8_t * BrotliDecoderTakeOutput(BrotliDecoderState * state, size_t * size);

c_proto int BrotliDecoderIsUsed(const BrotliDecoderState * state);

c_proto int BrotliDecoderIsFinished(const BrotliDecoderState * state);

c_proto BrotliDecoderErrorCode BrotliDecoderGetErrorCode(const BrotliDecoderState * state);

c_proto const char * BrotliDecoderErrorString(BrotliDecoderErrorCode c);

c_proto uint32_t BrotliDecoderVersion(void);

c_typedef void (*brotli_decoder_metadata_start_func)(void *, size_t);

c_typedef void (*brotli_decoder_metadata_chunk_func)(void *, const uint8_t *, size_t);

c_proto void BrotliDecoderSetMetadataCallbacks(BrotliDecoderState * state, brotli_decoder_metadata_start_func start_func, brotli_decoder_metadata_chunk_func chunk_func, void * opaque);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_typedef struct {
  uint16_t offset;
  uint8_t nbits;
} BrotliPrefixCodeRange;

c_global extern const BrotliPrefixCodeRange _kBrotliPrefixCodeRanges[26];

c_global extern const uint8_t _kBrotliContextLookupTable[2048];

c_struct BrotliDictionary {
  uint8_t size_bits_by_length[32];
  uint32_t offsets_by_length[32];
  size_t data_size;
  const uint8_t * data;
};

c_typedef struct BrotliDictionary BrotliDictionary;

c_struct BrotliTransforms {
  uint16_t prefix_suffix_size;
  const uint8_t * prefix_suffix;
  const uint16_t * prefix_suffix_map;
  uint32_t num_transforms;
  const uint8_t * transforms;
  const uint8_t * params;
  int16_t cutOffTransforms[10];
};

c_typedef struct BrotliTransforms BrotliTransforms;

c_proto int BrotliTransformDictionaryWord(uint8_t * dst, const uint8_t * word, int len, const BrotliTransforms * transforms, int transform_idx);

c_struct BrotliSharedDictionaryStruct {
  uint32_t num_prefix;
  size_t prefix_size[15];
  const uint8_t * prefix[15];
  int context_based;
  uint8_t context_map[64];
  uint8_t num_dictionaries;
  const BrotliDictionary * words[64];
  const BrotliTransforms * transforms[64];
  uint8_t num_word_lists;
  BrotliDictionary * words_instances;
  uint8_t num_transform_lists;
  BrotliTransforms * transforms_instances;
  uint16_t * prefix_suffix_maps;
  brotli_alloc_func alloc_func;
  brotli_free_func free_func;
  void * memory_manager_opaque;
};

c_typedef struct BrotliSharedDictionaryStruct BrotliSharedDictionaryInternal;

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

c_proto void C2L_HIDDEN BrotliBuildCodeLengthsHuffmanTable(HuffmanCode * root_table, const uint8_t *const code_lengths, uint16_t * count);

c_proto uint32_t C2L_HIDDEN BrotliBuildHuffmanTable(HuffmanCode * root_table, int root_bits, const uint16_t *const symbol_lists, uint16_t * count);

c_proto uint32_t C2L_HIDDEN BrotliBuildSimpleHuffmanTable(HuffmanCode * table, int root_bits, uint16_t * symbols, uint32_t num_symbols);

c_typedef struct {
  HuffmanCode * * htrees;
  HuffmanCode * codes;
  uint16_t alphabet_size_max;
  uint16_t alphabet_size_limit;
  uint16_t num_htrees;
} HuffmanTreeGroup;

c_struct CmdLutElement {
  uint8_t insert_len_extra_bits;
  uint8_t copy_len_extra_bits;
  int8_t distance_code;
  uint8_t context;
  uint16_t insert_len_offset;
  uint16_t copy_len_offset;
};

c_typedef struct CmdLutElement CmdLutElement;

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const CmdLutElement kCmdLut[704];
c_pp "#pragma GCC visibility pop"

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
  BrotliSharedDictionaryInternal * dictionary;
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

c_global static const uint64_t kRingBufferWriteAheadSlack = 542;

c_global static const uint8_t kCodeLengthCodeOrder[18] = {
  1, 2, 3, 4, 0, 5, 17, 6,
  16, 7, 8, 9, 10, 11, 12, 13,
  14, 15
};

c_global static const uint8_t kCodeLengthPrefixLength[16] = {
  2, 2, 2, 3, 2, 2, 2, 4,
  2, 2, 2, 3, 2, 2, 2, 4
};

c_global static const uint8_t kCodeLengthPrefixValue[16] = {
  0, 4, 3, 2, 0, 4, 3, 1,
  0, 4, 3, 2, 0, 4, 3, 5
};

c_fn int BrotliDecoderSetParameter(BrotliDecoderStateInternal * state, BrotliDecoderParameter p, uint32_t value) {
  if (state->state != BROTLI_STATE_UNINITED)
    return 0;
  switch (p) {
  case BROTLI_DECODER_PARAM_DISABLE_RING_BUFFER_REALLOCATION:
    state->canny_ringbuffer_allocation = !!value ? 0 : 1;
  return 1;
  case BROTLI_DECODER_PARAM_LARGE_WINDOW:
    state->large_window = (!!(!!value) ? 1 : 0);
  return 1;
  default:
    return 0;
  }
}

c_fn BrotliDecoderState * BrotliDecoderCreateInstance(brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque) {
  BrotliDecoderStateInternal * state = 0;
  if (!alloc_func && !free_func) {
    state = (BrotliDecoderStateInternal *)malloc((sizeof(BrotliDecoderStateInternal)));
  } else
    if (alloc_func && free_func) {
      state = (BrotliDecoderStateInternal *)alloc_func(opaque, (sizeof(BrotliDecoderStateInternal)));
    }
  if (state == 0) {
    (void)(0);
    return 0;
  }
  if (!BrotliDecoderStateInit(state, alloc_func, free_func, opaque)) {
    (void)(0);
    if (!alloc_func && !free_func) {
      free(state);
    } else
      if (alloc_func && free_func) {
        free_func(opaque, state);
      }
    return 0;
  }
  return state;
}

c_fn void BrotliDecoderDestroyInstance(BrotliDecoderStateInternal * state) {
  if (!state) {
    return;
  } else {
    brotli_free_func free_func = state->free_func;
    void * opaque = state->memory_manager_opaque;
    BrotliDecoderStateCleanup(state);
    free_func(opaque, state);
  }
}

c_pp "static BrotliDecoderResult SaveErrorCode(BrotliDecoderStateInternal *, BrotliDecoderErrorCode, size_t) __attribute__((noinline));"
c_fn static BrotliDecoderResult SaveErrorCode(BrotliDecoderStateInternal * s, BrotliDecoderErrorCode e, size_t consumed_input) {
  s->error_code = (int)e;
  s->used_input += consumed_input;
  if ((s->buffer_length != 0) && (s->br.next_in == s->br.last_in)) {
    s->buffer_length = 0;
  }
  switch (e) {
  case BROTLI_DECODER_SUCCESS:
    return BROTLI_DECODER_RESULT_SUCCESS;
  case BROTLI_DECODER_NEEDS_MORE_INPUT:
    return BROTLI_DECODER_RESULT_NEEDS_MORE_INPUT;
  case BROTLI_DECODER_NEEDS_MORE_OUTPUT:
    return BROTLI_DECODER_RESULT_NEEDS_MORE_OUTPUT;
  default:
    return BROTLI_DECODER_RESULT_ERROR;
  }
}

c_fn static BrotliDecoderErrorCode DecodeWindowBits(BrotliDecoderStateInternal * s, BrotliBitReader * br) {
  uint64_t n;
  int large_window = s->large_window;
  s->large_window = 0;
  BrotliTakeBits(br, 1, &n);
  if (n == 0) {
    s->window_bits = 16;
    return BROTLI_DECODER_SUCCESS;
  }
  BrotliTakeBits(br, 3, &n);
  if (n != 0) {
    s->window_bits = (17U + n) & 63U;
    return BROTLI_DECODER_SUCCESS;
  }
  BrotliTakeBits(br, 3, &n);
  if (n == 1) {
    if (large_window) {
      BrotliTakeBits(br, 1, &n);
      if (n == 1) {
        return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_WINDOW_BITS);
      }
      s->large_window = 1;
      return BROTLI_DECODER_SUCCESS;
    } else {
      return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_WINDOW_BITS);
    }
  }
  if (n != 0) {
    s->window_bits = (8U + n) & 63U;
    return BROTLI_DECODER_SUCCESS;
  }
  s->window_bits = 17;
  return BROTLI_DECODER_SUCCESS;
}

c_pp "static inline void memmove16(uint8_t *, uint8_t *) __attribute__((always_inline));"
c_fn static inline void memmove16(uint8_t * dst, uint8_t * src) {
  uint32_t buffer[4];
  memcpy(buffer, src, 16);
  memcpy(dst, buffer, 16);
}

c_pp "static BrotliDecoderErrorCode DecodeVarLenUint8(BrotliDecoderStateInternal *, BrotliBitReader *, uint64_t *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode DecodeVarLenUint8(BrotliDecoderStateInternal * s, BrotliBitReader * br, uint64_t * value) {
  uint64_t bits;
  switch (s->substate_decode_uint8) {
  case BROTLI_STATE_DECODE_UINT8_NONE:
    if ((__builtin_expect(!BrotliSafeReadBits(br, 1, &bits), 0))) {
      return BROTLI_DECODER_NEEDS_MORE_INPUT;
    }
  if (bits == 0) {
    *value = 0;
    return BROTLI_DECODER_SUCCESS;
  }
  case BROTLI_STATE_DECODE_UINT8_SHORT:
    if ((__builtin_expect(!BrotliSafeReadBits(br, 3, &bits), 0))) {
      s->substate_decode_uint8 = BROTLI_STATE_DECODE_UINT8_SHORT;
      return BROTLI_DECODER_NEEDS_MORE_INPUT;
    }
  if (bits == 0) {
    *value = 1;
    s->substate_decode_uint8 = BROTLI_STATE_DECODE_UINT8_NONE;
    return BROTLI_DECODER_SUCCESS;
  }
  *value = bits;
  case BROTLI_STATE_DECODE_UINT8_LONG:
    if ((__builtin_expect(!BrotliSafeReadBits(br, *value, &bits), 0))) {
      s->substate_decode_uint8 = BROTLI_STATE_DECODE_UINT8_LONG;
      return BROTLI_DECODER_NEEDS_MORE_INPUT;
    }
  *value = ((uint64_t)1U << *value) + bits;
  s->substate_decode_uint8 = BROTLI_STATE_DECODE_UINT8_NONE;
  return BROTLI_DECODER_SUCCESS;
  default:
    return ((void)(0), BROTLI_DECODER_ERROR_UNREACHABLE);
  }
}

c_pp "static BrotliDecoderErrorCode DecodeMetaBlockLength(BrotliDecoderStateInternal *, BrotliBitReader *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode DecodeMetaBlockLength(BrotliDecoderStateInternal * s, BrotliBitReader * br) {
  uint64_t bits;
  int i;
  for (; ; ) {
    switch (s->substate_metablock_header) {
    case BROTLI_STATE_METABLOCK_HEADER_NONE:
      if (!BrotliSafeReadBits(br, 1, &bits)) {
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
    s->is_last_metablock = bits ? 1 : 0;
    s->meta_block_remaining_len = 0;
    s->is_uncompressed = 0;
    s->is_metadata = 0;
    if (!s->is_last_metablock) {
      s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_NIBBLES;
      break;
    }
    s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_EMPTY;
    case BROTLI_STATE_METABLOCK_HEADER_EMPTY:
      if (!BrotliSafeReadBits(br, 1, &bits)) {
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
    if (bits) {
      s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_NONE;
      return BROTLI_DECODER_SUCCESS;
    }
    s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_NIBBLES;
    case BROTLI_STATE_METABLOCK_HEADER_NIBBLES:
      if (!BrotliSafeReadBits(br, 2, &bits)) {
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
    s->size_nibbles = (uint8_t)(bits + 4);
    s->loop_counter = 0;
    if (bits == 3) {
      s->is_metadata = 1;
      s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_RESERVED;
      break;
    }
    s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_SIZE;
    case BROTLI_STATE_METABLOCK_HEADER_SIZE:
      i = s->loop_counter;
    for (; i < (int)s->size_nibbles; ++i) {
      if (!BrotliSafeReadBits(br, 4, &bits)) {
        s->loop_counter = i;
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
      if (i + 1 == (int)s->size_nibbles && s->size_nibbles > 4 && bits == 0) {
        return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_EXUBERANT_NIBBLE);
      }
      s->meta_block_remaining_len |= (int)(bits << (i * 4));
    }
    s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_UNCOMPRESSED;
    case BROTLI_STATE_METABLOCK_HEADER_UNCOMPRESSED:
      if (!s->is_last_metablock) {
        if (!BrotliSafeReadBits(br, 1, &bits)) {
          return BROTLI_DECODER_NEEDS_MORE_INPUT;
        }
        s->is_uncompressed = bits ? 1 : 0;
      }
    ++s->meta_block_remaining_len;
    s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_NONE;
    return BROTLI_DECODER_SUCCESS;
    case BROTLI_STATE_METABLOCK_HEADER_RESERVED:
      if (!BrotliSafeReadBits(br, 1, &bits)) {
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
    if (bits != 0) {
      return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_RESERVED);
    }
    s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_BYTES;
    case BROTLI_STATE_METABLOCK_HEADER_BYTES:
      if (!BrotliSafeReadBits(br, 2, &bits)) {
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
    if (bits == 0) {
      s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_NONE;
      return BROTLI_DECODER_SUCCESS;
    }
    s->size_nibbles = (uint8_t)bits;
    s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_METADATA;
    case BROTLI_STATE_METABLOCK_HEADER_METADATA:
      i = s->loop_counter;
    for (; i < (int)s->size_nibbles; ++i) {
      if (!BrotliSafeReadBits(br, 8, &bits)) {
        s->loop_counter = i;
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
      if (i + 1 == (int)s->size_nibbles && s->size_nibbles > 1 && bits == 0) {
        return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_EXUBERANT_META_NIBBLE);
      }
      s->meta_block_remaining_len |= (int)(bits << (i * 8));
    }
    ++s->meta_block_remaining_len;
    s->substate_metablock_header = BROTLI_STATE_METABLOCK_HEADER_NONE;
    return BROTLI_DECODER_SUCCESS;
    default:
      return ((void)(0), BROTLI_DECODER_ERROR_UNREACHABLE);
    }
  }
}

c_pp "static inline uint64_t DecodeSymbol(uint64_t, const HuffmanCode *, BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline uint64_t DecodeSymbol(uint64_t bits, const HuffmanCode * table, BrotliBitReader * br) {
  ;
  table += (bits & 255);
  if ((table->bits) > 8U) {
    uint64_t nbits = (table->bits) - 8U;
    BrotliDropBits(br, 8U);
    table += ((table->value) + ((bits >> 8U) & BitMask(nbits)));
  }
  BrotliDropBits(br, (table->bits));
  return (table->value);
}

c_pp "static inline uint64_t ReadSymbol(const HuffmanCode *, BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline uint64_t ReadSymbol(const HuffmanCode * table, BrotliBitReader * br) {
  return DecodeSymbol(BrotliGet16BitsUnmasked(br), table, br);
}

c_pp "static int SafeDecodeSymbol(const HuffmanCode *, BrotliBitReader *, uint64_t *) __attribute__((noinline));"
c_fn static int SafeDecodeSymbol(const HuffmanCode * table, BrotliBitReader * br, uint64_t * result) {
  uint64_t val;
  uint64_t available_bits = BrotliGetAvailableBits(br);
  ;
  if (available_bits == 0) {
    if ((table->bits) == 0) {
      *result = (table->value);
      return 1;
    }
    return 0;
  }
  val = BrotliGetBitsUnmasked(br);
  table += (val & 255);
  if ((table->bits) <= 8U) {
    if ((table->bits) <= available_bits) {
      BrotliDropBits(br, (table->bits));
      *result = (table->value);
      return 1;
    } else {
      return 0;
    }
  }
  if (available_bits <= 8U) {
    return 0;
  }
  val = (val & BitMask((table->bits))) >> 8U;
  available_bits -= 8U;
  table += ((table->value) + val);
  if (available_bits < (table->bits)) {
    return 0;
  }
  BrotliDropBits(br, 8U + (table->bits));
  *result = (table->value);
  return 1;
}

c_pp "static inline int SafeReadSymbol(const HuffmanCode *, BrotliBitReader *, uint64_t *) __attribute__((always_inline));"
c_fn static inline int SafeReadSymbol(const HuffmanCode * table, BrotliBitReader * br, uint64_t * result) {
  uint64_t val;
  if ((__builtin_expect(!!(BrotliSafeGetBits(br, 15, &val)), 1))) {
    *result = DecodeSymbol(val, table, br);
    return 1;
  }
  return SafeDecodeSymbol(table, br, result);
}

c_pp "static inline void PreloadSymbol(int, const HuffmanCode *, BrotliBitReader *, uint64_t *, uint64_t *) __attribute__((always_inline));"
c_fn static inline void PreloadSymbol(int safe, const HuffmanCode * table, BrotliBitReader * br, uint64_t * bits, uint64_t * value) {
  if (safe) {
    return;
  }
  ;
  table += (BrotliGetBits(br, 8U));
  *bits = (table->bits);
  *value = (table->value);
}

c_pp "static inline uint64_t ReadPreloadedSymbol(const HuffmanCode *, BrotliBitReader *, uint64_t *, uint64_t *) __attribute__((always_inline));"
c_fn static inline uint64_t ReadPreloadedSymbol(const HuffmanCode * table, BrotliBitReader * br, uint64_t * bits, uint64_t * value) {
  uint64_t result = *value;
  if ((__builtin_expect(*bits > 8U, 0))) {
    uint64_t val = BrotliGet16BitsUnmasked(br);
    const HuffmanCode * ext = table + (val & 255) + *value;
    uint64_t mask = BitMask((*bits - 8U));
    ;
    BrotliDropBits(br, 8U);
    ext += ((val >> 8U) & mask);
    BrotliDropBits(br, (ext->bits));
    result = (ext->value);
  } else {
    BrotliDropBits(br, *bits);
  }
  PreloadSymbol(0, table, br, bits, value);
  return result;
}

c_pp "static inline int BrotliCopyPreloadedSymbolsToU8(const HuffmanCode *, BrotliBitReader *, uint64_t *, uint64_t *, uint8_t *, int, const int) __attribute__((always_inline));"
c_fn static inline int BrotliCopyPreloadedSymbolsToU8(const HuffmanCode * table, BrotliBitReader * br, uint64_t * bits, uint64_t * value, uint8_t * ringbuffer, int pos, const int limit) {
  const int kMaximalOverread = 4;
  int pos_limit = limit;
  int copies = 0;
  int64_t new_lim = br->guard_in - br->next_in;
  if (new_lim <= 0) {
    pos_limit = 0;
  } else
    if (new_lim <= (9223372036854775807L) / 8) {
      new_lim *= 8;
      new_lim /= 15;
      if ((new_lim - kMaximalOverread) <= limit) {
        pos_limit = (int)(new_lim - kMaximalOverread);
      }
    }
  if (pos_limit < 0) {
    pos_limit = 0;
  }
  copies = pos_limit;
  pos_limit += pos;
  for (; pos < pos_limit; pos++) {
    ;
    ringbuffer[pos] = (uint8_t)ReadPreloadedSymbol(table, br, bits, value);
    ;
  }
  while (BrotliCheckInputAmount(br) && copies < limit) {
    ringbuffer[pos] = (uint8_t)ReadPreloadedSymbol(table, br, bits, value);
    ;
    pos++;
    copies++;
  }
  return copies;
}

c_pp "static inline uint64_t Log2Floor(uint64_t) __attribute__((always_inline));"
c_fn static inline uint64_t Log2Floor(uint64_t x) {
  uint64_t result = 0;
  while (x) {
    x >>= 1;
    ++result;
  }
  return result;
}

c_fn static BrotliDecoderErrorCode ReadSimpleHuffmanSymbols(uint64_t alphabet_size_max, uint64_t alphabet_size_limit, BrotliDecoderStateInternal * s) {
  BrotliBitReader * br = &s->br;
  BrotliMetablockHeaderArena * h = &s->arena.header;
  uint64_t max_bits = Log2Floor(alphabet_size_max - 1);
  uint64_t i = h->sub_loop_counter;
  uint64_t num_symbols = h->symbol;
  while (i <= num_symbols) {
    uint64_t v;
    if ((__builtin_expect(!BrotliSafeReadBits(br, max_bits, &v), 0))) {
      h->sub_loop_counter = i;
      h->substate_huffman = BROTLI_STATE_HUFFMAN_SIMPLE_READ;
      return BROTLI_DECODER_NEEDS_MORE_INPUT;
    }
    if (v >= alphabet_size_limit) {
      return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_SIMPLE_HUFFMAN_ALPHABET);
    }
    h->symbols_lists_array[i] = (uint16_t)v;
    ;
    ++i;
  }
  for (i = 0; i < num_symbols; ++i) {
    uint64_t k = i + 1;
    for (; k <= num_symbols; ++k) {
      if (h->symbols_lists_array[i] == h->symbols_lists_array[k]) {
        return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_SIMPLE_HUFFMAN_SAME);
      }
    }
  }
  return BROTLI_DECODER_SUCCESS;
}

c_pp "static inline void ProcessSingleCodeLength(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint16_t *, uint16_t *, int *) __attribute__((always_inline));"
c_fn static inline void ProcessSingleCodeLength(uint64_t code_len, uint64_t * symbol, uint64_t * repeat, uint64_t * space, uint64_t * prev_code_len, uint16_t * symbol_lists, uint16_t * code_length_histo, int * next_symbol) {
  *repeat = 0;
  if (code_len != 0) {
    symbol_lists[next_symbol[code_len]] = (uint16_t)(*symbol);
    next_symbol[code_len] = (int)(*symbol);
    *prev_code_len = code_len;
    *space -= 32768U >> code_len;
    code_length_histo[code_len]++;
    ;
  }
  (*symbol)++;
}

c_pp "static inline void ProcessRepeatedCodeLength(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint16_t *, uint16_t *, int *) __attribute__((always_inline));"
c_fn static inline void ProcessRepeatedCodeLength(uint64_t code_len, uint64_t repeat_delta, uint64_t alphabet_size, uint64_t * symbol, uint64_t * repeat, uint64_t * space, uint64_t * prev_code_len, uint64_t * repeat_code_len, uint16_t * symbol_lists, uint16_t * code_length_histo, int * next_symbol) {
  uint64_t old_repeat;
  uint64_t extra_bits = 3;
  uint64_t new_len = 0;
  if (code_len == 16) {
    new_len = *prev_code_len;
    extra_bits = 2;
  }
  if (*repeat_code_len != new_len) {
    *repeat = 0;
    *repeat_code_len = new_len;
  }
  old_repeat = *repeat;
  if (*repeat > 0) {
    *repeat -= 2;
    *repeat <<= extra_bits;
  }
  *repeat += repeat_delta + 3U;
  repeat_delta = *repeat - old_repeat;
  if (*symbol + repeat_delta > alphabet_size) {
    (void)(0);
    *symbol = alphabet_size;
    *space = 1048575;
    return;
  }
  ;
  if (*repeat_code_len != 0) {
    uint64_t last = *symbol + repeat_delta;
    int next = next_symbol[*repeat_code_len];
    do {
      symbol_lists[next] = (uint16_t)*symbol;
      next = (int)*symbol;
    } while (++(*symbol) != last);
    next_symbol[*repeat_code_len] = next;
    *space -= repeat_delta << (15 - *repeat_code_len);
    code_length_histo[*repeat_code_len] = (uint16_t)(code_length_histo[*repeat_code_len] + repeat_delta);
  } else {
    *symbol += repeat_delta;
  }
}

c_fn static BrotliDecoderErrorCode ReadSymbolCodeLengths(uint64_t alphabet_size, BrotliDecoderStateInternal * s) {
  BrotliBitReader * br = &s->br;
  BrotliMetablockHeaderArena * h = &s->arena.header;
  uint64_t symbol = h->symbol;
  uint64_t repeat = h->repeat;
  uint64_t space = h->space;
  uint64_t prev_code_len = h->prev_code_len;
  uint64_t repeat_code_len = h->repeat_code_len;
  uint16_t * symbol_lists = h->symbol_lists;
  uint16_t * code_length_histo = h->code_length_histo;
  int * next_symbol = h->next_symbol;
  if (!BrotliWarmupBitReader(br)) {
    return BROTLI_DECODER_NEEDS_MORE_INPUT;
  }
  while (symbol < alphabet_size && space > 0) {
    const HuffmanCode * p = h->table;
    uint64_t code_len;
    ;
    if (!BrotliCheckInputAmount(br)) {
      h->symbol = symbol;
      h->repeat = repeat;
      h->prev_code_len = prev_code_len;
      h->repeat_code_len = repeat_code_len;
      h->space = space;
      return BROTLI_DECODER_NEEDS_MORE_INPUT;
    }
    BrotliFillBitWindow16(br);
    p += (BrotliGetBitsUnmasked(br) & BitMask(5));
    BrotliDropBits(br, (p->bits));
    code_len = (p->value);
    if (code_len < 16) {
      ProcessSingleCodeLength(code_len, &symbol, &repeat, &space, &prev_code_len, symbol_lists, code_length_histo, next_symbol);
    } else {
      uint64_t extra_bits = (code_len == 16) ? 2 : 3;
      uint64_t repeat_delta = BrotliGetBitsUnmasked(br) & BitMask(extra_bits);
      BrotliDropBits(br, extra_bits);
      ProcessRepeatedCodeLength(code_len, repeat_delta, alphabet_size, &symbol, &repeat, &space, &prev_code_len, &repeat_code_len, symbol_lists, code_length_histo, next_symbol);
    }
  }
  h->space = space;
  return BROTLI_DECODER_SUCCESS;
}

c_fn static BrotliDecoderErrorCode SafeReadSymbolCodeLengths(uint64_t alphabet_size, BrotliDecoderStateInternal * s) {
  BrotliBitReader * br = &s->br;
  BrotliMetablockHeaderArena * h = &s->arena.header;
  int get_byte = 0;
  while (h->symbol < alphabet_size && h->space > 0) {
    const HuffmanCode * p = h->table;
    uint64_t code_len;
    uint64_t available_bits;
    uint64_t bits = 0;
    ;
    if (get_byte && !BrotliPullByte(br))
      return BROTLI_DECODER_NEEDS_MORE_INPUT;
    get_byte = 0;
    available_bits = BrotliGetAvailableBits(br);
    if (available_bits != 0) {
      bits = (uint32_t)BrotliGetBitsUnmasked(br);
    }
    p += (bits & BitMask(5));
    if ((p->bits) > available_bits) {
      get_byte = 1;
      continue;
    }
    code_len = (p->value);
    if (code_len < 16) {
      BrotliDropBits(br, (p->bits));
      ProcessSingleCodeLength(code_len, &h->symbol, &h->repeat, &h->space, &h->prev_code_len, h->symbol_lists, h->code_length_histo, h->next_symbol);
    } else {
      uint64_t extra_bits = code_len - 14U;
      uint64_t repeat_delta = (bits >> (p->bits)) & BitMask(extra_bits);
      if (available_bits < (p->bits) + extra_bits) {
        get_byte = 1;
        continue;
      }
      BrotliDropBits(br, (p->bits) + extra_bits);
      ProcessRepeatedCodeLength(code_len, repeat_delta, alphabet_size, &h->symbol, &h->repeat, &h->space, &h->prev_code_len, &h->repeat_code_len, h->symbol_lists, h->code_length_histo, h->next_symbol);
    }
  }
  return BROTLI_DECODER_SUCCESS;
}

c_fn static BrotliDecoderErrorCode ReadCodeLengthCodeLengths(BrotliDecoderStateInternal * s) {
  BrotliBitReader * br = &s->br;
  BrotliMetablockHeaderArena * h = &s->arena.header;
  uint64_t num_codes = h->repeat;
  uint64_t space = h->space;
  uint64_t i = h->sub_loop_counter;
  for (; i < (17 + 1); ++i) {
    const uint8_t code_len_idx = kCodeLengthCodeOrder[i];
    uint64_t ix;
    uint64_t v;
    if ((__builtin_expect(!BrotliSafeGetBits(br, 4, &ix), 0))) {
      uint64_t available_bits = BrotliGetAvailableBits(br);
      if (available_bits != 0) {
        ix = BrotliGetBitsUnmasked(br) & 15;
      } else {
        ix = 0;
      }
      if (kCodeLengthPrefixLength[ix] > available_bits) {
        h->sub_loop_counter = i;
        h->repeat = num_codes;
        h->space = space;
        h->substate_huffman = BROTLI_STATE_HUFFMAN_COMPLEX;
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
    }
    v = kCodeLengthPrefixValue[ix];
    BrotliDropBits(br, kCodeLengthPrefixLength[ix]);
    h->code_length_code_lengths[code_len_idx] = (uint8_t)v;
    ;
    if (v != 0) {
      space = space - (32U >> v);
      ++num_codes;
      ++h->code_length_histo[v];
      if (space - 1U >= 32U) {
        break;
      }
    }
  }
  if (!(num_codes == 1 || space == 0)) {
    return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_CL_SPACE);
  }
  return BROTLI_DECODER_SUCCESS;
}

c_fn static BrotliDecoderErrorCode ReadHuffmanCode(uint64_t alphabet_size_max, uint64_t alphabet_size_limit, HuffmanCode * table, uint64_t * opt_table_size, BrotliDecoderStateInternal * s) {
  BrotliBitReader * br = &s->br;
  BrotliMetablockHeaderArena * h = &s->arena.header;
  for (; ; ) {
    switch (h->substate_huffman) {
    case BROTLI_STATE_HUFFMAN_NONE:
      if (!BrotliSafeReadBits(br, 2, &h->sub_loop_counter)) {
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
    ;
    if (h->sub_loop_counter != 1) {
      h->space = 32;
      h->repeat = 0;
      memset(&h->code_length_histo[0], 0, (sizeof((h->code_length_histo[0]))) * (5 + 1));
      memset(&h->code_length_code_lengths[0], 0, (sizeof((h->code_length_code_lengths))));
      h->substate_huffman = BROTLI_STATE_HUFFMAN_COMPLEX;
      continue;
    }
    case BROTLI_STATE_HUFFMAN_SIMPLE_SIZE:
      if (!BrotliSafeReadBits(br, 2, &h->symbol)) {
        h->substate_huffman = BROTLI_STATE_HUFFMAN_SIMPLE_SIZE;
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
    h->sub_loop_counter = 0;
    case BROTLI_STATE_HUFFMAN_SIMPLE_READ:
      {
        BrotliDecoderErrorCode result = ReadSimpleHuffmanSymbols(alphabet_size_max, alphabet_size_limit, s);
        if (result != BROTLI_DECODER_SUCCESS) {
          return result;
        }
      }
    case BROTLI_STATE_HUFFMAN_SIMPLE_BUILD:
      {
        uint64_t table_size;
        if (h->symbol == 3) {
          uint64_t bits;
          if (!BrotliSafeReadBits(br, 1, &bits)) {
            h->substate_huffman = BROTLI_STATE_HUFFMAN_SIMPLE_BUILD;
            return BROTLI_DECODER_NEEDS_MORE_INPUT;
          }
          h->symbol += bits;
        }
        ;
        table_size = BrotliBuildSimpleHuffmanTable(table, 8U, h->symbols_lists_array, (uint32_t)h->symbol);
        if (opt_table_size) {
          *opt_table_size = table_size;
        }
        h->substate_huffman = BROTLI_STATE_HUFFMAN_NONE;
        return BROTLI_DECODER_SUCCESS;
      }
    case BROTLI_STATE_HUFFMAN_COMPLEX:
      {
        uint64_t i;
        BrotliDecoderErrorCode result = ReadCodeLengthCodeLengths(s);
        if (result != BROTLI_DECODER_SUCCESS) {
          return result;
        }
        BrotliBuildCodeLengthsHuffmanTable(h->table, h->code_length_code_lengths, h->code_length_histo);
        memset(&h->code_length_histo[0], 0, (sizeof((h->code_length_histo))));
        for (i = 0; i <= 15; ++i) {
          h->next_symbol[i] = (int)i - (15 + 1);
          h->symbol_lists[h->next_symbol[i]] = 65535;
        }
        h->symbol = 0;
        h->prev_code_len = 8;
        h->repeat = 0;
        h->repeat_code_len = 0;
        h->space = 32768;
        h->substate_huffman = BROTLI_STATE_HUFFMAN_LENGTH_SYMBOLS;
      }
    case BROTLI_STATE_HUFFMAN_LENGTH_SYMBOLS:
      {
        uint64_t table_size;
        BrotliDecoderErrorCode result = ReadSymbolCodeLengths(alphabet_size_limit, s);
        if (result == BROTLI_DECODER_NEEDS_MORE_INPUT) {
          result = SafeReadSymbolCodeLengths(alphabet_size_limit, s);
        }
        if (result != BROTLI_DECODER_SUCCESS) {
          return result;
        }
        if (h->space != 0) {
          ;
          return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_HUFFMAN_SPACE);
        }
        table_size = BrotliBuildHuffmanTable(table, 8U, h->symbol_lists, h->code_length_histo);
        if (opt_table_size) {
          *opt_table_size = table_size;
        }
        h->substate_huffman = BROTLI_STATE_HUFFMAN_NONE;
        return BROTLI_DECODER_SUCCESS;
      }
    default:
      return ((void)(0), BROTLI_DECODER_ERROR_UNREACHABLE);
    }
  }
}

c_pp "static inline uint64_t ReadBlockLength(const HuffmanCode *, BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline uint64_t ReadBlockLength(const HuffmanCode * table, BrotliBitReader * br) {
  uint64_t code;
  uint64_t nbits;
  code = ReadSymbol(table, br);
  nbits = _kBrotliPrefixCodeRanges[code].nbits;
  return _kBrotliPrefixCodeRanges[code].offset + BrotliReadBits24(br, nbits);
}

c_pp "static inline int SafeReadBlockLength(BrotliDecoderStateInternal *, uint64_t *, const HuffmanCode *, BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline int SafeReadBlockLength(BrotliDecoderStateInternal * s, uint64_t * result, const HuffmanCode * table, BrotliBitReader * br) {
  uint64_t index;
  if (s->substate_read_block_length == BROTLI_STATE_READ_BLOCK_LENGTH_NONE) {
    if (!SafeReadSymbol(table, br, &index)) {
      return 0;
    }
  } else {
    index = s->block_length_index;
  }
  {
    uint64_t bits;
    uint64_t nbits = _kBrotliPrefixCodeRanges[index].nbits;
    uint64_t offset = _kBrotliPrefixCodeRanges[index].offset;
    if (!BrotliSafeReadBits(br, nbits, &bits)) {
      s->block_length_index = index;
      s->substate_read_block_length = BROTLI_STATE_READ_BLOCK_LENGTH_SUFFIX;
      return 0;
    }
    *result = offset + bits;
    s->substate_read_block_length = BROTLI_STATE_READ_BLOCK_LENGTH_NONE;
    return 1;
  }
}

c_pp "static void InverseMoveToFrontTransform(uint8_t *, uint64_t, BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static void InverseMoveToFrontTransform(uint8_t * v, uint64_t v_len, BrotliDecoderStateInternal * state) {
  uint64_t i = 1;
  uint64_t upper_bound = state->mtf_upper_bound;
  uint32_t * mtf = &state->mtf[1];
  uint8_t * mtf_u8 = (uint8_t *)mtf;
  const uint8_t b0123[4] = { 0, 1, 2, 3 };
  uint32_t pattern;
  memcpy(&pattern, &b0123, 4);
  mtf[0] = pattern;
  do {
    pattern += 67372036;
    mtf[i] = pattern;
    i++;
  } while (i <= upper_bound);
  upper_bound = 0;
  for (i = 0; i < v_len; ++i) {
    int index = v[i];
    uint8_t value = mtf_u8[index];
    upper_bound |= v[i];
    v[i] = value;
    mtf_u8[-1] = value;
    do {
      index.-;
      mtf_u8[index + 1] = mtf_u8[index];
    } while (index >= 0);
  }
  state->mtf_upper_bound = upper_bound >> 2;
}

c_fn static BrotliDecoderErrorCode HuffmanTreeGroupDecode(HuffmanTreeGroup * group, BrotliDecoderStateInternal * s) {
  BrotliMetablockHeaderArena * h = &s->arena.header;
  if (h->substate_tree_group != BROTLI_STATE_TREE_GROUP_LOOP) {
    h->next = group->codes;
    h->htree_index = 0;
    h->substate_tree_group = BROTLI_STATE_TREE_GROUP_LOOP;
  }
  while (h->htree_index < group->num_htrees) {
    uint64_t table_size;
    BrotliDecoderErrorCode result = ReadHuffmanCode(group->alphabet_size_max, group->alphabet_size_limit, h->next, &table_size, s);
    if (result != BROTLI_DECODER_SUCCESS)
      return result;
    group->htrees[h->htree_index] = h->next;
    h->next += table_size;
    ++h->htree_index;
  }
  h->substate_tree_group = BROTLI_STATE_TREE_GROUP_NONE;
  return BROTLI_DECODER_SUCCESS;
}

c_fn static BrotliDecoderErrorCode DecodeContextMap(uint64_t context_map_size, uint64_t * num_htrees, uint8_t * * context_map_arg, BrotliDecoderStateInternal * s) {
  BrotliBitReader * br = &s->br;
  BrotliDecoderErrorCode result = BROTLI_DECODER_SUCCESS;
  BrotliMetablockHeaderArena * h = &s->arena.header;
  switch ((int)h->substate_context_map) {
  case BROTLI_STATE_CONTEXT_MAP_NONE:
    result = DecodeVarLenUint8(s, br, num_htrees);
  if (result != BROTLI_DECODER_SUCCESS) {
    return result;
  }
  (*num_htrees)++;
  h->context_index = 0;
  ;
  ;
  *context_map_arg = (uint8_t *)s->alloc_func(s->memory_manager_opaque, (size_t)context_map_size);
  if (*context_map_arg == 0) {
    return ((void)(0), BROTLI_DECODER_ERROR_ALLOC_CONTEXT_MAP);
  }
  if (*num_htrees <= 1) {
    memset(*context_map_arg, 0, (size_t)context_map_size);
    return BROTLI_DECODER_SUCCESS;
  }
  h->substate_context_map = BROTLI_STATE_CONTEXT_MAP_READ_PREFIX;
  case BROTLI_STATE_CONTEXT_MAP_READ_PREFIX:
    {
      uint64_t bits;
      if (!BrotliSafeGetBits(br, 5, &bits)) {
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
      if ((bits & 1) != 0) {
        h->max_run_length_prefix = (bits >> 1) + 1;
        BrotliDropBits(br, 5);
      } else {
        h->max_run_length_prefix = 0;
        BrotliDropBits(br, 1);
      }
      ;
      h->substate_context_map = BROTLI_STATE_CONTEXT_MAP_HUFFMAN;
    }
  case BROTLI_STATE_CONTEXT_MAP_HUFFMAN:
    {
      uint64_t alphabet_size = *num_htrees + h->max_run_length_prefix;
      result = ReadHuffmanCode(alphabet_size, alphabet_size, h->context_map_table, ((void *)0), s);
      if (result != BROTLI_DECODER_SUCCESS)
        return result;
      h->code = 65535;
      h->substate_context_map = BROTLI_STATE_CONTEXT_MAP_DECODE;
    }
  case BROTLI_STATE_CONTEXT_MAP_DECODE:
    {
      uint64_t context_index = h->context_index;
      uint64_t max_run_length_prefix = h->max_run_length_prefix;
      uint8_t * context_map = *context_map_arg;
      uint64_t code = h->code;
      int skip_preamble = (code != 65535);
      while (context_index < context_map_size || skip_preamble) {
        if (!skip_preamble) {
          if (!SafeReadSymbol(h->context_map_table, br, &code)) {
            h->code = 65535;
            h->context_index = context_index;
            return BROTLI_DECODER_NEEDS_MORE_INPUT;
          }
          ;
          if (code == 0) {
            context_map[context_index++] = 0;
            continue;
          }
          if (code > max_run_length_prefix) {
            context_map[context_index++] = (uint8_t)(code - max_run_length_prefix);
            continue;
          }
        } else {
          skip_preamble = 0;
        }
        {
          uint64_t reps;
          if (!BrotliSafeReadBits(br, code, &reps)) {
            h->code = code;
            h->context_index = context_index;
            return BROTLI_DECODER_NEEDS_MORE_INPUT;
          }
          reps += (uint64_t)1U << code;
          ;
          if (context_index + reps > context_map_size) {
            return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_CONTEXT_MAP_REPEAT);
          }
          do {
            context_map[context_index++] = 0;
          } while (.-reps);
        }
      }
    }
  case BROTLI_STATE_CONTEXT_MAP_TRANSFORM:
    {
      uint64_t bits;
      if (!BrotliSafeReadBits(br, 1, &bits)) {
        h->substate_context_map = BROTLI_STATE_CONTEXT_MAP_TRANSFORM;
        return BROTLI_DECODER_NEEDS_MORE_INPUT;
      }
      if (bits != 0) {
        InverseMoveToFrontTransform(*context_map_arg, context_map_size, s);
      }
      h->substate_context_map = BROTLI_STATE_CONTEXT_MAP_NONE;
      return BROTLI_DECODER_SUCCESS;
    }
  default:
    return ((void)(0), BROTLI_DECODER_ERROR_UNREACHABLE);
  }
}

c_pp "static inline BrotliDecoderErrorCode DecodeBlockTypeAndLength(int, BrotliDecoderStateInternal *, int) __attribute__((always_inline));"
c_fn static inline BrotliDecoderErrorCode DecodeBlockTypeAndLength(int safe, BrotliDecoderStateInternal * s, int tree_type) {
  uint64_t max_block_type = s->num_block_types[tree_type];
  const HuffmanCode * type_tree = &s->block_type_trees[tree_type * 632];
  const HuffmanCode * len_tree = &s->block_len_trees[tree_type * 396];
  BrotliBitReader * br = &s->br;
  uint64_t * ringbuffer = &s->block_type_rb[tree_type * 2];
  uint64_t block_type;
  if (max_block_type <= 1) {
    return BROTLI_DECODER_ERROR_FORMAT_BLOCK_SWITCH;
  }
  if (!safe) {
    block_type = ReadSymbol(type_tree, br);
    s->block_length[tree_type] = ReadBlockLength(len_tree, br);
  } else {
    BrotliBitReaderState memento;
    BrotliBitReaderSaveState(br, &memento);
    if (!SafeReadSymbol(type_tree, br, &block_type)) {
      return BROTLI_DECODER_NEEDS_MORE_INPUT;
    }
    if (!SafeReadBlockLength(s, &s->block_length[tree_type], len_tree, br)) {
      s->substate_read_block_length = BROTLI_STATE_READ_BLOCK_LENGTH_NONE;
      BrotliBitReaderRestoreState(br, &memento);
      return BROTLI_DECODER_NEEDS_MORE_INPUT;
    }
  }
  if (block_type == 1) {
    block_type = ringbuffer[1] + 1;
  } else
    if (block_type == 0) {
      block_type = ringbuffer[0];
    } else {
      block_type -= 2;
    }
  if (block_type >= max_block_type) {
    block_type -= max_block_type;
  }
  ringbuffer[0] = ringbuffer[1];
  ringbuffer[1] = block_type;
  return BROTLI_DECODER_SUCCESS;
}

c_pp "static inline void DetectTrivialLiteralBlockTypes(BrotliDecoderStateInternal *) __attribute__((always_inline));"
c_fn static inline void DetectTrivialLiteralBlockTypes(BrotliDecoderStateInternal * s) {
  size_t i;
  for (i = 0; i < 8; ++i)
    s->trivial_literal_contexts[i] = 0;
  for (i = 0; i < s->num_block_types[0]; i++) {
    size_t offset = i << 6;
    size_t error = 0;
    size_t sample = s->context_map[offset];
    size_t j;
    for (j = 0; j < (1U << 6); ) {
      {
        {
          error |= s->context_map[offset + j++] ^ sample;
        }
        ;
        {
          error |= s->context_map[offset + j++] ^ sample;
        }
        ;
        {
          error |= s->context_map[offset + j++] ^ sample;
        }
        ;
        {
          error |= s->context_map[offset + j++] ^ sample;
        }
        ;
      }
    }
    if (error == 0) {
      s->trivial_literal_contexts[i >> 5] |= 1U << (i & 31);
    }
  }
}

c_pp "static inline void PrepareLiteralDecoding(BrotliDecoderStateInternal *) __attribute__((always_inline));"
c_fn static inline void PrepareLiteralDecoding(BrotliDecoderStateInternal * s) {
  uint8_t context_mode;
  size_t trivial;
  uint64_t block_type = s->block_type_rb[1];
  uint64_t context_offset = block_type << 6;
  s->context_map_slice = s->context_map + context_offset;
  trivial = s->trivial_literal_contexts[block_type >> 5];
  s->trivial_literal_context = (trivial >> (block_type & 31)) & 1;
  s->literal_htree = s->literal_hgroup.htrees[s->context_map_slice[0]];
  context_mode = s->context_modes[block_type] & 3;
  s->context_lookup = (&_kBrotliContextLookupTable[(context_mode) << 9]);
}

c_pp "static inline BrotliDecoderErrorCode DecodeLiteralBlockSwitchInternal(int, BrotliDecoderStateInternal *) __attribute__((always_inline));"
c_fn static inline BrotliDecoderErrorCode DecodeLiteralBlockSwitchInternal(int safe, BrotliDecoderStateInternal * s) {
  BrotliDecoderErrorCode result = DecodeBlockTypeAndLength(safe, s, 0);
  if (result != BROTLI_DECODER_SUCCESS) {
    return result;
  }
  PrepareLiteralDecoding(s);
  return BROTLI_DECODER_SUCCESS;
}

c_pp "static BrotliDecoderErrorCode DecodeLiteralBlockSwitch(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode DecodeLiteralBlockSwitch(BrotliDecoderStateInternal * s) {
  return DecodeLiteralBlockSwitchInternal(0, s);
}

c_pp "static BrotliDecoderErrorCode SafeDecodeLiteralBlockSwitch(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode SafeDecodeLiteralBlockSwitch(BrotliDecoderStateInternal * s) {
  return DecodeLiteralBlockSwitchInternal(1, s);
}

c_pp "static inline BrotliDecoderErrorCode DecodeCommandBlockSwitchInternal(int, BrotliDecoderStateInternal *) __attribute__((always_inline));"
c_fn static inline BrotliDecoderErrorCode DecodeCommandBlockSwitchInternal(int safe, BrotliDecoderStateInternal * s) {
  BrotliDecoderErrorCode result = DecodeBlockTypeAndLength(safe, s, 1);
  if (result != BROTLI_DECODER_SUCCESS) {
    return result;
  }
  s->htree_command = s->insert_copy_hgroup.htrees[s->block_type_rb[3]];
  return BROTLI_DECODER_SUCCESS;
}

c_pp "static BrotliDecoderErrorCode DecodeCommandBlockSwitch(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode DecodeCommandBlockSwitch(BrotliDecoderStateInternal * s) {
  return DecodeCommandBlockSwitchInternal(0, s);
}

c_pp "static BrotliDecoderErrorCode SafeDecodeCommandBlockSwitch(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode SafeDecodeCommandBlockSwitch(BrotliDecoderStateInternal * s) {
  return DecodeCommandBlockSwitchInternal(1, s);
}

c_pp "static inline BrotliDecoderErrorCode DecodeDistanceBlockSwitchInternal(int, BrotliDecoderStateInternal *) __attribute__((always_inline));"
c_fn static inline BrotliDecoderErrorCode DecodeDistanceBlockSwitchInternal(int safe, BrotliDecoderStateInternal * s) {
  BrotliDecoderErrorCode result = DecodeBlockTypeAndLength(safe, s, 2);
  if (result != BROTLI_DECODER_SUCCESS) {
    return result;
  }
  s->dist_context_map_slice = s->dist_context_map + (s->block_type_rb[5] << 2);
  s->dist_htree_index = s->dist_context_map_slice[s->distance_context];
  return BROTLI_DECODER_SUCCESS;
}

c_pp "static BrotliDecoderErrorCode DecodeDistanceBlockSwitch(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode DecodeDistanceBlockSwitch(BrotliDecoderStateInternal * s) {
  return DecodeDistanceBlockSwitchInternal(0, s);
}

c_pp "static BrotliDecoderErrorCode SafeDecodeDistanceBlockSwitch(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode SafeDecodeDistanceBlockSwitch(BrotliDecoderStateInternal * s) {
  return DecodeDistanceBlockSwitchInternal(1, s);
}

c_fn static size_t UnwrittenBytes(const BrotliDecoderStateInternal * s, int wrap) {
  size_t pos = wrap && s->pos > s->ringbuffer_size ? (size_t)s->ringbuffer_size : (size_t)(s->pos);
  size_t partial_pos_rb = (s->rb_roundtrips * (size_t)s->ringbuffer_size) + pos;
  return partial_pos_rb - s->partial_pos_out;
}

c_pp "static BrotliDecoderErrorCode WriteRingBuffer(BrotliDecoderStateInternal *, size_t *, uint8_t **, size_t *, int) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode WriteRingBuffer(BrotliDecoderStateInternal * s, size_t * available_out, uint8_t * * next_out, size_t * total_out, int force) {
  uint8_t * start = s->ringbuffer + (s->partial_pos_out & (size_t)s->ringbuffer_mask);
  size_t to_write = UnwrittenBytes(s, 1);
  size_t num_written = *available_out;
  if (num_written > to_write) {
    num_written = to_write;
  }
  if (s->meta_block_remaining_len < 0) {
    return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_BLOCK_LENGTH_1);
  }
  if (next_out && !*next_out) {
    *next_out = start;
  } else {
    if (next_out) {
      memcpy(*next_out, start, num_written);
      *next_out += num_written;
    }
  }
  *available_out -= num_written;
  ;
  ;
  s->partial_pos_out += num_written;
  if (total_out) {
    *total_out = s->partial_pos_out;
  }
  if (num_written < to_write) {
    if (s->ringbuffer_size == (1 << s->window_bits) || force) {
      return BROTLI_DECODER_NEEDS_MORE_OUTPUT;
    } else {
      return BROTLI_DECODER_SUCCESS;
    }
  }
  if (s->ringbuffer_size == (1 << s->window_bits) && s->pos >= s->ringbuffer_size) {
    s->pos -= s->ringbuffer_size;
    s->rb_roundtrips++;
    s->should_wrap_ringbuffer = (size_t)s->pos != 0 ? 1 : 0;
  }
  return BROTLI_DECODER_SUCCESS;
}

c_pp "static void WrapRingBuffer(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static void WrapRingBuffer(BrotliDecoderStateInternal * s) {
  if (s->should_wrap_ringbuffer) {
    memcpy(s->ringbuffer, s->ringbuffer_end, (size_t)s->pos);
    s->should_wrap_ringbuffer = 0;
  }
}

c_pp "static int BrotliEnsureRingBuffer(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static int BrotliEnsureRingBuffer(BrotliDecoderStateInternal * s) {
  uint8_t * old_ringbuffer = s->ringbuffer;
  if (s->ringbuffer_size == s->new_ringbuffer_size) {
    return 1;
  }
  s->ringbuffer = (uint8_t *)s->alloc_func(s->memory_manager_opaque, (size_t)(s->new_ringbuffer_size) + kRingBufferWriteAheadSlack);
  if (s->ringbuffer == 0) {
    s->ringbuffer = old_ringbuffer;
    return 0;
  }
  s->ringbuffer[s->new_ringbuffer_size - 2] = 0;
  s->ringbuffer[s->new_ringbuffer_size - 1] = 0;
  if (!!old_ringbuffer) {
    memcpy(s->ringbuffer, old_ringbuffer, (size_t)s->pos);
    {
      s->free_func(s->memory_manager_opaque, old_ringbuffer);
      old_ringbuffer = ((void *)0);
    }
    ;
  }
  s->ringbuffer_size = s->new_ringbuffer_size;
  s->ringbuffer_mask = s->new_ringbuffer_size - 1;
  s->ringbuffer_end = s->ringbuffer + s->ringbuffer_size;
  return 1;
}

c_pp "static BrotliDecoderErrorCode SkipMetadataBlock(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode SkipMetadataBlock(BrotliDecoderStateInternal * s) {
  BrotliBitReader * br = &s->br;
  int nbytes;
  if (s->meta_block_remaining_len == 0) {
    return BROTLI_DECODER_SUCCESS;
  }
  ;
  if (BrotliGetAvailableBits(br) >= 8) {
    uint8_t buffer[8];
    nbytes = (int)(BrotliGetAvailableBits(br)) >> 3;
    ;
    if (nbytes > s->meta_block_remaining_len) {
      nbytes = s->meta_block_remaining_len;
    }
    BrotliCopyBytes(buffer, br, (size_t)nbytes);
    if (s->metadata_chunk_func) {
      s->metadata_chunk_func(s->metadata_callback_opaque, buffer, (size_t)nbytes);
    }
    s->meta_block_remaining_len -= nbytes;
    if (s->meta_block_remaining_len == 0) {
      return BROTLI_DECODER_SUCCESS;
    }
  }
  nbytes = (int)BrotliGetRemainingBytes(br);
  if (nbytes > s->meta_block_remaining_len) {
    nbytes = s->meta_block_remaining_len;
  }
  if (nbytes > 0) {
    if (s->metadata_chunk_func) {
      s->metadata_chunk_func(s->metadata_callback_opaque, br->next_in, (size_t)nbytes);
    }
    BrotliDropBytes(br, (size_t)nbytes);
    s->meta_block_remaining_len -= nbytes;
    if (s->meta_block_remaining_len == 0) {
      return BROTLI_DECODER_SUCCESS;
    }
  }
  ;
  return BROTLI_DECODER_NEEDS_MORE_INPUT;
}

c_pp "static BrotliDecoderErrorCode CopyUncompressedBlockToOutput(size_t *, uint8_t **, size_t *, BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode CopyUncompressedBlockToOutput(size_t * available_out, uint8_t * * next_out, size_t * total_out, BrotliDecoderStateInternal * s) {
  if (!BrotliEnsureRingBuffer(s)) {
    return ((void)(0), BROTLI_DECODER_ERROR_ALLOC_RING_BUFFER_1);
  }
  for (; ; ) {
    switch (s->substate_uncompressed) {
    case BROTLI_STATE_UNCOMPRESSED_NONE:
      {
        int nbytes = (int)BrotliGetRemainingBytes(&s->br);
        if (nbytes > s->meta_block_remaining_len) {
          nbytes = s->meta_block_remaining_len;
        }
        if (s->pos + nbytes > s->ringbuffer_size) {
          nbytes = s->ringbuffer_size - s->pos;
        }
        BrotliCopyBytes(&s->ringbuffer[s->pos], &s->br, (size_t)nbytes);
        s->pos += nbytes;
        s->meta_block_remaining_len -= nbytes;
        if (s->pos < 1 << s->window_bits) {
          if (s->meta_block_remaining_len == 0) {
            return BROTLI_DECODER_SUCCESS;
          }
          return BROTLI_DECODER_NEEDS_MORE_INPUT;
        }
        s->substate_uncompressed = BROTLI_STATE_UNCOMPRESSED_WRITE;
      }
    case BROTLI_STATE_UNCOMPRESSED_WRITE:
      {
        BrotliDecoderErrorCode result;
        result = WriteRingBuffer(s, available_out, next_out, total_out, 0);
        if (result != BROTLI_DECODER_SUCCESS) {
          return result;
        }
        if (s->ringbuffer_size == 1 << s->window_bits) {
          s->max_distance = s->max_backward_distance;
        }
        s->substate_uncompressed = BROTLI_STATE_UNCOMPRESSED_NONE;
        break;
      }
    }
  }
  ;
}

c_fn static int AttachCompoundDictionary(BrotliDecoderStateInternal * state, const uint8_t * data, size_t size) {
  BrotliDecoderCompoundDictionary * addon = state->compound_dictionary;
  if (size == 0)
    return 1;
  if (size > (1U << (23U + (sizeof(size_t)))))
    return 0;
  if (state->state != BROTLI_STATE_UNINITED)
    return 0;
  if (!addon) {
    addon = (BrotliDecoderCompoundDictionary *)state->alloc_func(state->memory_manager_opaque, (sizeof(BrotliDecoderCompoundDictionary)));
    if (!addon)
      return 0;
    addon->num_chunks = 0U;
    addon->block_bits = 255U;
    addon->br_index = 0U;
    addon->total_size = 0U;
    addon->br_offset = 0U;
    addon->br_length = 0U;
    addon->br_copied = 0U;
    addon->chunk_offsets[0] = 0U;
    state->compound_dictionary = addon;
  }
  if (addon->num_chunks == 15) {
    return 0;
  }
  if (size > (1U << (23U + (sizeof(size_t)))) - addon->total_size) {
    return 0;
  }
  addon->chunks[addon->num_chunks] = data;
  addon->num_chunks++;
  addon->total_size += (uint32_t)size;
  addon->chunk_offsets[addon->num_chunks] = addon->total_size;
  return 1;
}

c_fn static void EnsureCompoundDictionaryInitialized(BrotliDecoderStateInternal * state) {
  BrotliDecoderCompoundDictionary * addon = state->compound_dictionary;
  size_t block_bits = 8U;
  uint32_t cursor = 0U;
  size_t index = 0U;
  uint32_t maximal_address = addon->total_size - 1U;
  ;
  if (addon->block_bits != 255U)
    return;
  while ((maximal_address >> block_bits) != 0U)
    block_bits++;
  block_bits -= 8U;
  addon->block_bits = (uint8_t)block_bits;
  while (cursor <= maximal_address) {
    while (addon->chunk_offsets[index + 1U] < cursor)
      index++;
    addon->block_map[cursor >> block_bits] = (uint8_t)index;
    cursor += 1U << block_bits;
  }
}

c_fn static int InitializeCompoundDictionaryCopy(BrotliDecoderStateInternal * s, uint32_t address, uint32_t length) {
  BrotliDecoderCompoundDictionary * addon = s->compound_dictionary;
  size_t index;
  ;
  ;
  ;
  EnsureCompoundDictionaryInitialized(s);
  index = addon->block_map[address >> addon->block_bits];
  while (address >= addon->chunk_offsets[index + 1])
    index++;
  if (length > addon->total_size - address)
    return 0;
  s->dist_rb[s->dist_rb_idx & 3] = s->distance_code;
  ++s->dist_rb_idx;
  s->meta_block_remaining_len -= (int)length;
  addon->br_index = (uint16_t)index;
  addon->br_offset = address - addon->chunk_offsets[index];
  addon->br_length = length;
  addon->br_copied = 0U;
  return 1;
}

c_fn static uint32_t GetCompoundDictionarySize(BrotliDecoderStateInternal * s) {
  return s->compound_dictionary ? s->compound_dictionary->total_size : 0U;
}

c_fn static int CopyFromCompoundDictionary(BrotliDecoderStateInternal * s, int pos) {
  BrotliDecoderCompoundDictionary * addon = s->compound_dictionary;
  int orig_pos = pos;
  while (addon->br_length != addon->br_copied) {
    uint8_t * copy_dst = &s->ringbuffer[pos];
    const uint8_t * copy_src = addon->chunks[addon->br_index] + addon->br_offset;
    int space = s->ringbuffer_size - pos;
    uint32_t rem_chunk_length = (addon->chunk_offsets[addon->br_index + 1] - addon->chunk_offsets[addon->br_index]) - addon->br_offset;
    uint32_t length = addon->br_length - addon->br_copied;
    if (length > rem_chunk_length)
      length = rem_chunk_length;
    if (length > (uint32_t)space)
      length = (uint32_t)space;
    memcpy(copy_dst, copy_src, (size_t)length);
    pos += (int)length;
    addon->br_offset += length;
    addon->br_copied += length;
    if (length == rem_chunk_length) {
      addon->br_index++;
      addon->br_offset = 0U;
    }
    if (pos == s->ringbuffer_size)
      break;
  }
  return pos - orig_pos;
}

c_fn int BrotliDecoderAttachDictionary(BrotliDecoderStateInternal * state, BrotliSharedDictionaryType type, size_t data_size, const uint8_t * data) {
  uint64_t i;
  uint64_t num_prefix_before = state->dictionary->num_prefix;
  if (state->state != BROTLI_STATE_UNINITED)
    return 0;
  if (!BrotliSharedDictionaryAttach(state->dictionary, type, data_size, data)) {
    return 0;
  }
  for (i = num_prefix_before; i < state->dictionary->num_prefix; i++) {
    if (!AttachCompoundDictionary(state, state->dictionary->prefix[i], state->dictionary->prefix_size[i])) {
      return 0;
    }
  }
  return 1;
}

c_pp "static void BrotliCalculateRingBufferSize(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static void BrotliCalculateRingBufferSize(BrotliDecoderStateInternal * s) {
  int window_size = 1 << s->window_bits;
  int new_ringbuffer_size = window_size;
  int min_size = s->ringbuffer_size ? s->ringbuffer_size : 1024;
  int output_size;
  if (s->ringbuffer_size == window_size) {
    return;
  }
  if (s->is_metadata) {
    return;
  }
  if (!s->ringbuffer) {
    output_size = 0;
  } else {
    output_size = s->pos;
  }
  output_size += s->meta_block_remaining_len;
  min_size = min_size < output_size ? output_size : min_size;
  if (!!s->canny_ringbuffer_allocation) {
    while ((new_ringbuffer_size >> 1) >= min_size) {
      new_ringbuffer_size >>= 1;
    }
  }
  s->new_ringbuffer_size = new_ringbuffer_size;
}

c_fn static BrotliDecoderErrorCode ReadContextModes(BrotliDecoderStateInternal * s) {
  BrotliBitReader * br = &s->br;
  int i = s->loop_counter;
  while (i < (int)s->num_block_types[0]) {
    uint64_t bits;
    if (!BrotliSafeReadBits(br, 2, &bits)) {
      s->loop_counter = i;
      return BROTLI_DECODER_NEEDS_MORE_INPUT;
    }
    s->context_modes[i] = (uint8_t)bits;
    ;
    i++;
  }
  return BROTLI_DECODER_SUCCESS;
}

c_pp "static inline void TakeDistanceFromRingBuffer(BrotliDecoderStateInternal *) __attribute__((always_inline));"
c_fn static inline void TakeDistanceFromRingBuffer(BrotliDecoderStateInternal * s) {
  int offset = s->distance_code - 3;
  if (s->distance_code <= 3) {
    s->distance_context = 1 >> s->distance_code;
    s->distance_code = s->dist_rb[(s->dist_rb_idx - offset) & 3];
    s->dist_rb_idx -= s->distance_context;
  } else {
    int index_delta = 3;
    int delta;
    int base = s->distance_code - 10;
    if (s->distance_code < 10) {
      base = s->distance_code - 4;
    } else {
      index_delta = 2;
    }
    delta = ((6312258 >> (4 * base)) & 15) - 3;
    s->distance_code = s->dist_rb[(s->dist_rb_idx + index_delta) & 3] + delta;
    if (s->distance_code <= 0) {
      s->distance_code = 2147483647;
    }
  }
}

c_pp "static inline int SafeReadBits(BrotliBitReader *const, uint64_t, uint64_t *) __attribute__((always_inline));"
c_fn static inline int SafeReadBits(BrotliBitReader *const br, uint64_t n_bits, uint64_t * val) {
  if (n_bits != 0) {
    return BrotliSafeReadBits(br, n_bits, val);
  } else {
    *val = 0;
    return 1;
  }
}

c_pp "static inline int SafeReadBits32(BrotliBitReader *const, uint64_t, uint64_t *) __attribute__((always_inline));"
c_fn static inline int SafeReadBits32(BrotliBitReader *const br, uint64_t n_bits, uint64_t * val) {
  if (n_bits != 0) {
    return BrotliSafeReadBits32(br, n_bits, val);
  } else {
    *val = 0;
    return 1;
  }
}

c_fn static void CalculateDistanceLut(BrotliDecoderStateInternal * s) {
  BrotliMetablockBodyArena * b = &s->arena.body;
  uint64_t npostfix = s->distance_postfix_bits;
  uint64_t ndirect = s->num_direct_distance_codes;
  uint64_t alphabet_size_limit = s->distance_hgroup.alphabet_size_limit;
  uint64_t postfix = (uint64_t)1U << npostfix;
  uint64_t j;
  uint64_t bits = 1;
  uint64_t half = 0;
  uint64_t i = 16;
  for (j = 0; j < ndirect; ++j) {
    b->dist_extra_bits[i] = 0;
    b->dist_offset[i] = j + 1;
    ++i;
  }
  while (i < alphabet_size_limit) {
    uint64_t base = ndirect + ((((2 + half) << bits) - 4) << npostfix) + 1;
    for (j = 0; j < postfix; ++j) {
      b->dist_extra_bits[i] = (uint8_t)bits;
      b->dist_offset[i] = base + j;
      ++i;
    }
    bits = bits + half;
    half = half ^ 1;
  }
}

c_pp "static inline int ReadDistanceInternal(int, BrotliDecoderStateInternal *, BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline int ReadDistanceInternal(int safe, BrotliDecoderStateInternal * s, BrotliBitReader * br) {
  BrotliMetablockBodyArena * b = &s->arena.body;
  uint64_t code;
  uint64_t bits;
  BrotliBitReaderState memento;
  HuffmanCode * distance_tree = s->distance_hgroup.htrees[s->dist_htree_index];
  if (!safe) {
    code = ReadSymbol(distance_tree, br);
  } else {
    BrotliBitReaderSaveState(br, &memento);
    if (!SafeReadSymbol(distance_tree, br, &code)) {
      return 0;
    }
  }
  .-s->block_length[2];
  s->distance_context = 0;
  if ((code & ~15U) == 0) {
    s->distance_code = (int)code;
    TakeDistanceFromRingBuffer(s);
    return 1;
  }
  if (!safe) {
    bits = BrotliReadBits32(br, b->dist_extra_bits[code]);
  } else {
    if (!SafeReadBits32(br, b->dist_extra_bits[code], &bits)) {
      ++s->block_length[2];
      BrotliBitReaderRestoreState(br, &memento);
      return 0;
    }
  }
  s->distance_code = (int)(b->dist_offset[code] + (bits << s->distance_postfix_bits));
  return 1;
}

c_pp "static inline void ReadDistance(BrotliDecoderStateInternal *, BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline void ReadDistance(BrotliDecoderStateInternal * s, BrotliBitReader * br) {
  ReadDistanceInternal(0, s, br);
}

c_pp "static inline int SafeReadDistance(BrotliDecoderStateInternal *, BrotliBitReader *) __attribute__((always_inline));"
c_fn static inline int SafeReadDistance(BrotliDecoderStateInternal * s, BrotliBitReader * br) {
  return ReadDistanceInternal(1, s, br);
}

c_pp "static inline int ReadCommandInternal(int, BrotliDecoderStateInternal *, BrotliBitReader *, int *) __attribute__((always_inline));"
c_fn static inline int ReadCommandInternal(int safe, BrotliDecoderStateInternal * s, BrotliBitReader * br, int * insert_length) {
  uint64_t cmd_code;
  uint64_t insert_len_extra = 0;
  uint64_t copy_length;
  CmdLutElement v;
  BrotliBitReaderState memento;
  if (!safe) {
    cmd_code = ReadSymbol(s->htree_command, br);
  } else {
    BrotliBitReaderSaveState(br, &memento);
    if (!SafeReadSymbol(s->htree_command, br, &cmd_code)) {
      return 0;
    }
  }
  v = kCmdLut[cmd_code];
  s->distance_code = v.distance_code;
  s->distance_context = v.context;
  s->dist_htree_index = s->dist_context_map_slice[s->distance_context];
  *insert_length = v.insert_len_offset;
  if (!safe) {
    if ((__builtin_expect(v.insert_len_extra_bits != 0, 0))) {
      insert_len_extra = BrotliReadBits24(br, v.insert_len_extra_bits);
    }
    copy_length = BrotliReadBits24(br, v.copy_len_extra_bits);
  } else {
    if (!SafeReadBits(br, v.insert_len_extra_bits, &insert_len_extra) || !SafeReadBits(br, v.copy_len_extra_bits, &copy_length)) {
      BrotliBitReaderRestoreState(br, &memento);
      return 0;
    }
  }
  s->copy_length = (int)copy_length + v.copy_len_offset;
  .-s->block_length[1];
  *insert_length += (int)insert_len_extra;
  return 1;
}

c_pp "static inline void ReadCommand(BrotliDecoderStateInternal *, BrotliBitReader *, int *) __attribute__((always_inline));"
c_fn static inline void ReadCommand(BrotliDecoderStateInternal * s, BrotliBitReader * br, int * insert_length) {
  ReadCommandInternal(0, s, br, insert_length);
}

c_pp "static inline int SafeReadCommand(BrotliDecoderStateInternal *, BrotliBitReader *, int *) __attribute__((always_inline));"
c_fn static inline int SafeReadCommand(BrotliDecoderStateInternal * s, BrotliBitReader * br, int * insert_length) {
  return ReadCommandInternal(1, s, br, insert_length);
}

c_pp "static inline int CheckInputAmount(int, BrotliBitReader *const) __attribute__((always_inline));"
c_fn static inline int CheckInputAmount(int safe, BrotliBitReader *const br) {
  if (safe) {
    return 1;
  }
  return BrotliCheckInputAmount(br);
}

c_pp "static inline BrotliDecoderErrorCode ProcessCommandsInternal(int, BrotliDecoderStateInternal *) __attribute__((always_inline));"
c_fn static inline BrotliDecoderErrorCode ProcessCommandsInternal(int safe, BrotliDecoderStateInternal * s) {
  int pos = s->pos;
  int i = s->loop_counter;
  BrotliDecoderErrorCode result = BROTLI_DECODER_SUCCESS;
  BrotliBitReader * br = &s->br;
  uint32_t compound_dictionary_size = GetCompoundDictionarySize(s);
  if (!CheckInputAmount(safe, br)) {
    result = BROTLI_DECODER_NEEDS_MORE_INPUT;
    goto saveStateAndReturn;
  }
  if (!safe) {
    (void)(BrotliWarmupBitReader(br));
  }
  if (s->state == BROTLI_STATE_COMMAND_BEGIN) {
    goto CommandBegin;
  } else
    if (s->state == BROTLI_STATE_COMMAND_INNER) {
      goto CommandInner;
    } else
      if (s->state == BROTLI_STATE_COMMAND_POST_DECODE_LITERALS) {
        goto CommandPostDecodeLiterals;
      } else
        if (s->state == BROTLI_STATE_COMMAND_POST_WRAP_COPY) {
          goto CommandPostWrapCopy;
        } else {
          return ((void)(0), BROTLI_DECODER_ERROR_UNREACHABLE);
        }
  CommandBegin:
  if (safe) {
    s->state = BROTLI_STATE_COMMAND_BEGIN;
  }
  if (!CheckInputAmount(safe, br)) {
    s->state = BROTLI_STATE_COMMAND_BEGIN;
    result = BROTLI_DECODER_NEEDS_MORE_INPUT;
    goto saveStateAndReturn;
  }
  if ((__builtin_expect(s->block_length[1] == 0, 0))) {
    {
      BrotliDecoderErrorCode status;
      if (safe) {
        status = SafeDecodeCommandBlockSwitch(s);
      } else {
        status = DecodeCommandBlockSwitch(s);
      }
      if (status != BROTLI_DECODER_SUCCESS) {
        result = status;
        goto saveStateAndReturn;
      }
    }
    ;
    goto CommandBegin;
  }
  {
    if (safe) {
      if (!SafeReadCommand(s, br, &i)) {
        result = BROTLI_DECODER_NEEDS_MORE_INPUT;
        goto saveStateAndReturn;
      }
    } else {
      ReadCommand(s, br, &i);
    }
  }
  ;
  ;
  if (i == 0) {
    goto CommandPostDecodeLiterals;
  }
  s->meta_block_remaining_len -= i;
  CommandInner:
  if (safe) {
    s->state = BROTLI_STATE_COMMAND_INNER;
  }
  if (s->trivial_literal_context) {
    uint64_t bits;
    uint64_t value;
    PreloadSymbol(safe, s->literal_htree, br, &bits, &value);
    if (!safe) {
      int num_steps = i - 1;
      if (num_steps > 0 && ((uint64_t)(num_steps) > s->block_length[0])) {
        num_steps = (int)s->block_length[0];
      }
      if (s->ringbuffer_size >= pos && (s->ringbuffer_size - pos) <= num_steps) {
        num_steps = s->ringbuffer_size - pos - 1;
      }
      if (num_steps < 0) {
        num_steps = 0;
      }
      num_steps = BrotliCopyPreloadedSymbolsToU8(s->literal_htree, br, &bits, &value, s->ringbuffer, pos, num_steps);
      pos += num_steps;
      s->block_length[0] -= (uint64_t)num_steps;
      i -= num_steps;
      do {
        if (!CheckInputAmount(safe, br)) {
          s->state = BROTLI_STATE_COMMAND_INNER;
          result = BROTLI_DECODER_NEEDS_MORE_INPUT;
          goto saveStateAndReturn;
        }
        if ((__builtin_expect(s->block_length[0] == 0, 0))) {
          goto NextLiteralBlock;
        }
        BrotliCopyPreloadedSymbolsToU8(s->literal_htree, br, &bits, &value, s->ringbuffer, pos, 1);
        .-s->block_length[0];
        ;
        ++pos;
        if ((__builtin_expect(pos == s->ringbuffer_size, 0))) {
          s->state = BROTLI_STATE_COMMAND_INNER_WRITE;
          .-i;
          goto saveStateAndReturn;
        }
      } while (.-i != 0);
    } else {
      do {
        uint64_t literal;
        if ((__builtin_expect(s->block_length[0] == 0, 0))) {
          goto NextLiteralBlock;
        }
        if (!SafeReadSymbol(s->literal_htree, br, &literal)) {
          result = BROTLI_DECODER_NEEDS_MORE_INPUT;
          goto saveStateAndReturn;
        }
        s->ringbuffer[pos] = (uint8_t)literal;
        .-s->block_length[0];
        ;
        ++pos;
        if ((__builtin_expect(pos == s->ringbuffer_size, 0))) {
          s->state = BROTLI_STATE_COMMAND_INNER_WRITE;
          .-i;
          goto saveStateAndReturn;
        }
      } while (.-i != 0);
    }
  } else {
    uint8_t p1 = s->ringbuffer[(pos - 1) & s->ringbuffer_mask];
    uint8_t p2 = s->ringbuffer[(pos - 2) & s->ringbuffer_mask];
    do {
      const HuffmanCode * hc;
      uint8_t context;
      if (!CheckInputAmount(safe, br)) {
        s->state = BROTLI_STATE_COMMAND_INNER;
        result = BROTLI_DECODER_NEEDS_MORE_INPUT;
        goto saveStateAndReturn;
      }
      if ((__builtin_expect(s->block_length[0] == 0, 0))) {
        goto NextLiteralBlock;
      }
      context = ((s->context_lookup)[p1] | ((s->context_lookup) + 256)[p2]);
      ;
      hc = s->literal_hgroup.htrees[s->context_map_slice[context]];
      p2 = p1;
      if (!safe) {
        p1 = (uint8_t)ReadSymbol(hc, br);
      } else {
        uint64_t literal;
        if (!SafeReadSymbol(hc, br, &literal)) {
          result = BROTLI_DECODER_NEEDS_MORE_INPUT;
          goto saveStateAndReturn;
        }
        p1 = (uint8_t)literal;
      }
      s->ringbuffer[pos] = p1;
      .-s->block_length[0];
      ;
      ;
      ++pos;
      if ((__builtin_expect(pos == s->ringbuffer_size, 0))) {
        s->state = BROTLI_STATE_COMMAND_INNER_WRITE;
        .-i;
        goto saveStateAndReturn;
      }
    } while (.-i != 0);
  }
  ;
  if ((__builtin_expect(s->meta_block_remaining_len <= 0, 0))) {
    s->state = BROTLI_STATE_METABLOCK_DONE;
    goto saveStateAndReturn;
  }
  CommandPostDecodeLiterals:
  if (safe) {
    s->state = BROTLI_STATE_COMMAND_POST_DECODE_LITERALS;
  }
  if (s->distance_code >= 0) {
    s->distance_context = s->distance_code ? 0 : 1;
    .-s->dist_rb_idx;
    s->distance_code = s->dist_rb[s->dist_rb_idx & 3];
  } else {
    if ((__builtin_expect(s->block_length[2] == 0, 0))) {
      {
        BrotliDecoderErrorCode status;
        if (safe) {
          status = SafeDecodeDistanceBlockSwitch(s);
        } else {
          status = DecodeDistanceBlockSwitch(s);
        }
        if (status != BROTLI_DECODER_SUCCESS) {
          result = status;
          goto saveStateAndReturn;
        }
      }
      ;
    }
    {
      if (safe) {
        if (!SafeReadDistance(s, br)) {
          result = BROTLI_DECODER_NEEDS_MORE_INPUT;
          goto saveStateAndReturn;
        }
      } else {
        ReadDistance(s, br);
      }
    }
    ;
  }
  ;
  if (s->max_distance != s->max_backward_distance) {
    s->max_distance = (pos < s->max_backward_distance) ? pos : s->max_backward_distance;
  }
  i = s->copy_length;
  if (s->distance_code > s->max_distance) {
    if (s->distance_code > 2147483644) {
      ;
      return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_DISTANCE);
    }
    if ((uint32_t)(s->distance_code - s->max_distance) - 1U < compound_dictionary_size) {
      uint32_t address = compound_dictionary_size - (uint32_t)(s->distance_code - s->max_distance);
      if (!InitializeCompoundDictionaryCopy(s, address, (uint32_t)i)) {
        return ((void)(0), BROTLI_DECODER_ERROR_COMPOUND_DICTIONARY);
      }
      pos += CopyFromCompoundDictionary(s, pos);
      if (pos >= s->ringbuffer_size) {
        s->state = BROTLI_STATE_COMMAND_POST_WRITE_1;
        goto saveStateAndReturn;
      }
    } else
      if (i >= 4 && i <= 31) {
        uint8_t p1 = s->ringbuffer[(pos - 1) & s->ringbuffer_mask];
        uint8_t p2 = s->ringbuffer[(pos - 2) & s->ringbuffer_mask];
        uint8_t dict_id = s->dictionary->context_based ? s->dictionary->context_map[((s->context_lookup)[p1] | ((s->context_lookup) + 256)[p2])] : 0;
        const BrotliDictionary * words = s->dictionary->words[dict_id];
        const BrotliTransforms * transforms = s->dictionary->transforms[dict_id];
        int offset = (int)words->offsets_by_length[i];
        uint64_t shift = words->size_bits_by_length[i];
        int address = s->distance_code - s->max_distance - 1 - (int)compound_dictionary_size;
        int mask = (int)BitMask(shift);
        int word_idx = address & mask;
        int transform_idx = address >> shift;
        s->dist_rb_idx += s->distance_context;
        offset += word_idx * i;
        if ((transform_idx >= (int)transforms->num_transforms || words->size_bits_by_length[i] == 0) && s->dictionary->num_dictionaries > 1) {
          uint8_t dict_id2;
          int dist_remaining = address - (int)(((1U << shift) & ~1U)) * (int)transforms->num_transforms;
          for (dict_id2 = 0; dict_id2 < s->dictionary->num_dictionaries; dict_id2++) {
            const BrotliDictionary * words2 = s->dictionary->words[dict_id2];
            if (dict_id2 != dict_id && words2->size_bits_by_length[i] != 0) {
              const BrotliTransforms * transforms2 = s->dictionary->transforms[dict_id2];
              uint64_t shift2 = words2->size_bits_by_length[i];
              int num = (int)((1U << shift2) & ~1U) * (int)transforms2->num_transforms;
              if (dist_remaining < num) {
                dict_id = dict_id2;
                words = words2;
                transforms = transforms2;
                address = dist_remaining;
                shift = shift2;
                mask = (int)BitMask(shift);
                word_idx = address & mask;
                transform_idx = address >> shift;
                offset = (int)words->offsets_by_length[i] + word_idx * i;
                break;
              }
              dist_remaining -= num;
            }
          }
        }
        if ((__builtin_expect(words->size_bits_by_length[i] == 0, 0))) {
          ;
          return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_DICTIONARY);
        }
        if ((__builtin_expect(!words->data, 0))) {
          return ((void)(0), BROTLI_DECODER_ERROR_DICTIONARY_NOT_SET);
        }
        if (transform_idx < (int)transforms->num_transforms) {
          const uint8_t * word = &words->data[offset];
          int len = i;
          if (transform_idx == transforms->cutOffTransforms[0]) {
            memcpy(&s->ringbuffer[pos], word, (size_t)len);
            ;
          } else {
            len = BrotliTransformDictionaryWord(&s->ringbuffer[pos], word, len, transforms, transform_idx);
            ;
            if (len == 0 && s->distance_code <= 120) {
              ;
              return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_TRANSFORM);
            }
          }
          pos += len;
          s->meta_block_remaining_len -= len;
          if (pos >= s->ringbuffer_size) {
            s->state = BROTLI_STATE_COMMAND_POST_WRITE_1;
            goto saveStateAndReturn;
          }
        } else {
          ;
          return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_TRANSFORM);
        }
      } else {
        ;
        return ((void)(0), BROTLI_DECODER_ERROR_FORMAT_DICTIONARY);
      }
  } else {
    int src_start = (pos - s->distance_code) & s->ringbuffer_mask;
    uint8_t * copy_dst = &s->ringbuffer[pos];
    uint8_t * copy_src = &s->ringbuffer[src_start];
    int dst_end = pos + i;
    int src_end = src_start + i;
    s->dist_rb[s->dist_rb_idx & 3] = s->distance_code;
    ++s->dist_rb_idx;
    s->meta_block_remaining_len -= i;
    memmove16(copy_dst, copy_src);
    if (src_end > pos && dst_end > src_start) {
      goto CommandPostWrapCopy;
    }
    if (dst_end >= s->ringbuffer_size || src_end >= s->ringbuffer_size) {
      goto CommandPostWrapCopy;
    }
    pos += i;
    if (i > 16) {
      if (i > 32) {
        memcpy(copy_dst + 16, copy_src + 16, (size_t)(i - 16));
      } else {
        memmove16(copy_dst + 16, copy_src + 16);
      }
    }
  }
  ;
  if (s->meta_block_remaining_len <= 0) {
    s->state = BROTLI_STATE_METABLOCK_DONE;
    goto saveStateAndReturn;
  } else {
    goto CommandBegin;
  }
  CommandPostWrapCopy:
  {
    int wrap_guard = s->ringbuffer_size - pos;
    while (.-i >= 0) {
      s->ringbuffer[pos] = s->ringbuffer[(pos - s->distance_code) & s->ringbuffer_mask];
      ++pos;
      if ((__builtin_expect(.-wrap_guard == 0, 0))) {
        s->state = BROTLI_STATE_COMMAND_POST_WRITE_2;
        goto saveStateAndReturn;
      }
    }
  }
  if (s->meta_block_remaining_len <= 0) {
    s->state = BROTLI_STATE_METABLOCK_DONE;
    goto saveStateAndReturn;
  } else {
    goto CommandBegin;
  }
  NextLiteralBlock:
  {
    BrotliDecoderErrorCode status;
    if (safe) {
      status = SafeDecodeLiteralBlockSwitch(s);
    } else {
      status = DecodeLiteralBlockSwitch(s);
    }
    if (status != BROTLI_DECODER_SUCCESS) {
      result = status;
      goto saveStateAndReturn;
    }
  }
  ;
  goto CommandInner;
  saveStateAndReturn:
  s->pos = pos;
  s->loop_counter = i;
  return result;
}

c_pp "static BrotliDecoderErrorCode ProcessCommands(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode ProcessCommands(BrotliDecoderStateInternal * s) {
  return ProcessCommandsInternal(0, s);
}

c_pp "static BrotliDecoderErrorCode SafeProcessCommands(BrotliDecoderStateInternal *) __attribute__((noinline));"
c_fn static BrotliDecoderErrorCode SafeProcessCommands(BrotliDecoderStateInternal * s) {
  return ProcessCommandsInternal(1, s);
}

c_fn BrotliDecoderResult BrotliDecoderDecompress(size_t encoded_size, const uint8_t * encoded_buffer, size_t * decoded_size, uint8_t * decoded_buffer) {
  BrotliDecoderStateInternal s;
  BrotliDecoderResult result;
  size_t total_out = 0;
  size_t available_in = encoded_size;
  const uint8_t * next_in = encoded_buffer;
  size_t available_out = *decoded_size;
  uint8_t * next_out = decoded_buffer;
  if (!BrotliDecoderStateInit(&s, 0, 0, 0)) {
    return BROTLI_DECODER_RESULT_ERROR;
  }
  result = BrotliDecoderDecompressStream(&s, &available_in, &next_in, &available_out, &next_out, &total_out);
  *decoded_size = total_out;
  BrotliDecoderStateCleanup(&s);
  if (result != BROTLI_DECODER_RESULT_SUCCESS) {
    result = BROTLI_DECODER_RESULT_ERROR;
  }
  return result;
}

c_fn BrotliDecoderResult BrotliDecoderDecompressStream(BrotliDecoderStateInternal * s, size_t * available_in, const uint8_t * * next_in, size_t * available_out, uint8_t * * next_out, size_t * total_out) {
  BrotliDecoderErrorCode result = BROTLI_DECODER_SUCCESS;
  BrotliBitReader * br = &s->br;
  size_t input_size = *available_in;
  if (total_out) {
    *total_out = s->partial_pos_out;
  }
  if ((int)s->error_code < 0) {
    return BROTLI_DECODER_RESULT_ERROR;
  }
  if (*available_out && (!next_out || !*next_out)) {
    return SaveErrorCode(s, (((void)(0), BROTLI_DECODER_ERROR_INVALID_ARGUMENTS)), input_size - *available_in);
  }
  if (!*available_out)
    next_out = 0;
  if (s->buffer_length == 0) {
    BrotliBitReaderSetInput(br, *next_in, *available_in);
  } else {
    result = BROTLI_DECODER_NEEDS_MORE_INPUT;
    BrotliBitReaderSetInput(br, &s->buffer.u8[0], s->buffer_length);
  }
  for (; ; ) {
    if (result != BROTLI_DECODER_SUCCESS) {
      if (result == BROTLI_DECODER_NEEDS_MORE_INPUT) {
        if (s->ringbuffer != 0) {
          BrotliDecoderErrorCode intermediate_result = WriteRingBuffer(s, available_out, next_out, total_out, 1);
          if ((int)intermediate_result < 0) {
            result = intermediate_result;
            break;
          }
        }
        if (s->buffer_length != 0) {
          if (br->next_in == br->last_in) {
            s->buffer_length = 0;
            result = BROTLI_DECODER_SUCCESS;
            BrotliBitReaderSetInput(br, *next_in, *available_in);
            continue;
          } else
            if (*available_in != 0) {
              result = BROTLI_DECODER_SUCCESS;
              ;
              s->buffer.u8[s->buffer_length] = **next_in;
              s->buffer_length++;
              BrotliBitReaderSetInput(br, &s->buffer.u8[0], s->buffer_length);
              (*next_in)++;
              (*available_in).-;
              continue;
            }
          break;
        } else {
          *next_in = br->next_in;
          *available_in = BrotliBitReaderGetAvailIn(br);
          while (*available_in) {
            s->buffer.u8[s->buffer_length] = **next_in;
            s->buffer_length++;
            (*next_in)++;
            (*available_in).-;
          }
          break;
        }
      }
      if (s->buffer_length != 0) {
        s->buffer_length = 0;
      } else {
        BrotliBitReaderUnload(br);
        *available_in = BrotliBitReaderGetAvailIn(br);
        *next_in = br->next_in;
      }
      break;
    }
    switch (s->state) {
    case BROTLI_STATE_UNINITED:
      if (!BrotliWarmupBitReader(br)) {
        result = BROTLI_DECODER_NEEDS_MORE_INPUT;
        break;
      }
    result = DecodeWindowBits(s, br);
    if (result != BROTLI_DECODER_SUCCESS) {
      break;
    }
    if (s->large_window) {
      s->state = BROTLI_STATE_LARGE_WINDOW_BITS;
      break;
    }
    s->state = BROTLI_STATE_INITIALIZE;
    break;
    case BROTLI_STATE_LARGE_WINDOW_BITS:
      {
        uint64_t bits;
        if (!BrotliSafeReadBits(br, 6, &bits)) {
          result = BROTLI_DECODER_NEEDS_MORE_INPUT;
          break;
        }
        s->window_bits = bits & 63U;
        if (s->window_bits < 10 || s->window_bits > 30) {
          result = ((void)(0), BROTLI_DECODER_ERROR_FORMAT_WINDOW_BITS);
          break;
        }
        s->state = BROTLI_STATE_INITIALIZE;
      }
    case BROTLI_STATE_INITIALIZE:
      ;
    s->max_backward_distance = (1 << s->window_bits) - 16;
    s->block_type_trees = (HuffmanCode *)s->alloc_func(s->memory_manager_opaque, (sizeof(HuffmanCode)) * 3 * (632 + 396));
    if (s->block_type_trees == 0) {
      result = ((void)(0), BROTLI_DECODER_ERROR_ALLOC_BLOCK_TYPE_TREES);
      break;
    }
    s->block_len_trees = s->block_type_trees + 3 * 632;
    s->state = BROTLI_STATE_METABLOCK_BEGIN;
    case BROTLI_STATE_METABLOCK_BEGIN:
      BrotliDecoderStateMetablockBegin(s);
    ;
    s->state = BROTLI_STATE_METABLOCK_HEADER;
    case BROTLI_STATE_METABLOCK_HEADER:
      result = DecodeMetaBlockLength(s, br);
    if (result != BROTLI_DECODER_SUCCESS) {
      break;
    }
    ;
    ;
    ;
    ;
    ;
    if (s->is_metadata || s->is_uncompressed) {
      if (!BrotliJumpToByteBoundary(br)) {
        result = ((void)(0), BROTLI_DECODER_ERROR_FORMAT_PADDING_1);
        break;
      }
    }
    if (s->is_metadata) {
      s->state = BROTLI_STATE_METADATA;
      if (s->metadata_start_func) {
        s->metadata_start_func(s->metadata_callback_opaque, (size_t)s->meta_block_remaining_len);
      }
      break;
    }
    if (s->meta_block_remaining_len == 0) {
      s->state = BROTLI_STATE_METABLOCK_DONE;
      break;
    }
    BrotliCalculateRingBufferSize(s);
    if (s->is_uncompressed) {
      s->state = BROTLI_STATE_UNCOMPRESSED;
      break;
    }
    s->state = BROTLI_STATE_BEFORE_COMPRESSED_METABLOCK_HEADER;
    case BROTLI_STATE_BEFORE_COMPRESSED_METABLOCK_HEADER:
      {
        BrotliMetablockHeaderArena * h = &s->arena.header;
        s->loop_counter = 0;
        h->sub_loop_counter = 0;
        h->symbol_lists = &h->symbols_lists_array[15 + 1];
        h->substate_huffman = BROTLI_STATE_HUFFMAN_NONE;
        h->substate_tree_group = BROTLI_STATE_TREE_GROUP_NONE;
        h->substate_context_map = BROTLI_STATE_CONTEXT_MAP_NONE;
        s->state = BROTLI_STATE_HUFFMAN_CODE_0;
      }
    case BROTLI_STATE_HUFFMAN_CODE_0:
      if (s->loop_counter >= 3) {
        s->state = BROTLI_STATE_METABLOCK_HEADER_2;
        break;
      }
    result = DecodeVarLenUint8(s, br, &s->num_block_types[s->loop_counter]);
    if (result != BROTLI_DECODER_SUCCESS) {
      break;
    }
    s->num_block_types[s->loop_counter]++;
    ;
    if (s->num_block_types[s->loop_counter] < 2) {
      s->loop_counter++;
      break;
    }
    s->state = BROTLI_STATE_HUFFMAN_CODE_1;
    case BROTLI_STATE_HUFFMAN_CODE_1:
      {
        uint64_t alphabet_size = s->num_block_types[s->loop_counter] + 2;
        int tree_offset = s->loop_counter * 632;
        result = ReadHuffmanCode(alphabet_size, alphabet_size, &s->block_type_trees[tree_offset], ((void *)0), s);
        if (result != BROTLI_DECODER_SUCCESS)
          break;
        s->state = BROTLI_STATE_HUFFMAN_CODE_2;
      }
    case BROTLI_STATE_HUFFMAN_CODE_2:
      {
        uint64_t alphabet_size = 26;
        int tree_offset = s->loop_counter * 396;
        result = ReadHuffmanCode(alphabet_size, alphabet_size, &s->block_len_trees[tree_offset], ((void *)0), s);
        if (result != BROTLI_DECODER_SUCCESS)
          break;
        s->state = BROTLI_STATE_HUFFMAN_CODE_3;
      }
    case BROTLI_STATE_HUFFMAN_CODE_3:
      {
        int tree_offset = s->loop_counter * 396;
        if (!SafeReadBlockLength(s, &s->block_length[s->loop_counter], &s->block_len_trees[tree_offset], br)) {
          result = BROTLI_DECODER_NEEDS_MORE_INPUT;
          break;
        }
        ;
        s->loop_counter++;
        s->state = BROTLI_STATE_HUFFMAN_CODE_0;
        break;
      }
    case BROTLI_STATE_UNCOMPRESSED:
      {
        result = CopyUncompressedBlockToOutput(available_out, next_out, total_out, s);
        if (result != BROTLI_DECODER_SUCCESS) {
          break;
        }
        s->state = BROTLI_STATE_METABLOCK_DONE;
        break;
      }
    case BROTLI_STATE_METADATA:
      result = SkipMetadataBlock(s);
    if (result != BROTLI_DECODER_SUCCESS) {
      break;
    }
    s->state = BROTLI_STATE_METABLOCK_DONE;
    break;
    case BROTLI_STATE_METABLOCK_HEADER_2:
      {
        uint64_t bits;
        if (!BrotliSafeReadBits(br, 6, &bits)) {
          result = BROTLI_DECODER_NEEDS_MORE_INPUT;
          break;
        }
        s->distance_postfix_bits = bits & BitMask(2);
        bits >>= 2;
        s->num_direct_distance_codes = bits << s->distance_postfix_bits;
        ;
        ;
        s->context_modes = (uint8_t *)s->alloc_func(s->memory_manager_opaque, (size_t)s->num_block_types[0]);
        if (s->context_modes == 0) {
          result = ((void)(0), BROTLI_DECODER_ERROR_ALLOC_CONTEXT_MODES);
          break;
        }
        s->loop_counter = 0;
        s->state = BROTLI_STATE_CONTEXT_MODES;
      }
    case BROTLI_STATE_CONTEXT_MODES:
      result = ReadContextModes(s);
    if (result != BROTLI_DECODER_SUCCESS) {
      break;
    }
    s->state = BROTLI_STATE_CONTEXT_MAP_1;
    case BROTLI_STATE_CONTEXT_MAP_1:
      result = DecodeContextMap(s->num_block_types[0] << 6, &s->num_literal_htrees, &s->context_map, s);
    if (result != BROTLI_DECODER_SUCCESS) {
      break;
    }
    DetectTrivialLiteralBlockTypes(s);
    s->state = BROTLI_STATE_CONTEXT_MAP_2;
    case BROTLI_STATE_CONTEXT_MAP_2:
      {
        uint64_t npostfix = s->distance_postfix_bits;
        uint64_t ndirect = s->num_direct_distance_codes;
        uint64_t distance_alphabet_size_max = (16 + (ndirect) + ((24U) << ((npostfix) + 1)));
        uint64_t distance_alphabet_size_limit = distance_alphabet_size_max;
        int allocation_success = 1;
        if (s->large_window) {
          BrotliDistanceCodeLimit limit = BrotliCalculateDistanceCodeLimit(2147483644, (uint32_t)npostfix, (uint32_t)ndirect);
          distance_alphabet_size_max = (16 + (ndirect) + ((62U) << ((npostfix) + 1)));
          distance_alphabet_size_limit = limit.max_alphabet_size;
        }
        result = DecodeContextMap(s->num_block_types[2] << 2, &s->num_dist_htrees, &s->dist_context_map, s);
        if (result != BROTLI_DECODER_SUCCESS) {
          break;
        }
        allocation_success &= BrotliDecoderHuffmanTreeGroupInit(s, &s->literal_hgroup, 256, 256, s->num_literal_htrees);
        allocation_success &= BrotliDecoderHuffmanTreeGroupInit(s, &s->insert_copy_hgroup, 704, 704, s->num_block_types[1]);
        allocation_success &= BrotliDecoderHuffmanTreeGroupInit(s, &s->distance_hgroup, distance_alphabet_size_max, distance_alphabet_size_limit, s->num_dist_htrees);
        if (!allocation_success) {
          return SaveErrorCode(s, (((void)(0), BROTLI_DECODER_ERROR_ALLOC_TREE_GROUPS)), input_size - *available_in);
        }
        s->loop_counter = 0;
        s->state = BROTLI_STATE_TREE_GROUP;
      }
    case BROTLI_STATE_TREE_GROUP:
      {
        HuffmanTreeGroup * hgroup = ((void *)0);
        switch (s->loop_counter) {
        case 0:
          hgroup = &s->literal_hgroup;
        break;
        case 1:
          hgroup = &s->insert_copy_hgroup;
        break;
        case 2:
          hgroup = &s->distance_hgroup;
        break;
        default:
          return SaveErrorCode(s, (((void)(0), BROTLI_DECODER_ERROR_UNREACHABLE)), input_size - *available_in);
        }
        result = HuffmanTreeGroupDecode(hgroup, s);
        if (result != BROTLI_DECODER_SUCCESS)
          break;
        s->loop_counter++;
        if (s->loop_counter < 3) {
          break;
        }
        s->state = BROTLI_STATE_BEFORE_COMPRESSED_METABLOCK_BODY;
      }
    case BROTLI_STATE_BEFORE_COMPRESSED_METABLOCK_BODY:
      PrepareLiteralDecoding(s);
    s->dist_context_map_slice = s->dist_context_map;
    s->htree_command = s->insert_copy_hgroup.htrees[0];
    if (!BrotliEnsureRingBuffer(s)) {
      result = ((void)(0), BROTLI_DECODER_ERROR_ALLOC_RING_BUFFER_2);
      break;
    }
    CalculateDistanceLut(s);
    s->state = BROTLI_STATE_COMMAND_BEGIN;
    case BROTLI_STATE_COMMAND_BEGIN:
    case BROTLI_STATE_COMMAND_INNER:
    case BROTLI_STATE_COMMAND_POST_DECODE_LITERALS:
    case BROTLI_STATE_COMMAND_POST_WRAP_COPY:
      result = ProcessCommands(s);
    if (result == BROTLI_DECODER_NEEDS_MORE_INPUT) {
      result = SafeProcessCommands(s);
    }
    break;
    case BROTLI_STATE_COMMAND_INNER_WRITE:
    case BROTLI_STATE_COMMAND_POST_WRITE_1:
    case BROTLI_STATE_COMMAND_POST_WRITE_2:
      result = WriteRingBuffer(s, available_out, next_out, total_out, 0);
    if (result != BROTLI_DECODER_SUCCESS) {
      break;
    }
    WrapRingBuffer(s);
    if (s->ringbuffer_size == 1 << s->window_bits) {
      s->max_distance = s->max_backward_distance;
    }
    if (s->state == BROTLI_STATE_COMMAND_POST_WRITE_1) {
      BrotliDecoderCompoundDictionary * addon = s->compound_dictionary;
      if (addon && (addon->br_length != addon->br_copied)) {
        s->pos += CopyFromCompoundDictionary(s, s->pos);
        if (s->pos >= s->ringbuffer_size)
          continue;
      }
      if (s->meta_block_remaining_len == 0) {
        s->state = BROTLI_STATE_METABLOCK_DONE;
      } else {
        s->state = BROTLI_STATE_COMMAND_BEGIN;
      }
      break;
    } else
      if (s->state == BROTLI_STATE_COMMAND_POST_WRITE_2) {
        s->state = BROTLI_STATE_COMMAND_POST_WRAP_COPY;
      } else {
        if (s->loop_counter == 0) {
          if (s->meta_block_remaining_len == 0) {
            s->state = BROTLI_STATE_METABLOCK_DONE;
          } else {
            s->state = BROTLI_STATE_COMMAND_POST_DECODE_LITERALS;
          }
          break;
        }
        s->state = BROTLI_STATE_COMMAND_INNER;
      }
    break;
    case BROTLI_STATE_METABLOCK_DONE:
      if (s->meta_block_remaining_len < 0) {
        result = ((void)(0), BROTLI_DECODER_ERROR_FORMAT_BLOCK_LENGTH_2);
        break;
      }
    BrotliDecoderStateCleanupAfterMetablock(s);
    if (!s->is_last_metablock) {
      s->state = BROTLI_STATE_METABLOCK_BEGIN;
      break;
    }
    if (!BrotliJumpToByteBoundary(br)) {
      result = ((void)(0), BROTLI_DECODER_ERROR_FORMAT_PADDING_2);
      break;
    }
    if (s->buffer_length == 0) {
      BrotliBitReaderUnload(br);
      *available_in = BrotliBitReaderGetAvailIn(br);
      *next_in = br->next_in;
    }
    s->state = BROTLI_STATE_DONE;
    case BROTLI_STATE_DONE:
      if (s->ringbuffer != 0) {
        result = WriteRingBuffer(s, available_out, next_out, total_out, 1);
        if (result != BROTLI_DECODER_SUCCESS) {
          break;
        }
      }
    return SaveErrorCode(s, (result), input_size - *available_in);
    }
  }
  return SaveErrorCode(s, (result), input_size - *available_in);
}

c_fn int BrotliDecoderHasMoreOutput(const BrotliDecoderStateInternal * s) {
  if ((int)s->error_code < 0) {
    return 0;
  }
  return (!!(s->ringbuffer != 0 && UnwrittenBytes(s, 0) != 0) ? 1 : 0);
}

c_fn const uint8_t * BrotliDecoderTakeOutput(BrotliDecoderStateInternal * s, size_t * size) {
  uint8_t * result = 0;
  size_t available_out = *size ? *size : 1U << 24;
  size_t requested_out = available_out;
  BrotliDecoderErrorCode status;
  if ((s->ringbuffer == 0) || ((int)s->error_code < 0)) {
    *size = 0;
    return 0;
  }
  WrapRingBuffer(s);
  status = WriteRingBuffer(s, &available_out, &result, 0, 1);
  if (status == BROTLI_DECODER_SUCCESS || status == BROTLI_DECODER_NEEDS_MORE_OUTPUT) {
    *size = requested_out - available_out;
  } else {
    if ((int)status < 0)
      SaveErrorCode(s, status, 0);
    *size = 0;
    result = 0;
  }
  return result;
}

c_fn int BrotliDecoderIsUsed(const BrotliDecoderStateInternal * s) {
  return (!!(s->state != BROTLI_STATE_UNINITED || BrotliGetAvailableBits(&s->br) != 0) ? 1 : 0);
}

c_fn int BrotliDecoderIsFinished(const BrotliDecoderStateInternal * s) {
  return (!!(s->state == BROTLI_STATE_DONE) ? 1 : 0) && !BrotliDecoderHasMoreOutput(s);
}

c_fn BrotliDecoderErrorCode BrotliDecoderGetErrorCode(const BrotliDecoderStateInternal * s) {
  return (BrotliDecoderErrorCode)s->error_code;
}

c_fn const char * BrotliDecoderErrorString(BrotliDecoderErrorCode c) {
  switch (c) {
  case BROTLI_DECODER_NO_ERROR:
    return "_NO_ERROR";
  case BROTLI_DECODER_SUCCESS:
    return "_SUCCESS";
  case BROTLI_DECODER_NEEDS_MORE_INPUT:
    return "_NEEDS_MORE_INPUT";
  case BROTLI_DECODER_NEEDS_MORE_OUTPUT:
    return "_NEEDS_MORE_OUTPUT";
  case BROTLI_DECODER_ERROR_FORMAT_EXUBERANT_NIBBLE:
    return "_ERROR_FORMAT_EXUBERANT_NIBBLE";
  case BROTLI_DECODER_ERROR_FORMAT_RESERVED:
    return "_ERROR_FORMAT_RESERVED";
  case BROTLI_DECODER_ERROR_FORMAT_EXUBERANT_META_NIBBLE:
    return "_ERROR_FORMAT_EXUBERANT_META_NIBBLE";
  case BROTLI_DECODER_ERROR_FORMAT_SIMPLE_HUFFMAN_ALPHABET:
    return "_ERROR_FORMAT_SIMPLE_HUFFMAN_ALPHABET";
  case BROTLI_DECODER_ERROR_FORMAT_SIMPLE_HUFFMAN_SAME:
    return "_ERROR_FORMAT_SIMPLE_HUFFMAN_SAME";
  case BROTLI_DECODER_ERROR_FORMAT_CL_SPACE:
    return "_ERROR_FORMAT_CL_SPACE";
  case BROTLI_DECODER_ERROR_FORMAT_HUFFMAN_SPACE:
    return "_ERROR_FORMAT_HUFFMAN_SPACE";
  case BROTLI_DECODER_ERROR_FORMAT_CONTEXT_MAP_REPEAT:
    return "_ERROR_FORMAT_CONTEXT_MAP_REPEAT";
  case BROTLI_DECODER_ERROR_FORMAT_BLOCK_LENGTH_1:
    return "_ERROR_FORMAT_BLOCK_LENGTH_1";
  case BROTLI_DECODER_ERROR_FORMAT_BLOCK_LENGTH_2:
    return "_ERROR_FORMAT_BLOCK_LENGTH_2";
  case BROTLI_DECODER_ERROR_FORMAT_TRANSFORM:
    return "_ERROR_FORMAT_TRANSFORM";
  case BROTLI_DECODER_ERROR_FORMAT_DICTIONARY:
    return "_ERROR_FORMAT_DICTIONARY";
  case BROTLI_DECODER_ERROR_FORMAT_WINDOW_BITS:
    return "_ERROR_FORMAT_WINDOW_BITS";
  case BROTLI_DECODER_ERROR_FORMAT_PADDING_1:
    return "_ERROR_FORMAT_PADDING_1";
  case BROTLI_DECODER_ERROR_FORMAT_PADDING_2:
    return "_ERROR_FORMAT_PADDING_2";
  case BROTLI_DECODER_ERROR_FORMAT_DISTANCE:
    return "_ERROR_FORMAT_DISTANCE";
  case BROTLI_DECODER_ERROR_FORMAT_BLOCK_SWITCH:
    return "_ERROR_FORMAT_BLOCK_SWITCH";
  case BROTLI_DECODER_ERROR_COMPOUND_DICTIONARY:
    return "_ERROR_COMPOUND_DICTIONARY";
  case BROTLI_DECODER_ERROR_DICTIONARY_NOT_SET:
    return "_ERROR_DICTIONARY_NOT_SET";
  case BROTLI_DECODER_ERROR_INVALID_ARGUMENTS:
    return "_ERROR_INVALID_ARGUMENTS";
  case BROTLI_DECODER_ERROR_ALLOC_CONTEXT_MODES:
    return "_ERROR_ALLOC_CONTEXT_MODES";
  case BROTLI_DECODER_ERROR_ALLOC_TREE_GROUPS:
    return "_ERROR_ALLOC_TREE_GROUPS";
  case BROTLI_DECODER_ERROR_ALLOC_CONTEXT_MAP:
    return "_ERROR_ALLOC_CONTEXT_MAP";
  case BROTLI_DECODER_ERROR_ALLOC_RING_BUFFER_1:
    return "_ERROR_ALLOC_RING_BUFFER_1";
  case BROTLI_DECODER_ERROR_ALLOC_RING_BUFFER_2:
    return "_ERROR_ALLOC_RING_BUFFER_2";
  case BROTLI_DECODER_ERROR_ALLOC_BLOCK_TYPE_TREES:
    return "_ERROR_ALLOC_BLOCK_TYPE_TREES";
  case BROTLI_DECODER_ERROR_UNREACHABLE:
    return "_ERROR_UNREACHABLE";
  default:
    return "INVALID";
  }
}

c_fn uint32_t BrotliDecoderVersion(void) {
  return ((1 << 24) | (2 << 12) | 0);
}

c_fn void BrotliDecoderSetMetadataCallbacks(BrotliDecoderStateInternal * state, brotli_decoder_metadata_start_func start_func, brotli_decoder_metadata_chunk_func chunk_func, void * opaque) {
  state->metadata_start_func = start_func;
  state->metadata_chunk_func = chunk_func;
  state->metadata_callback_opaque = opaque;
}

c_tu_end sourceTU

end Brotli.Decode
