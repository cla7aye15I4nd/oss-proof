import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.Encode

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/enc/encode.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef void * (*brotli_alloc_func)(void *, size_t);

c_typedef void (*brotli_free_func)(void *, void *);

c_enum BrotliSharedDictionaryType { BROTLI_SHARED_DICTIONARY_RAW = 0, BROTLI_SHARED_DICTIONARY_SERIALIZED = 1 };

c_typedef enum BrotliSharedDictionaryType BrotliSharedDictionaryType;

c_enum BrotliEncoderMode { BROTLI_MODE_GENERIC = 0, BROTLI_MODE_TEXT = 1, BROTLI_MODE_FONT = 2 };

c_typedef enum BrotliEncoderMode BrotliEncoderMode;

c_enum BrotliEncoderBase64Mode { BROTLI_BASE64_MODE_DISABLED = 0, BROTLI_BASE64_MODE_DETECTION = 1 };

c_enum BrotliEncoderSimdHasher { BROTLI_SIMD_HASHER_DEFAULT = 0, BROTLI_SIMD_HASHER_ENABLE = 1, BROTLI_SIMD_HASHER_DISABLE = 2 };

c_typedef enum BrotliEncoderSimdHasher BrotliEncoderSimdHasher;

c_enum BrotliEncoderOperation { BROTLI_OPERATION_PROCESS = 0, BROTLI_OPERATION_FLUSH = 1, BROTLI_OPERATION_FINISH = 2, BROTLI_OPERATION_EMIT_METADATA = 3 };

c_typedef enum BrotliEncoderOperation BrotliEncoderOperation;

c_enum BrotliEncoderParameter {
  BROTLI_PARAM_MODE = 0,
  BROTLI_PARAM_QUALITY = 1,
  BROTLI_PARAM_LGWIN = 2,
  BROTLI_PARAM_LGBLOCK = 3,
  BROTLI_PARAM_DISABLE_LITERAL_CONTEXT_MODELING = 4,
  BROTLI_PARAM_SIZE_HINT = 5,
  BROTLI_PARAM_LARGE_WINDOW = 6,
  BROTLI_PARAM_NPOSTFIX = 7,
  BROTLI_PARAM_NDIRECT = 8,
  BROTLI_PARAM_STREAM_OFFSET = 9,
  BROTLI_PARAM_BASE64_MODE = 10,
  BROTLI_PARAM_MAX_BASE64_REGIONS = 11,
  BROTLI_PARAM_SIMD_HASHER = 12,
  BROTLI_PARAM_HASHER_OPT = 13,
  BROTLI_PARAM_MIN_BASE64_REGION_LEN = 14
};

c_typedef enum BrotliEncoderParameter BrotliEncoderParameter;

c_fwd struct BrotliEncoderStateStruct;

c_typedef struct BrotliEncoderStateStruct BrotliEncoderState;

c_proto int BrotliEncoderSetParameter(BrotliEncoderState * state, BrotliEncoderParameter param, uint32_t value);

c_proto BrotliEncoderState * BrotliEncoderCreateInstance(brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque);

c_proto void BrotliEncoderDestroyInstance(BrotliEncoderState * state);

c_fwd struct BrotliEncoderPreparedDictionaryStruct;

c_typedef struct BrotliEncoderPreparedDictionaryStruct BrotliEncoderPreparedDictionary;

c_proto BrotliEncoderPreparedDictionary * BrotliEncoderPrepareDictionary(BrotliSharedDictionaryType type, size_t data_size, const uint8_t * data, int quality, brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque);

c_proto void BrotliEncoderDestroyPreparedDictionary(BrotliEncoderPreparedDictionary * dictionary);

c_proto int BrotliEncoderAttachPreparedDictionary(BrotliEncoderState * state, const BrotliEncoderPreparedDictionary * dictionary);

c_proto size_t BrotliEncoderMaxCompressedSize(size_t input_size);

c_proto int BrotliEncoderCompress(int quality, int lgwin, BrotliEncoderMode mode, size_t input_size, const uint8_t * input_buffer, size_t * encoded_size, uint8_t * encoded_buffer);

c_proto int BrotliEncoderCompressStream(BrotliEncoderState * state, BrotliEncoderOperation op, size_t * available_in, const uint8_t * * next_in, size_t * available_out, uint8_t * * next_out, size_t * total_out);

c_proto int BrotliEncoderIsFinished(BrotliEncoderState * state);

c_proto int BrotliEncoderHasMoreOutput(BrotliEncoderState * state);

c_proto const uint8_t * BrotliEncoderTakeOutput(BrotliEncoderState * state, size_t * size);

c_proto size_t C2L_HIDDEN BrotliEncoderEstimatePeakMemoryUsage(int quality, int lgwin, size_t input_size);

c_proto size_t C2L_HIDDEN BrotliEncoderGetPreparedDictionarySize(const BrotliEncoderPreparedDictionary * dictionary);

c_proto uint32_t BrotliEncoderVersion(void);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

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

c_enum ContextType { CONTEXT_LSB6 = 0, CONTEXT_MSB6 = 1, CONTEXT_UTF8 = 2, CONTEXT_SIGNED = 3 };

c_typedef enum ContextType ContextType;

c_global extern const uint8_t _kBrotliContextLookupTable[2048];

c_typedef const uint8_t * ContextLut;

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

c_struct BrotliDictionary {
  uint8_t size_bits_by_length[32];
  uint32_t offsets_by_length[32];
  size_t data_size;
  const uint8_t * data;
};

c_typedef struct BrotliDictionary BrotliDictionary;

c_struct MemoryManager {
  brotli_alloc_func alloc_func;
  brotli_free_func free_func;
  void * opaque;
};

c_typedef struct MemoryManager MemoryManager;

c_proto void C2L_HIDDEN BrotliInitMemoryManager(MemoryManager * m, brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque);

c_proto void * C2L_HIDDEN BrotliAllocate(MemoryManager * m, size_t n);

c_proto void C2L_HIDDEN BrotliFree(MemoryManager * m, void * p);

c_proto void C2L_HIDDEN BrotliWipeOutMemoryManager(MemoryManager * m);

c_proto void * C2L_HIDDEN BrotliBootstrapAlloc(size_t size, brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque);

c_proto void C2L_HIDDEN BrotliBootstrapFree(void * address, MemoryManager * m);

c_global static const uint32_t kPreparedDictionaryMagic = 3736923616U;

c_global static const uint32_t kSharedDictionaryMagic = 3736923617U;

c_global static const uint32_t kManagedDictionaryMagic = 3736923618U;

c_global static const uint32_t kLeanPreparedDictionaryMagic = 3736923619U;

c_global static const uint64_t kPreparedDictionaryHashMul64Long = ((((uint64_t)(534993531U)) << 32) | 3545734099U);

c_struct PreparedDictionary {
  uint32_t magic;
  uint32_t num_items;
  uint32_t source_size;
  uint32_t hash_bits;
  uint32_t bucket_bits;
  uint32_t slot_bits;
};

c_typedef struct PreparedDictionary PreparedDictionary;

c_proto PreparedDictionary * C2L_HIDDEN CreatePreparedDictionary(MemoryManager * m, const uint8_t * source, size_t source_size);

c_proto void C2L_HIDDEN DestroyPreparedDictionary(MemoryManager * m, PreparedDictionary * dictionary);

c_struct PreparedDictionaryView {
  const uint32_t * slot_offsets;
  const uint16_t * heads;
  const uint32_t * items;
  const uint8_t * source;
  uint32_t source_size;
  uint32_t hash_shift;
  uint32_t slot_mask;
  uint64_t hash_mask;
};

c_typedef struct PreparedDictionaryView PreparedDictionaryView;

c_struct CompoundDictionary {
  size_t num_chunks;
  size_t total_size;
  const PreparedDictionary * chunks[16];
  PreparedDictionaryView chunk_views[16];
  const uint8_t * chunk_source[16];
  size_t chunk_offsets[16];
  size_t num_prepared_instances_;
  PreparedDictionary * prepared_instances_[16];
};

c_typedef struct CompoundDictionary CompoundDictionary;

c_proto int C2L_HIDDEN AttachPreparedDictionary(CompoundDictionary * compound, const PreparedDictionary * dictionary);

c_struct DictWord {
  uint8_t len;
  uint8_t transform;
  uint16_t idx;
};

c_typedef struct DictWord DictWord;

c_struct BrotliTrieNode {
  uint8_t single;
  uint8_t c;
  uint8_t len_;
  uint32_t idx_;
  uint32_t sub;
};

c_typedef struct BrotliTrieNode BrotliTrieNode;

c_struct BrotliTrie {
  BrotliTrieNode * pool;
  size_t pool_capacity;
  size_t pool_size;
  BrotliTrieNode root;
};

c_typedef struct BrotliTrie BrotliTrie;

c_fwd struct ContextualEncoderDictionary;

c_struct BrotliEncoderDictionary {
  const BrotliDictionary * words;
  uint32_t num_transforms;
  uint32_t cutoffTransformsCount;
  uint64_t cutoffTransforms;
  const uint16_t * hash_table_words;
  const uint8_t * hash_table_lengths;
  const uint16_t * buckets;
  const DictWord * dict_words;
  BrotliTrie trie;
  int has_words_heavy;
  const struct ContextualEncoderDictionary * parent;
  uint16_t * hash_table_data_words_;
  uint8_t * hash_table_data_lengths_;
  size_t buckets_alloc_size_;
  uint16_t * buckets_data_;
  size_t dict_words_alloc_size_;
  DictWord * dict_words_data_;
  BrotliDictionary * words_instance_;
};

c_typedef struct BrotliEncoderDictionary BrotliEncoderDictionary;

c_struct ContextualEncoderDictionary {
  int context_based;
  uint8_t num_dictionaries;
  uint8_t context_map[64];
  const BrotliEncoderDictionary * dict[64];
  size_t num_instances_;
  BrotliEncoderDictionary instance_;
  BrotliEncoderDictionary * instances_;
};

c_typedef struct ContextualEncoderDictionary ContextualEncoderDictionary;

c_struct SharedEncoderDictionary {
  uint32_t magic;
  CompoundDictionary compound;
  ContextualEncoderDictionary contextual;
  int max_quality;
};

c_typedef struct SharedEncoderDictionary SharedEncoderDictionary;

c_struct ManagedDictionary {
  uint32_t magic;
  MemoryManager memory_manager_;
  uint32_t * dictionary;
};

c_typedef struct ManagedDictionary ManagedDictionary;

c_proto void C2L_HIDDEN BrotliInitSharedEncoderDictionary(SharedEncoderDictionary * dict);

c_proto void C2L_HIDDEN BrotliCleanupSharedEncoderDictionary(MemoryManager * m, SharedEncoderDictionary * dict);

c_proto ManagedDictionary * C2L_HIDDEN BrotliCreateManagedDictionary(brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque);

c_proto void C2L_HIDDEN BrotliDestroyManagedDictionary(ManagedDictionary * dictionary);

c_struct BrotliHasherParams {
  int type;
  int bucket_bits;
  int block_bits;
  int num_last_distances_to_check;
};

c_typedef struct BrotliHasherParams BrotliHasherParams;

c_struct BrotliDistanceParams {
  uint32_t distance_postfix_bits;
  uint32_t num_direct_distance_codes;
  uint32_t alphabet_size_max;
  uint32_t alphabet_size_limit;
  size_t max_distance;
};

c_typedef struct BrotliDistanceParams BrotliDistanceParams;

c_struct BrotliEncoderParams {
  BrotliEncoderMode mode;
  int quality;
  int lgwin;
  int lgblock;
  size_t stream_offset;
  size_t size_hint;
  int disable_literal_context_modeling;
  int large_window;
  BrotliHasherParams hasher;
  BrotliDistanceParams dist;
  SharedEncoderDictionary dictionary;
  int base64_mode;
  size_t max_base64_regions;
  size_t min_base64_region_len;
  BrotliEncoderSimdHasher simd_hasher;
  int hasher_opt;
};

c_typedef struct BrotliEncoderParams BrotliEncoderParams;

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

c_pp "static inline size_t FindMatchLengthWithLimit(const uint8_t *, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline size_t FindMatchLengthWithLimit(const uint8_t * s1, const uint8_t * s2, size_t limit) {
  const uint8_t * s1_orig = s1;
  for (; limit >= 8; limit -= 8) {
    uint64_t x = BrotliUnalignedRead64(s2) ^ BrotliUnalignedRead64(s1);
    s2 += 8;
    if (x != 0) {
      size_t matching_bits = (size_t)__builtin_ctzll(x);
      return (size_t)(s1 - s1_orig) + (matching_bits >> 3);
    }
    s1 += 8;
  }
  while (limit && *s1 == *s2) {
    limit.-;
    ++s2;
    ++s1;
  }
  return (size_t)(s1 - s1_orig);
}

c_global static const uint32_t kHashMul32 = 506832829;

c_global static const uint64_t kHashMul64 = ((((uint64_t)(534993531U)) << 32) | 3545734099U);

c_pp "static inline uint32_t Hash14(const uint8_t *) __attribute__((always_inline));"
c_fn static inline uint32_t Hash14(const uint8_t * data) {
  uint32_t h = BrotliUnalignedRead32(data) * kHashMul32;
  return h >> (32 - 14);
}

c_pp "static inline uint32_t Hash15(const uint8_t *) __attribute__((always_inline));"
c_fn static inline uint32_t Hash15(const uint8_t * data) {
  uint32_t h = BrotliUnalignedRead32(data) * kHashMul32;
  return h >> (32 - 15);
}

c_typedef __c_aligned(16) __c_vector(16) long long __m128i;

c_typedef __c_aligned(1) __c_vector(16) long long __m128i_u;

c_typedef __c_vector(16) char __v16qi;

c_pp "static inline __m128i _mm_cmpeq_epi8(__m128i, __m128i) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline __m128i _mm_cmpeq_epi8(__m128i __a, __m128i __b) {
  return (__m128i)((__v16qi)__a == (__v16qi)__b);
}

c_fwd struct __loadu_si128;

c_pp "struct __attribute__((may_alias)) __loadu_si128;"
c_struct __loadu_si128 {
  __m128i_u __v;
} c_packed;

c_pp "static inline __m128i _mm_loadu_si128(const __m128i_u *) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline __m128i _mm_loadu_si128(const __m128i_u * __p) {
  return ((const struct __loadu_si128 *)__p)->__v;
}

c_pp "static inline __m128i _mm_set_epi8(char, char, char, char, char, char, char, char, char, char, char, char, char, char, char, char) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline __m128i _mm_set_epi8(char __b15, char __b14, char __b13, char __b12, char __b11, char __b10, char __b9, char __b8, char __b7, char __b6, char __b5, char __b4, char __b3, char __b2, char __b1, char __b0) {
  return (__m128i)(__v16qi){
  __b0, __b1, __b2, __b3, __b4, __b5, __b6, __b7,
  __b8, __b9, __b10, __b11, __b12, __b13, __b14, __b15
};
}

c_pp "static inline __m128i _mm_set1_epi8(char) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline __m128i _mm_set1_epi8(char __b) {
  return _mm_set_epi8(__b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b, __b);
}

c_pp "static inline int _mm_movemask_epi8(__m128i) __attribute__((always_inline, target(\"sse2,no-evex512\")));"
c_fn static inline int _mm_movemask_epi8(__m128i __a) {
  return __builtin_ia32_pmovmskb128((__v16qi)__a);
}

c_pp "static inline uint64_t GetMatchingTagMask(size_t, const uint8_t, const uint8_t *restrict, const size_t) __attribute__((always_inline));"
c_fn static inline uint64_t GetMatchingTagMask(size_t chunk_count, const uint8_t tag, const uint8_t * restrict tag_bucket, const size_t head) {
  uint64_t matches = 0;
  const __m128i comparison_mask = _mm_set1_epi8((char)tag);
  size_t i;
  for (i = 0; i < chunk_count && i < 4; i++) {
    const __m128i chunk = _mm_loadu_si128((const __m128i *)(const void *)(tag_bucket + 16 * i));
    const __m128i equal_mask = _mm_cmpeq_epi8(chunk, comparison_mask);
    matches |= (uint64_t)_mm_movemask_epi8(equal_mask) << 16 * i;
  }
  if (chunk_count == 1)
    return BrotliRotateRight16((uint16_t)matches, head);
  if (chunk_count == 2)
    return BrotliRotateRight32((uint32_t)matches, head);
  return BrotliRotateRight64(matches, head);
}

c_pp "static inline size_t MaxHashTableSize(int) __attribute__((always_inline));"
c_fn static inline size_t MaxHashTableSize(int quality) {
  return quality == 0 ? 1 << 15 : 1 << 17;
}

c_pp "static inline size_t MaxZopfliLen(const BrotliEncoderParams *) __attribute__((always_inline));"
c_fn static inline size_t MaxZopfliLen(const BrotliEncoderParams * params) {
  return params->quality <= 10 ? 150 : 325;
}

c_pp "static inline size_t MaxZopfliCandidates(const BrotliEncoderParams *) __attribute__((always_inline));"
c_fn static inline size_t MaxZopfliCandidates(const BrotliEncoderParams * params) {
  return params->quality <= 10 ? 1 : 5;
}

c_pp "static inline void SanitizeParams(BrotliEncoderParams *) __attribute__((always_inline));"
c_fn static inline void SanitizeParams(BrotliEncoderParams * params) {
  params->quality = (brotli_min_int((11), ((brotli_max_int((0), (params->quality))))));
  if (params->quality <= 2) {
    params->large_window = 0;
  }
  if (params->lgwin < 10) {
    params->lgwin = 10;
  } else {
    int max_lgwin = params->large_window ? 30 : 24;
    if (params->lgwin > max_lgwin)
      params->lgwin = max_lgwin;
  }
}

c_pp "static inline int ComputeLgBlock(const BrotliEncoderParams *) __attribute__((always_inline));"
c_fn static inline int ComputeLgBlock(const BrotliEncoderParams * params) {
  int lgblock = params->lgblock;
  if (params->quality == 0 || params->quality == 1) {
    lgblock = params->lgwin;
  } else
    if (params->quality < 4) {
      lgblock = 14;
    } else
      if (lgblock == 0) {
        lgblock = 16;
        if (params->quality >= 9 && params->lgwin > lgblock) {
          lgblock = (brotli_min_int((18), (params->lgwin)));
        }
      } else {
        lgblock = (brotli_min_int((24), ((brotli_max_int((16), (lgblock))))));
      }
  return lgblock;
}

c_pp "static inline int ComputeRbBits(const BrotliEncoderParams *) __attribute__((always_inline));"
c_fn static inline int ComputeRbBits(const BrotliEncoderParams * params) {
  return 1 + (brotli_max_int((params->lgwin), (params->lgblock)));
}

c_pp "static inline size_t MaxMetablockSize(const BrotliEncoderParams *) __attribute__((always_inline));"
c_fn static inline size_t MaxMetablockSize(const BrotliEncoderParams * params) {
  int bits = (brotli_min_int((ComputeRbBits(params)), (24)));
  return (size_t)1 << bits;
}

c_pp "static inline size_t LiteralSpreeLengthForSparseSearch(const BrotliEncoderParams *) __attribute__((always_inline));"
c_fn static inline size_t LiteralSpreeLengthForSparseSearch(const BrotliEncoderParams * params) {
  return params->quality < 9 ? 64 : 512;
}

c_pp "static inline int ShouldUseSimdHasher(const BrotliEncoderParams *) __attribute__((always_inline));"
c_fn static inline int ShouldUseSimdHasher(const BrotliEncoderParams * params) {
  if (params->simd_hasher == BROTLI_SIMD_HASHER_DISABLE) {
    return 0;
  }
  int max_quality = 6;
  if (params->simd_hasher == BROTLI_SIMD_HASHER_ENABLE) {
    max_quality = 7;
  }
  return (!!(params->quality <= max_quality) ? 1 : 0);
}

c_pp "static inline void ChooseHasher(const BrotliEncoderParams *, BrotliHasherParams *) __attribute__((always_inline));"
c_fn static inline void ChooseHasher(const BrotliEncoderParams * params, BrotliHasherParams * hparams) {
  if (params->quality > 9) {
    hparams->type = 10;
  } else
    if (params->quality == 4 && params->size_hint >= (1 << 20)) {
      hparams->type = 54;
    } else
      if (params->quality < 5) {
        hparams->type = params->quality;
      } else
        if (params->lgwin <= 16) {
          hparams->type = params->quality < 7 ? 40 : params->quality < 9 ? 41 : 42;
        } else
          if (params->size_hint >= (1 << 20) && params->lgwin >= 19) {
            hparams->type = ShouldUseSimdHasher(params) ? 68 : 6;
            hparams->block_bits = params->quality - 1;
            hparams->bucket_bits = 15;
            hparams->num_last_distances_to_check = params->quality < 7 ? 4 : params->quality < 9 ? 10 : 16;
          } else {
            hparams->type = ShouldUseSimdHasher(params) ? (params->hasher_opt ? 59 : 58) : 5;
            hparams->block_bits = params->quality - 1;
            hparams->bucket_bits = params->quality < 7 ? 14 : 15;
            hparams->num_last_distances_to_check = params->quality < 7 ? 4 : params->quality < 9 ? 10 : 16;
          }
  if (params->lgwin > 24) {
    if (hparams->type == 3) {
      hparams->type = 35;
    }
    if (hparams->type == 54) {
      hparams->type = 55;
    }
    if (hparams->type == 6 || hparams->type == 68) {
      hparams->type = 65;
    }
  }
}

c_global static const uint32_t kInvalidMatch = 268435455;

c_proto int C2L_HIDDEN BrotliFindAllStaticDictionaryMatches(const BrotliEncoderDictionary * dictionary, const uint8_t * data, size_t min_length, size_t max_length, uint32_t * matches);

c_typedef struct {
  size_t start_literal_pos;
  size_t length;
} Base64Region;

c_typedef struct {
  void * extra[4];
  int is_setup_;
  size_t dict_num_lookups;
  size_t dict_num_matches;
  BrotliHasherParams params;
  int is_prepared_;
  Base64Region * base64_regions;
  size_t num_base64_regions;
} HasherCommon;

c_global static const uint32_t kCutoffTransformsCount = 10;

c_global static const uint64_t kCutoffTransforms = ((((uint64_t)(119230986)) << 32) | 3660395008U);

c_struct HasherSearchResult {
  size_t len;
  size_t distance;
  size_t score;
  int len_code_delta;
};

c_typedef struct HasherSearchResult HasherSearchResult;

c_pp "static inline void PrepareDistanceCache(int *restrict, const int) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCache(int * restrict distance_cache, const int num_distances) {
  if (num_distances > 4) {
    int last_distance = distance_cache[0];
    distance_cache[4] = last_distance - 1;
    distance_cache[5] = last_distance + 1;
    distance_cache[6] = last_distance - 2;
    distance_cache[7] = last_distance + 2;
    distance_cache[8] = last_distance - 3;
    distance_cache[9] = last_distance + 3;
    if (num_distances > 10) {
      int next_last_distance = distance_cache[1];
      distance_cache[10] = next_last_distance - 1;
      distance_cache[11] = next_last_distance + 1;
      distance_cache[12] = next_last_distance - 2;
      distance_cache[13] = next_last_distance + 2;
      distance_cache[14] = next_last_distance - 3;
      distance_cache[15] = next_last_distance + 3;
    }
  }
}

c_pp "static inline size_t BackwardReferenceScore(size_t, size_t) __attribute__((always_inline));"
c_fn static inline size_t BackwardReferenceScore(size_t copy_length, size_t backward_reference_offset) {
  return (30 * 8 * (sizeof(size_t))) + 135 * (size_t)copy_length - 30 * Log2FloorNonZero(backward_reference_offset);
}

c_pp "static inline size_t MinimumBetterLength(size_t) __attribute__((always_inline));"
c_fn static inline size_t MinimumBetterLength(size_t score) {
  return (score - ((30 * 8 * (sizeof(size_t))) + 15)) / 135;
}

c_pp "static inline size_t BackwardReferenceScoreUsingLastDistance(size_t) __attribute__((always_inline));"
c_fn static inline size_t BackwardReferenceScoreUsingLastDistance(size_t copy_length) {
  return 135 * (size_t)copy_length + (30 * 8 * (sizeof(size_t))) + 15;
}

c_pp "static inline size_t BackwardReferencePenaltyUsingLastDistance(size_t) __attribute__((always_inline));"
c_fn static inline size_t BackwardReferencePenaltyUsingLastDistance(size_t distance_short_code) {
  return (size_t)39 + ((117264 >> (distance_short_code & 14)) & 14);
}

c_pp "static inline int TestStaticDictionaryItem(const BrotliEncoderDictionary *, size_t, size_t, const uint8_t *, size_t, size_t, size_t, HasherSearchResult *) __attribute__((always_inline));"
c_fn static inline int TestStaticDictionaryItem(const BrotliEncoderDictionary * dictionary, size_t len, size_t word_idx, const uint8_t * data, size_t max_length, size_t max_backward, size_t max_distance, HasherSearchResult * out) {
  size_t offset;
  size_t matchlen;
  size_t backward;
  size_t score;
  offset = dictionary->words->offsets_by_length[len] + len * word_idx;
  if (len > max_length) {
    return 0;
  }
  matchlen = FindMatchLengthWithLimit(data, &dictionary->words->data[offset], len);
  if (matchlen + dictionary->cutoffTransformsCount <= len || matchlen == 0) {
    return 0;
  }
  {
    size_t cut = len - matchlen;
    size_t transform_id = (cut << 2) + (size_t)((dictionary->cutoffTransforms >> (cut * 6)) & 63);
    backward = max_backward + 1 + word_idx + (transform_id << dictionary->words->size_bits_by_length[len]);
  }
  if (backward > max_distance) {
    return 0;
  }
  score = BackwardReferenceScore(matchlen, backward);
  if (score < out->score) {
    return 0;
  }
  out->len = matchlen;
  out->len_code_delta = (int)len - (int)matchlen;
  out->distance = backward;
  out->score = score;
  return 1;
}

c_pp "static inline void SearchInStaticDictionary(const BrotliEncoderDictionary *, HasherCommon *, const uint8_t *, size_t, size_t, size_t, HasherSearchResult *, int) __attribute__((always_inline));"
c_fn static inline void SearchInStaticDictionary(const BrotliEncoderDictionary * dictionary, HasherCommon * common, const uint8_t * data, size_t max_length, size_t max_backward, size_t max_distance, HasherSearchResult * out, int shallow) {
  size_t key;
  size_t i;
  if (common->dict_num_matches < (common->dict_num_lookups >> 7)) {
    return;
  }
  key = Hash14(data) << 1;
  for (i = 0; i < (shallow ? 1U : 2U); ++i, ++key) {
    common->dict_num_lookups++;
    if (dictionary->hash_table_lengths[key] != 0) {
      int item_matches = TestStaticDictionaryItem(dictionary, dictionary->hash_table_lengths[key], dictionary->hash_table_words[key], data, max_length, max_backward, max_distance, out);
      if (item_matches) {
        common->dict_num_matches++;
      }
    }
  }
}

c_struct BackwardMatch {
  uint32_t distance;
  uint32_t length_and_code;
};

c_typedef struct BackwardMatch BackwardMatch;

c_pp "static inline void InitBackwardMatch(BackwardMatch *, size_t, size_t) __attribute__((always_inline));"
c_fn static inline void InitBackwardMatch(BackwardMatch * self, size_t dist, size_t len) {
  self->distance = (uint32_t)dist;
  self->length_and_code = (uint32_t)(len << 5);
}

c_pp "static inline void InitDictionaryBackwardMatch(BackwardMatch *, size_t, size_t, size_t) __attribute__((always_inline));"
c_fn static inline void InitDictionaryBackwardMatch(BackwardMatch * self, size_t dist, size_t len, size_t len_code) {
  self->distance = (uint32_t)dist;
  self->length_and_code = (uint32_t)((len << 5) | (len == len_code ? 0 : len_code));
}

c_pp "static inline size_t BackwardMatchLength(const BackwardMatch *) __attribute__((always_inline));"
c_fn static inline size_t BackwardMatchLength(const BackwardMatch * self) {
  return self->length_and_code >> 5;
}

c_pp "static inline size_t BackwardMatchLengthCode(const BackwardMatch *) __attribute__((always_inline));"
c_fn static inline size_t BackwardMatchLengthCode(const BackwardMatch * self) {
  size_t code = self->length_and_code & 31;
  return code ? code : BackwardMatchLength(self);
}

c_pp "static inline size_t HashTypeLengthH10(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH10(void) {
  return 4;
}

c_pp "static inline size_t StoreLookaheadH10(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH10(void) {
  return 128;
}

c_fn static uint32_t HashBytesH10(const uint8_t * restrict data) {
  uint32_t h = BrotliUnalignedRead32(data) * kHashMul32;
  return h >> (32 - 17);
}

c_struct H10 {
  size_t window_mask_;
  uint32_t * buckets_;
  uint32_t invalid_pos_;
  uint32_t * forest_;
};

c_typedef struct H10 H10;

c_fn static void InitializeH10(HasherCommon * common, H10 * restrict self, const BrotliEncoderParams * params) {
  self->buckets_ = (uint32_t *)common->extra[0];
  self->forest_ = (uint32_t *)common->extra[1];
  self->window_mask_ = (1U << params->lgwin) - 1U;
  self->invalid_pos_ = (uint32_t)(0 - self->window_mask_);
}

c_fn static void PrepareH10(H10 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint32_t invalid_pos = self->invalid_pos_;
  uint32_t i;
  uint32_t * restrict buckets = self->buckets_;
  (void)(data);
  (void)(one_shot);
  (void)(input_size);
  for (i = 0; i < (1 << 17); i++) {
    buckets[i] = invalid_pos;
  }
}

c_pp "static inline void HashMemAllocInBytesH10(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH10(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  size_t num_nodes = (size_t)1 << params->lgwin;
  if (one_shot && input_size < num_nodes) {
    num_nodes = input_size;
  }
  alloc_size[0] = (sizeof(uint32_t)) * (1 << 17);
  alloc_size[1] = 2 * (sizeof(uint32_t)) * num_nodes;
}

c_pp "static inline size_t LeftChildIndexH10(H10 *restrict, const size_t) __attribute__((always_inline));"
c_fn static inline size_t LeftChildIndexH10(H10 * restrict self, const size_t pos) {
  return 2 * (pos & self->window_mask_);
}

c_pp "static inline size_t RightChildIndexH10(H10 *restrict, const size_t) __attribute__((always_inline));"
c_fn static inline size_t RightChildIndexH10(H10 * restrict self, const size_t pos) {
  return 2 * (pos & self->window_mask_) + 1;
}

c_pp "static inline BackwardMatch * StoreAndFindMatchesH10(H10 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t, const size_t, size_t *const restrict, BackwardMatch *restrict) __attribute__((always_inline));"
c_fn static inline BackwardMatch * StoreAndFindMatchesH10(H10 * restrict self, const uint8_t * restrict data, const size_t cur_ix, const size_t ring_buffer_mask, const size_t max_length, const size_t max_backward, size_t *const restrict best_len, BackwardMatch * restrict matches) {
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  const size_t max_comp_len = (brotli_min_size_t((max_length), (128)));
  const int should_reroot_tree = (!!(max_length >= 128) ? 1 : 0);
  const uint32_t key = HashBytesH10(&data[cur_ix_masked]);
  uint32_t * restrict buckets = self->buckets_;
  uint32_t * restrict forest = self->forest_;
  size_t prev_ix = buckets[key];
  size_t node_left = LeftChildIndexH10(self, cur_ix);
  size_t node_right = RightChildIndexH10(self, cur_ix);
  size_t best_len_left = 0;
  size_t best_len_right = 0;
  size_t depth_remaining;
  if (should_reroot_tree) {
    buckets[key] = (uint32_t)cur_ix;
  }
  for (depth_remaining = 64; ; .-depth_remaining) {
    const size_t backward = cur_ix - prev_ix;
    const size_t prev_ix_masked = prev_ix & ring_buffer_mask;
    if (backward == 0 || backward > max_backward || depth_remaining == 0) {
      if (should_reroot_tree) {
        forest[node_left] = self->invalid_pos_;
        forest[node_right] = self->invalid_pos_;
      }
      break;
    }
    {
      const size_t cur_len = (brotli_min_size_t((best_len_left), (best_len_right)));
      size_t len;
      ;
      len = cur_len + FindMatchLengthWithLimit(&data[cur_ix_masked + cur_len], &data[prev_ix_masked + cur_len], max_length - cur_len);
      ;
      if (matches && len > *best_len) {
        *best_len = len;
        InitBackwardMatch(matches++, backward, len);
      }
      if (len >= max_comp_len) {
        if (should_reroot_tree) {
          forest[node_left] = forest[LeftChildIndexH10(self, prev_ix)];
          forest[node_right] = forest[RightChildIndexH10(self, prev_ix)];
        }
        break;
      }
      if (data[cur_ix_masked + len] > data[prev_ix_masked + len]) {
        best_len_left = len;
        if (should_reroot_tree) {
          forest[node_left] = (uint32_t)prev_ix;
        }
        node_left = RightChildIndexH10(self, prev_ix);
        prev_ix = forest[node_left];
      } else {
        best_len_right = len;
        if (should_reroot_tree) {
          forest[node_right] = (uint32_t)prev_ix;
        }
        node_right = LeftChildIndexH10(self, prev_ix);
        prev_ix = forest[node_right];
      }
    }
  }
  return matches;
}

c_pp "static inline size_t FindAllMatchesH10(H10 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, const BrotliEncoderParams *, BackwardMatch *) __attribute__((always_inline));"
c_fn static inline size_t FindAllMatchesH10(H10 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const BrotliEncoderParams * params, BackwardMatch * matches) {
  BackwardMatch *const orig_matches = matches;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t best_len = 1;
  const size_t short_match_max_backward = params->quality != 11 ? 16 : 64;
  size_t stop = cur_ix - short_match_max_backward;
  uint32_t dict_matches[38];
  size_t i;
  if (cur_ix < short_match_max_backward) {
    stop = 0;
  }
  for (i = cur_ix - 1; i > stop && best_len <= 2; .-i) {
    size_t prev_ix = i;
    const size_t backward = cur_ix - prev_ix;
    if ((__builtin_expect(backward > max_backward, 0))) {
      break;
    }
    prev_ix &= ring_buffer_mask;
    if (data[cur_ix_masked] != data[prev_ix] || data[cur_ix_masked + 1] != data[prev_ix + 1]) {
      continue;
    }
    {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len > best_len) {
        best_len = len;
        InitBackwardMatch(matches++, backward, len);
      }
    }
  }
  if (best_len < max_length) {
    matches = StoreAndFindMatchesH10(self, data, cur_ix, ring_buffer_mask, max_length, max_backward, &best_len, matches);
  }
  for (i = 0; i <= 37; ++i) {
    dict_matches[i] = kInvalidMatch;
  }
  {
    size_t minlen = (brotli_max_size_t((4), (best_len + 1)));
    if (BrotliFindAllStaticDictionaryMatches(dictionary, &data[cur_ix_masked], minlen, max_length, &dict_matches[0])) {
      size_t maxlen = (brotli_min_size_t((37), (max_length)));
      size_t l;
      for (l = minlen; l <= maxlen; ++l) {
        uint32_t dict_id = dict_matches[l];
        if (dict_id < kInvalidMatch) {
          size_t distance = dictionary_distance + (dict_id >> 5) + 1;
          if (distance <= params->dist.max_distance) {
            InitDictionaryBackwardMatch(matches++, distance, l, dict_id & 31);
          }
        }
      }
    }
  }
  return (size_t)(matches - orig_matches);
}

c_pp "static inline void StoreH10(H10 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH10(H10 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  const size_t max_backward = self->window_mask_ - 16 + 1;
  StoreAndFindMatchesH10(self, data, ix, mask, 128, max_backward, ((void *)0), ((void *)0));
}

c_pp "static inline void StoreRangeH10(H10 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH10(H10 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i = ix_start;
  size_t j = ix_start;
  if (ix_start + 63 <= ix_end) {
    i = ix_end - 63;
  }
  if (ix_start + 512 <= i) {
    for (; j < i; j += 8) {
      StoreH10(self, data, mask, j);
    }
  }
  for (; i < ix_end; ++i) {
    StoreH10(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH10(H10 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH10(H10 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH10() - 1 && position >= 128) {
    const size_t i_start = position - 128 + 1;
    const size_t i_end = (brotli_min_size_t((position), (i_start + num_bytes)));
    size_t i;
    for (i = i_start; i < i_end; ++i) {
      const size_t max_backward = self->window_mask_ - (brotli_max_size_t((16 - 1), (position - i)));
      StoreAndFindMatchesH10(self, ringbuffer, i, ringbuffer_mask, 128, max_backward, ((void *)0), ((void *)0));
    }
  }
}

c_pp "static inline size_t HashTypeLengthH2(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH2(void) {
  return 8;
}

c_pp "static inline size_t StoreLookaheadH2(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH2(void) {
  return 8;
}

c_fn static uint32_t HashBytesH2(const uint8_t * data) {
  const uint64_t h = ((BrotliUnalignedRead64(data) << (64 - 8 * 5)) * kHashMul64);
  return (uint32_t)(h >> (64 - 16));
}

c_struct H2 {
  HasherCommon * common;
  uint32_t * buckets_;
};

c_typedef struct H2 H2;

c_fn static void InitializeH2(HasherCommon * common, H2 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  (void)(params);
  self->buckets_ = (uint32_t *)common->extra[0];
}

c_fn static void PrepareH2(H2 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint32_t * restrict buckets = self->buckets_;
  size_t partial_prepare_threshold = (1 << 16) >> 5;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      const uint32_t key = HashBytesH2(&data[i]);
      if ((1 << 0) == 1) {
        buckets[key] = 0;
      } else {
        uint32_t j;
        for (j = 0; j < (1 << 0); ++j) {
          buckets[(key + (j << 3)) & ((1 << 16) - 1)] = 0;
        }
      }
    }
  } else {
    memset(buckets, 0, (sizeof(uint32_t)) * (1 << 16));
  }
}

c_pp "static inline void HashMemAllocInBytesH2(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH2(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  (void)(params);
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint32_t)) * (1 << 16);
}

c_pp "static inline void StoreH2(H2 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH2(H2 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  const uint32_t key = HashBytesH2(&data[ix & mask]);
  if ((1 << 0) == 1) {
    self->buckets_[key] = (uint32_t)ix;
  } else {
    const uint32_t off = ix & (((1 << 0) - 1) << 3);
    self->buckets_[(key + off) & ((1 << 16) - 1)] = (uint32_t)ix;
  }
}

c_pp "static inline void StoreRangeH2(H2 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH2(H2 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH2(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH2(H2 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH2(H2 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH2() - 1 && position >= 3) {
    StoreH2(self, ringbuffer, ringbuffer_mask, position - 3);
    StoreH2(self, ringbuffer, ringbuffer_mask, position - 2);
    StoreH2(self, ringbuffer, ringbuffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH2(H2 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH2(H2 * restrict self, int * restrict distance_cache) {
  (void)(self);
  (void)(distance_cache);
}

c_pp "static inline void FindLongestMatchH2(H2 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH2(H2 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint32_t * restrict buckets = self->buckets_;
  const size_t best_len_in = out->len;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  int compare_char = data[cur_ix_masked + best_len_in];
  size_t key = HashBytesH2(&data[cur_ix_masked]);
  size_t key_out;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = best_len_in;
  size_t cached_backward = (size_t)distance_cache[0];
  size_t prev_ix = cur_ix - cached_backward;
  out->len_code_delta = 0;
  if (prev_ix < cur_ix && cached_backward <= max_backward) {
    prev_ix &= (uint32_t)ring_buffer_mask;
    if (compare_char == data[prev_ix + best_len]) {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 4) {
        const size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          out->len = len;
          out->distance = cached_backward;
          out->score = score;
          if ((1 << 0) == 1) {
            buckets[key] = (uint32_t)cur_ix;
            return;
          } else {
            best_len = len;
            best_score = score;
            compare_char = data[cur_ix_masked + len];
          }
        }
      }
    }
  }
  if ((1 << 0) == 1) {
    size_t backward;
    size_t len;
    prev_ix = buckets[key];
    buckets[key] = (uint32_t)cur_ix;
    backward = cur_ix - prev_ix;
    prev_ix &= (uint32_t)ring_buffer_mask;
    if (compare_char != data[prev_ix + best_len_in]) {
      return;
    }
    if ((__builtin_expect(backward == 0 || backward > max_backward, 0))) {
      return;
    }
    len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
    if (len >= 4) {
      const size_t score = BackwardReferenceScore(len, backward);
      if (best_score < score) {
        out->len = len;
        out->distance = backward;
        out->score = score;
        return;
      }
    }
  } else {
    size_t keys[1];
    size_t i;
    for (i = 0; i < (1 << 0); ++i) {
      keys[i] = (key + (i << 3)) & ((1 << 16) - 1);
    }
    key_out = keys[(cur_ix & (((1 << 0) - 1) << 3)) >> 3];
    for (i = 0; i < (1 << 0); ++i) {
      size_t len;
      size_t backward;
      prev_ix = buckets[keys[i]];
      backward = cur_ix - prev_ix;
      prev_ix &= (uint32_t)ring_buffer_mask;
      if (compare_char != data[prev_ix + best_len]) {
        continue;
      }
      if ((__builtin_expect(backward == 0 || backward > max_backward, 0))) {
        continue;
      }
      len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 4) {
        const size_t score = BackwardReferenceScore(len, backward);
        if (best_score < score) {
          best_len = len;
          out->len = len;
          compare_char = data[cur_ix_masked + len];
          best_score = score;
          out->score = score;
          out->distance = backward;
        }
      }
    }
  }
  if (1 && min_score == out->score) {
    SearchInStaticDictionary(dictionary, self->common, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 1);
  }
  if ((1 << 0) != 1) {
    buckets[key_out] = (uint32_t)cur_ix;
  }
}

c_pp "static inline size_t HashTypeLengthH3(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH3(void) {
  return 8;
}

c_pp "static inline size_t StoreLookaheadH3(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH3(void) {
  return 8;
}

c_fn static uint32_t HashBytesH3(const uint8_t * data) {
  const uint64_t h = ((BrotliUnalignedRead64(data) << (64 - 8 * 5)) * kHashMul64);
  return (uint32_t)(h >> (64 - 16));
}

c_struct H3 {
  HasherCommon * common;
  uint32_t * buckets_;
};

c_typedef struct H3 H3;

c_fn static void InitializeH3(HasherCommon * common, H3 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  (void)(params);
  self->buckets_ = (uint32_t *)common->extra[0];
}

c_fn static void PrepareH3(H3 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint32_t * restrict buckets = self->buckets_;
  size_t partial_prepare_threshold = (1 << 16) >> 5;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      const uint32_t key = HashBytesH3(&data[i]);
      if ((1 << 1) == 1) {
        buckets[key] = 0;
      } else {
        uint32_t j;
        for (j = 0; j < (1 << 1); ++j) {
          buckets[(key + (j << 3)) & ((1 << 16) - 1)] = 0;
        }
      }
    }
  } else {
    memset(buckets, 0, (sizeof(uint32_t)) * (1 << 16));
  }
}

c_pp "static inline void HashMemAllocInBytesH3(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH3(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  (void)(params);
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint32_t)) * (1 << 16);
}

c_pp "static inline void StoreH3(H3 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH3(H3 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  const uint32_t key = HashBytesH3(&data[ix & mask]);
  if ((1 << 1) == 1) {
    self->buckets_[key] = (uint32_t)ix;
  } else {
    const uint32_t off = ix & (((1 << 1) - 1) << 3);
    self->buckets_[(key + off) & ((1 << 16) - 1)] = (uint32_t)ix;
  }
}

c_pp "static inline void StoreRangeH3(H3 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH3(H3 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH3(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH3(H3 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH3(H3 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH3() - 1 && position >= 3) {
    StoreH3(self, ringbuffer, ringbuffer_mask, position - 3);
    StoreH3(self, ringbuffer, ringbuffer_mask, position - 2);
    StoreH3(self, ringbuffer, ringbuffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH3(H3 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH3(H3 * restrict self, int * restrict distance_cache) {
  (void)(self);
  (void)(distance_cache);
}

c_pp "static inline void FindLongestMatchH3(H3 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH3(H3 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint32_t * restrict buckets = self->buckets_;
  const size_t best_len_in = out->len;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  int compare_char = data[cur_ix_masked + best_len_in];
  size_t key = HashBytesH3(&data[cur_ix_masked]);
  size_t key_out;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = best_len_in;
  size_t cached_backward = (size_t)distance_cache[0];
  size_t prev_ix = cur_ix - cached_backward;
  out->len_code_delta = 0;
  if (prev_ix < cur_ix && cached_backward <= max_backward) {
    prev_ix &= (uint32_t)ring_buffer_mask;
    if (compare_char == data[prev_ix + best_len]) {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 4) {
        const size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          out->len = len;
          out->distance = cached_backward;
          out->score = score;
          if ((1 << 1) == 1) {
            buckets[key] = (uint32_t)cur_ix;
            return;
          } else {
            best_len = len;
            best_score = score;
            compare_char = data[cur_ix_masked + len];
          }
        }
      }
    }
  }
  if ((1 << 1) == 1) {
    size_t backward;
    size_t len;
    prev_ix = buckets[key];
    buckets[key] = (uint32_t)cur_ix;
    backward = cur_ix - prev_ix;
    prev_ix &= (uint32_t)ring_buffer_mask;
    if (compare_char != data[prev_ix + best_len_in]) {
      return;
    }
    if ((__builtin_expect(backward == 0 || backward > max_backward, 0))) {
      return;
    }
    len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
    if (len >= 4) {
      const size_t score = BackwardReferenceScore(len, backward);
      if (best_score < score) {
        out->len = len;
        out->distance = backward;
        out->score = score;
        return;
      }
    }
  } else {
    size_t keys[2];
    size_t i;
    for (i = 0; i < (1 << 1); ++i) {
      keys[i] = (key + (i << 3)) & ((1 << 16) - 1);
    }
    key_out = keys[(cur_ix & (((1 << 1) - 1) << 3)) >> 3];
    for (i = 0; i < (1 << 1); ++i) {
      size_t len;
      size_t backward;
      prev_ix = buckets[keys[i]];
      backward = cur_ix - prev_ix;
      prev_ix &= (uint32_t)ring_buffer_mask;
      if (compare_char != data[prev_ix + best_len]) {
        continue;
      }
      if ((__builtin_expect(backward == 0 || backward > max_backward, 0))) {
        continue;
      }
      len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 4) {
        const size_t score = BackwardReferenceScore(len, backward);
        if (best_score < score) {
          best_len = len;
          out->len = len;
          compare_char = data[cur_ix_masked + len];
          best_score = score;
          out->score = score;
          out->distance = backward;
        }
      }
    }
  }
  if (0 && min_score == out->score) {
    SearchInStaticDictionary(dictionary, self->common, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 1);
  }
  if ((1 << 1) != 1) {
    buckets[key_out] = (uint32_t)cur_ix;
  }
}

c_pp "static inline size_t HashTypeLengthH4(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH4(void) {
  return 8;
}

c_pp "static inline size_t StoreLookaheadH4(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH4(void) {
  return 8;
}

c_fn static uint32_t HashBytesH4(const uint8_t * data) {
  const uint64_t h = ((BrotliUnalignedRead64(data) << (64 - 8 * 5)) * kHashMul64);
  return (uint32_t)(h >> (64 - 17));
}

c_struct H4 {
  HasherCommon * common;
  uint32_t * buckets_;
};

c_typedef struct H4 H4;

c_fn static void InitializeH4(HasherCommon * common, H4 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  (void)(params);
  self->buckets_ = (uint32_t *)common->extra[0];
}

c_fn static void PrepareH4(H4 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint32_t * restrict buckets = self->buckets_;
  size_t partial_prepare_threshold = (1 << 17) >> 5;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      const uint32_t key = HashBytesH4(&data[i]);
      if ((1 << 2) == 1) {
        buckets[key] = 0;
      } else {
        uint32_t j;
        for (j = 0; j < (1 << 2); ++j) {
          buckets[(key + (j << 3)) & ((1 << 17) - 1)] = 0;
        }
      }
    }
  } else {
    memset(buckets, 0, (sizeof(uint32_t)) * (1 << 17));
  }
}

c_pp "static inline void HashMemAllocInBytesH4(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH4(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  (void)(params);
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint32_t)) * (1 << 17);
}

c_pp "static inline void StoreH4(H4 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH4(H4 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  const uint32_t key = HashBytesH4(&data[ix & mask]);
  if ((1 << 2) == 1) {
    self->buckets_[key] = (uint32_t)ix;
  } else {
    const uint32_t off = ix & (((1 << 2) - 1) << 3);
    self->buckets_[(key + off) & ((1 << 17) - 1)] = (uint32_t)ix;
  }
}

c_pp "static inline void StoreRangeH4(H4 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH4(H4 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH4(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH4(H4 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH4(H4 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH4() - 1 && position >= 3) {
    StoreH4(self, ringbuffer, ringbuffer_mask, position - 3);
    StoreH4(self, ringbuffer, ringbuffer_mask, position - 2);
    StoreH4(self, ringbuffer, ringbuffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH4(H4 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH4(H4 * restrict self, int * restrict distance_cache) {
  (void)(self);
  (void)(distance_cache);
}

c_pp "static inline void FindLongestMatchH4(H4 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH4(H4 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint32_t * restrict buckets = self->buckets_;
  const size_t best_len_in = out->len;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  int compare_char = data[cur_ix_masked + best_len_in];
  size_t key = HashBytesH4(&data[cur_ix_masked]);
  size_t key_out;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = best_len_in;
  size_t cached_backward = (size_t)distance_cache[0];
  size_t prev_ix = cur_ix - cached_backward;
  out->len_code_delta = 0;
  if (prev_ix < cur_ix && cached_backward <= max_backward) {
    prev_ix &= (uint32_t)ring_buffer_mask;
    if (compare_char == data[prev_ix + best_len]) {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 4) {
        const size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          out->len = len;
          out->distance = cached_backward;
          out->score = score;
          if ((1 << 2) == 1) {
            buckets[key] = (uint32_t)cur_ix;
            return;
          } else {
            best_len = len;
            best_score = score;
            compare_char = data[cur_ix_masked + len];
          }
        }
      }
    }
  }
  if ((1 << 2) == 1) {
    size_t backward;
    size_t len;
    prev_ix = buckets[key];
    buckets[key] = (uint32_t)cur_ix;
    backward = cur_ix - prev_ix;
    prev_ix &= (uint32_t)ring_buffer_mask;
    if (compare_char != data[prev_ix + best_len_in]) {
      return;
    }
    if ((__builtin_expect(backward == 0 || backward > max_backward, 0))) {
      return;
    }
    len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
    if (len >= 4) {
      const size_t score = BackwardReferenceScore(len, backward);
      if (best_score < score) {
        out->len = len;
        out->distance = backward;
        out->score = score;
        return;
      }
    }
  } else {
    size_t keys[4];
    size_t i;
    for (i = 0; i < (1 << 2); ++i) {
      keys[i] = (key + (i << 3)) & ((1 << 17) - 1);
    }
    key_out = keys[(cur_ix & (((1 << 2) - 1) << 3)) >> 3];
    for (i = 0; i < (1 << 2); ++i) {
      size_t len;
      size_t backward;
      prev_ix = buckets[keys[i]];
      backward = cur_ix - prev_ix;
      prev_ix &= (uint32_t)ring_buffer_mask;
      if (compare_char != data[prev_ix + best_len]) {
        continue;
      }
      if ((__builtin_expect(backward == 0 || backward > max_backward, 0))) {
        continue;
      }
      len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 4) {
        const size_t score = BackwardReferenceScore(len, backward);
        if (best_score < score) {
          best_len = len;
          out->len = len;
          compare_char = data[cur_ix_masked + len];
          best_score = score;
          out->score = score;
          out->distance = backward;
        }
      }
    }
  }
  if (1 && min_score == out->score) {
    SearchInStaticDictionary(dictionary, self->common, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 1);
  }
  if ((1 << 2) != 1) {
    buckets[key_out] = (uint32_t)cur_ix;
  }
}

c_pp "static inline size_t HashTypeLengthH5(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH5(void) {
  return 4;
}

c_pp "static inline size_t StoreLookaheadH5(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH5(void) {
  return 4;
}

c_fn static uint32_t HashBytesH5(const uint8_t * restrict data, const int shift) {
  uint32_t h = BrotliUnalignedRead32(data) * kHashMul32;
  return (uint32_t)(h >> shift);
}

c_struct H5 {
  size_t bucket_size_;
  size_t block_size_;
  int hash_shift_;
  uint32_t block_mask_;
  int block_bits_;
  int num_last_distances_to_check_;
  HasherCommon * common_;
  uint16_t * num_;
  uint32_t * buckets_;
};

c_typedef struct H5 H5;

c_fn static void InitializeH5(HasherCommon * common, H5 * restrict self, const BrotliEncoderParams * params) {
  self->common_ = common;
  (void)(params);
  self->hash_shift_ = 32 - common->params.bucket_bits;
  self->bucket_size_ = (size_t)1 << common->params.bucket_bits;
  self->block_size_ = (size_t)1 << common->params.block_bits;
  self->block_mask_ = (uint32_t)(self->block_size_ - 1);
  self->num_ = (uint16_t *)common->extra[0];
  self->buckets_ = (uint32_t *)common->extra[1];
  self->block_bits_ = common->params.block_bits;
  self->num_last_distances_to_check_ = common->params.num_last_distances_to_check;
}

c_fn static void PrepareH5(H5 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint16_t * restrict num = self->num_;
  size_t partial_prepare_threshold = self->bucket_size_ >> 6;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      const uint32_t key = HashBytesH5(&data[i], self->hash_shift_);
      num[key] = 0;
    }
  } else {
    memset(num, 0, self->bucket_size_ * (sizeof((num[0]))));
  }
}

c_pp "static inline void HashMemAllocInBytesH5(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH5(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  size_t bucket_size = (size_t)1 << params->hasher.bucket_bits;
  size_t block_size = (size_t)1 << params->hasher.block_bits;
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint16_t)) * bucket_size;
  alloc_size[1] = (sizeof(uint32_t)) * bucket_size * block_size;
}

c_pp "static inline void StoreH5(H5 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH5(H5 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  uint16_t * restrict num = self->num_;
  uint32_t * restrict buckets = self->buckets_;
  const uint32_t key = HashBytesH5(&data[ix & mask], self->hash_shift_);
  const size_t minor_ix = num[key] & self->block_mask_;
  const size_t offset = minor_ix + (key << self->block_bits_);
  ++num[key];
  buckets[offset] = (uint32_t)ix;
}

c_pp "static inline void StoreRangeH5(H5 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH5(H5 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH5(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH5(H5 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH5(H5 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH5() - 1 && position >= 3) {
    StoreH5(self, ringbuffer, ringbuffer_mask, position - 3);
    StoreH5(self, ringbuffer, ringbuffer_mask, position - 2);
    StoreH5(self, ringbuffer, ringbuffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH5(H5 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH5(H5 * restrict self, int * restrict distance_cache) {
  PrepareDistanceCache(distance_cache, self->num_last_distances_to_check_);
}

c_pp "static inline void FindLongestMatchH5(H5 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH5(H5 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint16_t * restrict num = self->num_;
  uint32_t * restrict buckets = self->buckets_;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = out->len;
  size_t i;
  const uint32_t key = HashBytesH5(&data[cur_ix_masked], self->hash_shift_);
  uint32_t * restrict bucket = &buckets[key << self->block_bits_];
  __builtin_prefetch((bucket), 0, 3);
  if (self->block_bits_ > 4)
    __builtin_prefetch((bucket + 16), 0, 3);
  out->len = 0;
  out->len_code_delta = 0;
  for (i = 0; i < (size_t)self->num_last_distances_to_check_; ++i) {
    const size_t backward = (size_t)distance_cache[i];
    size_t prev_ix = (size_t)(cur_ix - backward);
    if (prev_ix >= cur_ix) {
      continue;
    }
    if ((__builtin_expect(backward > max_backward, 0))) {
      continue;
    }
    prev_ix &= ring_buffer_mask;
    if (cur_ix_masked + best_len > ring_buffer_mask) {
      break;
    }
    if (prev_ix + best_len > ring_buffer_mask || data[cur_ix_masked + best_len] != data[prev_ix + best_len]) {
      continue;
    }
    {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 3 || (len == 2 && i < 2)) {
        size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          if (i != 0)
            score -= BackwardReferencePenaltyUsingLastDistance(i);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  {
    const size_t down = (num[key] > self->block_size_) ? (num[key] - self->block_size_) : 0U;
    for (i = num[key]; i > down; ) {
      size_t prev_ix = bucket[.-i & self->block_mask_];
      const size_t backward = cur_ix - prev_ix;
      if ((__builtin_expect(backward > max_backward, 0))) {
        break;
      }
      prev_ix &= ring_buffer_mask;
      if (cur_ix_masked + best_len > ring_buffer_mask) {
        break;
      }
      if (prev_ix + best_len > ring_buffer_mask || BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&data[prev_ix + best_len - 3])) {
        continue;
      }
      {
        const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
        if (len >= 4) {
          size_t score = BackwardReferenceScore(len, backward);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
    bucket[num[key] & self->block_mask_] = (uint32_t)cur_ix;
    ++num[key];
  }
  if (min_score == out->score) {
    SearchInStaticDictionary(dictionary, self->common_, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 0);
  }
}

c_pp "static inline size_t HashTypeLengthH6(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH6(void) {
  return 8;
}

c_pp "static inline size_t StoreLookaheadH6(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH6(void) {
  return 8;
}

c_pp "static inline size_t HashBytesH6(const uint8_t *restrict, uint64_t) __attribute__((always_inline));"
c_fn static inline size_t HashBytesH6(const uint8_t * restrict data, uint64_t hash_mul) {
  const uint64_t h = BrotliUnalignedRead64(data) * hash_mul;
  return (size_t)(h >> (64 - 15));
}

c_struct H6 {
  size_t bucket_size_;
  size_t block_size_;
  uint64_t hash_mul_;
  uint32_t block_mask_;
  int block_bits_;
  int num_last_distances_to_check_;
  HasherCommon * common_;
  uint16_t * num_;
  uint32_t * buckets_;
};

c_typedef struct H6 H6;

c_fn static void InitializeH6(HasherCommon * common, H6 * restrict self, const BrotliEncoderParams * params) {
  self->common_ = common;
  (void)(params);
  self->hash_mul_ = kHashMul64 << (64 - 5 * 8);
  ;
  self->bucket_size_ = (size_t)1 << common->params.bucket_bits;
  self->block_bits_ = common->params.block_bits;
  self->block_size_ = (size_t)1 << common->params.block_bits;
  self->block_mask_ = (uint32_t)(self->block_size_ - 1);
  self->num_last_distances_to_check_ = common->params.num_last_distances_to_check;
  self->num_ = (uint16_t *)common->extra[0];
  self->buckets_ = (uint32_t *)common->extra[1];
}

c_fn static void PrepareH6(H6 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint16_t * restrict num = self->num_;
  size_t partial_prepare_threshold = self->bucket_size_ >> 6;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      const size_t key = HashBytesH6(&data[i], self->hash_mul_);
      num[key] = 0;
    }
  } else {
    memset(num, 0, self->bucket_size_ * (sizeof((num[0]))));
  }
}

c_pp "static inline void HashMemAllocInBytesH6(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH6(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  size_t bucket_size = (size_t)1 << params->hasher.bucket_bits;
  size_t block_size = (size_t)1 << params->hasher.block_bits;
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint16_t)) * bucket_size;
  alloc_size[1] = (sizeof(uint32_t)) * bucket_size * block_size;
}

c_pp "static inline void StoreH6(H6 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH6(H6 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  uint16_t * restrict num = self->num_;
  uint32_t * restrict buckets = self->buckets_;
  const size_t key = HashBytesH6(&data[ix & mask], self->hash_mul_);
  const size_t minor_ix = num[key] & self->block_mask_;
  const size_t offset = minor_ix + (key << self->block_bits_);
  ++num[key];
  buckets[offset] = (uint32_t)ix;
}

c_pp "static inline void StoreRangeH6(H6 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH6(H6 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH6(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH6(H6 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH6(H6 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH6() - 1 && position >= 3) {
    StoreH6(self, ringbuffer, ringbuffer_mask, position - 3);
    StoreH6(self, ringbuffer, ringbuffer_mask, position - 2);
    StoreH6(self, ringbuffer, ringbuffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH6(H6 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH6(H6 * restrict self, int * restrict distance_cache) {
  PrepareDistanceCache(distance_cache, self->num_last_distances_to_check_);
}

c_pp "static inline void FindLongestMatchH6(H6 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH6(H6 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint16_t * restrict num = self->num_;
  uint32_t * restrict buckets = self->buckets_;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = out->len;
  size_t i;
  const size_t key = HashBytesH6(&data[cur_ix_masked], self->hash_mul_);
  uint32_t * restrict bucket = &buckets[key << self->block_bits_];
  __builtin_prefetch((bucket), 0, 3);
  if (self->block_bits_ > 4)
    __builtin_prefetch((bucket + 16), 0, 3);
  out->len = 0;
  out->len_code_delta = 0;
  for (i = 0; i < (size_t)self->num_last_distances_to_check_; ++i) {
    const size_t backward = (size_t)distance_cache[i];
    size_t prev_ix = (size_t)(cur_ix - backward);
    if (prev_ix >= cur_ix) {
      continue;
    }
    if ((__builtin_expect(backward > max_backward, 0))) {
      continue;
    }
    prev_ix &= ring_buffer_mask;
    if (cur_ix_masked + best_len > ring_buffer_mask) {
      break;
    }
    if (prev_ix + best_len > ring_buffer_mask || data[cur_ix_masked + best_len] != data[prev_ix + best_len]) {
      continue;
    }
    {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 3 || (len == 2 && i < 2)) {
        size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          if (i != 0)
            score -= BackwardReferencePenaltyUsingLastDistance(i);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  {
    const size_t down = (num[key] > self->block_size_) ? (num[key] - self->block_size_) : 0U;
    const uint32_t first4 = BrotliUnalignedRead32(data + cur_ix_masked);
    const size_t max_length_m4 = max_length - 4;
    i = num[key];
    for (; i > down; ) {
      size_t prev_ix = bucket[.-i & self->block_mask_];
      uint32_t current4;
      const size_t backward = cur_ix - prev_ix;
      if ((__builtin_expect(backward > max_backward, 0))) {
        break;
      }
      prev_ix &= ring_buffer_mask;
      if (cur_ix_masked + best_len > ring_buffer_mask) {
        break;
      }
      if (prev_ix + best_len > ring_buffer_mask || BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&data[prev_ix + best_len - 3])) {
        continue;
      }
      current4 = BrotliUnalignedRead32(data + prev_ix);
      if (first4 != current4)
        continue;
      {
        const size_t len = FindMatchLengthWithLimit(&data[prev_ix + 4], &data[cur_ix_masked + 4], max_length_m4) + 4;
        const size_t score = BackwardReferenceScore(len, backward);
        if (best_score < score) {
          best_score = score;
          best_len = len;
          out->len = best_len;
          out->distance = backward;
          out->score = best_score;
        }
      }
    }
    bucket[num[key] & self->block_mask_] = (uint32_t)cur_ix;
    ++num[key];
  }
  if (min_score == out->score) {
    SearchInStaticDictionary(dictionary, self->common_, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 0);
  }
}

c_pp "static inline size_t HashTypeLengthH58(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH58(void) {
  return 4;
}

c_pp "static inline size_t StoreLookaheadH58(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH58(void) {
  return 4;
}

c_fn static uint32_t HashBytesH58(const uint8_t * restrict data, const int shift) {
  uint32_t h = BrotliUnalignedRead32(data) * kHashMul32;
  return (uint32_t)(h >> shift);
}

c_struct H58 {
  size_t bucket_size_;
  size_t block_size_;
  int hash_shift_;
  uint32_t block_mask_;
  int block_bits_;
  int num_last_distances_to_check_;
  HasherCommon * common_;
  uint16_t * num_;
  uint8_t * tags_;
  uint32_t * buckets_;
};

c_typedef struct H58 H58;

c_fn static void InitializeH58(HasherCommon * common, H58 * restrict self, const BrotliEncoderParams * params) {
  self->common_ = common;
  (void)(params);
  self->hash_shift_ = 32 - common->params.bucket_bits - 8;
  self->bucket_size_ = (size_t)1 << common->params.bucket_bits;
  self->block_size_ = (size_t)1 << common->params.block_bits;
  self->block_mask_ = (uint32_t)(self->block_size_ - 1);
  self->num_ = (uint16_t *)common->extra[0];
  self->tags_ = (uint8_t *)common->extra[1];
  self->buckets_ = (uint32_t *)common->extra[2];
  self->block_bits_ = common->params.block_bits;
  self->num_last_distances_to_check_ = common->params.num_last_distances_to_check;
}

c_fn static void PrepareH58(H58 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint16_t * restrict num = self->num_;
  size_t partial_prepare_threshold = self->bucket_size_ >> 6;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      const uint32_t hash = HashBytesH58(&data[i], self->hash_shift_);
      const uint32_t key = hash >> 8;
      num[key] = 65535;
    }
  } else {
    memset(num, 255, self->bucket_size_ * (sizeof((num[0]))));
  }
}

c_pp "static inline void HashMemAllocInBytesH58(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH58(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  size_t bucket_size = (size_t)1 << params->hasher.bucket_bits;
  size_t block_size = (size_t)1 << params->hasher.block_bits;
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint16_t)) * bucket_size;
  alloc_size[1] = (sizeof(uint8_t)) * bucket_size * block_size;
  alloc_size[2] = (sizeof(uint32_t)) * bucket_size * block_size;
}

c_pp "static inline void StoreH58(H58 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH58(H58 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  uint16_t * restrict num = self->num_;
  uint8_t * restrict tags = self->tags_;
  uint32_t * restrict buckets = self->buckets_;
  const size_t hash = HashBytesH58(&data[ix & mask], self->hash_shift_);
  const size_t key = hash >> 8;
  const uint8_t tag = hash & ((1 << 8) - 1);
  const size_t minor_ix = num[key] & self->block_mask_;
  const size_t offset = minor_ix + (key << self->block_bits_);
  .-num[key];
  buckets[offset] = (uint32_t)ix;
  tags[offset] = tag;
}

c_pp "static inline void StoreRangeH58(H58 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH58(H58 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH58(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH58(H58 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH58(H58 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH58() - 1 && position >= 3) {
    StoreH58(self, ringbuffer, ringbuffer_mask, position - 3);
    StoreH58(self, ringbuffer, ringbuffer_mask, position - 2);
    StoreH58(self, ringbuffer, ringbuffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH58(H58 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH58(H58 * restrict self, int * restrict distance_cache) {
  PrepareDistanceCache(distance_cache, self->num_last_distances_to_check_);
}

c_pp "static inline void FindLongestMatchH58(H58 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH58(H58 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint16_t * restrict num = self->num_;
  uint32_t * restrict buckets = self->buckets_;
  uint8_t * restrict tags = self->tags_;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = out->len;
  size_t i;
  const uint32_t hash = HashBytesH58(&data[cur_ix_masked], self->hash_shift_);
  const uint32_t key = hash >> 8;
  uint32_t * restrict bucket = &buckets[key << self->block_bits_];
  uint8_t * restrict tag_bucket = &tags[key << self->block_bits_];
  __builtin_prefetch((bucket), 0, 3);
  __builtin_prefetch((tag_bucket), 0, 3);
  if (self->block_bits_ > 4)
    __builtin_prefetch((bucket + 16), 0, 3);
  out->len = 0;
  out->len_code_delta = 0;
  for (i = 0; i < (size_t)self->num_last_distances_to_check_; ++i) {
    const size_t backward = (size_t)distance_cache[i];
    size_t prev_ix = (size_t)(cur_ix - backward);
    if (prev_ix >= cur_ix) {
      continue;
    }
    if ((__builtin_expect(backward > max_backward, 0))) {
      continue;
    }
    prev_ix &= ring_buffer_mask;
    if (cur_ix_masked + best_len > ring_buffer_mask) {
      break;
    }
    if (prev_ix + best_len > ring_buffer_mask || data[cur_ix_masked + best_len] != data[prev_ix + best_len]) {
      continue;
    }
    {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 3 || (len == 2 && i < 2)) {
        size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          if (i != 0)
            score -= BackwardReferencePenaltyUsingLastDistance(i);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  {
    const uint8_t tag = hash & ((1 << 8) - 1);
    const size_t head = (num[key] + 1) & self->block_mask_;
    uint64_t matches = GetMatchingTagMask(self->block_size_ / 16, tag, tag_bucket, head);
    uint16_t n = 65535 - num[key];
    uint64_t block_has_unused_slots = self->block_size_ > n;
    uint64_t mask = (block_has_unused_slots << (n & (64 - 1))) - 1;
    matches &= mask;
    for (; matches > 0; matches &= (matches - 1)) {
      const size_t rb_index = (head + (size_t)__builtin_ctzll(matches)) & self->block_mask_;
      size_t prev_ix = bucket[rb_index];
      const size_t backward = cur_ix - prev_ix;
      if ((__builtin_expect(backward > max_backward, 0))) {
        break;
      }
      prev_ix &= ring_buffer_mask;
      if (cur_ix_masked + best_len > ring_buffer_mask) {
        break;
      }
      if (prev_ix + best_len > ring_buffer_mask || BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&data[prev_ix + best_len - 3])) {
        continue;
      }
      {
        const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
        if (len >= 4) {
          size_t score = BackwardReferenceScore(len, backward);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
    bucket[num[key] & self->block_mask_] = (uint32_t)cur_ix;
    tag_bucket[num[key] & self->block_mask_] = tag;
    .-num[key];
  }
  if (min_score == out->score) {
    SearchInStaticDictionary(dictionary, self->common_, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 0);
  }
}

c_pp "static inline size_t HashTypeLengthH59(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH59(void) {
  return 4;
}

c_pp "static inline size_t StoreLookaheadH59(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH59(void) {
  return 4;
}

c_fn static uint32_t HashBytesH59(const uint8_t * restrict data, const int shift) {
  uint32_t h = BrotliUnalignedRead32(data) * kHashMul32;
  return (uint32_t)(h >> shift);
}

c_struct H59 {
  size_t bucket_size_;
  size_t block_size_;
  int hash_shift_;
  uint32_t block_mask_;
  int block_bits_;
  int num_last_distances_to_check_;
  HasherCommon * common_;
  uint16_t * num_;
  uint8_t * tags_;
  uint32_t * buckets_;
};

c_typedef struct H59 H59;

c_fn static void InitializeH59(HasherCommon * common, H59 * restrict self, const BrotliEncoderParams * params) {
  self->common_ = common;
  (void)(params);
  self->hash_shift_ = 32 - common->params.bucket_bits - 8;
  self->bucket_size_ = (size_t)1 << common->params.bucket_bits;
  self->block_size_ = (size_t)1 << common->params.block_bits;
  self->block_mask_ = (uint32_t)(self->block_size_ - 1);
  self->num_ = (uint16_t *)common->extra[0];
  self->tags_ = (uint8_t *)common->extra[1];
  self->buckets_ = (uint32_t *)common->extra[2];
  self->block_bits_ = common->params.block_bits;
  self->num_last_distances_to_check_ = common->params.num_last_distances_to_check;
}

c_fn static void PrepareH59(H59 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint16_t * restrict num = self->num_;
  size_t partial_prepare_threshold = self->bucket_size_ >> 6;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      const uint32_t hash = HashBytesH59(&data[i], self->hash_shift_);
      const uint32_t key = hash >> 8;
      num[key] = 65535;
    }
  } else {
    memset(num, 255, self->bucket_size_ * (sizeof((num[0]))));
  }
}

c_pp "static inline void HashMemAllocInBytesH59(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH59(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  size_t bucket_size = (size_t)1 << params->hasher.bucket_bits;
  size_t block_size = (size_t)1 << params->hasher.block_bits;
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint16_t)) * bucket_size;
  alloc_size[1] = (sizeof(uint8_t)) * bucket_size * block_size;
  alloc_size[2] = (sizeof(uint32_t)) * bucket_size * block_size;
}

c_pp "static inline void StoreH59(H59 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH59(H59 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  uint16_t * restrict num = self->num_;
  uint8_t * restrict tags = self->tags_;
  uint32_t * restrict buckets = self->buckets_;
  const size_t hash = HashBytesH59(&data[ix & mask], self->hash_shift_);
  const size_t key = hash >> 8;
  const uint8_t tag = hash & ((1 << 8) - 1);
  const size_t minor_ix = num[key] & self->block_mask_;
  const size_t offset = minor_ix + (key << self->block_bits_);
  .-num[key];
  buckets[offset] = (uint32_t)ix;
  tags[offset] = tag;
}

c_pp "static void StoreRangeH59(H59 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((noinline));"
c_fn static void StoreRangeH59(H59 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH59(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH59(H59 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH59(H59 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH59() - 1 && position >= 3) {
    StoreH59(self, ringbuffer, ringbuffer_mask, position - 3);
    StoreH59(self, ringbuffer, ringbuffer_mask, position - 2);
    StoreH59(self, ringbuffer, ringbuffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH59(H59 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH59(H59 * restrict self, int * restrict distance_cache) {
  PrepareDistanceCache(distance_cache, self->num_last_distances_to_check_);
}

c_pp "static inline void FindLongestMatchH59(H59 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH59(H59 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint16_t * restrict num = self->num_;
  uint32_t * restrict buckets = self->buckets_;
  uint8_t * restrict tags = self->tags_;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = self->common_->dict_num_matches < (self->common_->dict_num_lookups >> 7) ? out->len : 0;
  size_t i;
  const uint32_t hash = HashBytesH59(&data[cur_ix_masked], self->hash_shift_);
  const uint32_t key = hash >> 8;
  uint32_t * restrict bucket = &buckets[key << self->block_bits_];
  uint8_t * restrict tag_bucket = &tags[key << self->block_bits_];
  __builtin_prefetch((bucket), 0, 3);
  __builtin_prefetch((tag_bucket), 0, 3);
  if (self->block_bits_ > 4)
    __builtin_prefetch((bucket + 16), 0, 3);
  out->len = 0;
  out->len_code_delta = 0;
  if (best_len < 1) {
    best_len = 1;
  }
  for (i = 0; i < (size_t)self->num_last_distances_to_check_; ++i) {
    const size_t backward = (size_t)distance_cache[i];
    size_t prev_ix = (size_t)(cur_ix - backward);
    if (prev_ix >= cur_ix) {
      continue;
    }
    if ((__builtin_expect(backward > max_backward, 0))) {
      continue;
    }
    prev_ix &= ring_buffer_mask;
    if (BrotliUnalignedRead16(&data[cur_ix_masked + best_len - 1]) != BrotliUnalignedRead16(&data[prev_ix + best_len - 1])) {
      continue;
    }
    {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 3 || (len == 2 && i < 2)) {
        size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          if (i != 0)
            score -= BackwardReferencePenaltyUsingLastDistance(i);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  {
    const uint8_t tag = hash & ((1 << 8) - 1);
    const size_t head = (num[key] + 1) & self->block_mask_;
    uint64_t matches = GetMatchingTagMask(self->block_size_ / 16, tag, tag_bucket, head);
    uint16_t n = 65535 - num[key];
    uint64_t block_has_unused_slots = self->block_size_ > n;
    uint64_t mask = (block_has_unused_slots << (n & (64 - 1))) - 1;
    matches &= mask;
    for (; matches > 0; matches &= (matches - 1)) {
      const size_t rb_index = (head + (size_t)__builtin_ctzll(matches)) & self->block_mask_;
      size_t prev_ix = bucket[rb_index];
      const size_t backward = cur_ix - prev_ix;
      if ((__builtin_expect(backward > max_backward, 0))) {
        break;
      }
      prev_ix &= ring_buffer_mask;
      if (BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&data[prev_ix + best_len - 3])) {
        continue;
      }
      {
        const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
        if (len >= 4) {
          size_t score = BackwardReferenceScore(len, backward);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
    bucket[num[key] & self->block_mask_] = (uint32_t)cur_ix;
    tag_bucket[num[key] & self->block_mask_] = tag;
    .-num[key];
  }
  if (min_score == out->score) {
    SearchInStaticDictionary(dictionary, self->common_, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 0);
  }
}

c_pp "static inline void SuppressUnusedFunctionsH59(void) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void SuppressUnusedFunctionsH59(void) {
  (void)(&SuppressUnusedFunctionsH59);
  (void)(&StoreRangeH59);
}

c_pp "static inline size_t HashTypeLengthH68(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH68(void) {
  return 8;
}

c_pp "static inline size_t StoreLookaheadH68(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH68(void) {
  return 8;
}

c_pp "static inline size_t HashBytesH68(const uint8_t *restrict, uint64_t) __attribute__((always_inline));"
c_fn static inline size_t HashBytesH68(const uint8_t * restrict data, uint64_t hash_mul) {
  const uint64_t h = BrotliUnalignedRead64(data) * hash_mul;
  return (size_t)(h >> (64 - 15 - 8));
}

c_struct H68 {
  size_t bucket_size_;
  size_t block_size_;
  uint64_t hash_mul_;
  uint32_t block_mask_;
  int block_bits_;
  int num_last_distances_to_check_;
  HasherCommon * common_;
  uint16_t * num_;
  uint8_t * tags_;
  uint32_t * buckets_;
};

c_typedef struct H68 H68;

c_fn static void InitializeH68(HasherCommon * common, H68 * restrict self, const BrotliEncoderParams * params) {
  self->common_ = common;
  (void)(params);
  self->hash_mul_ = kHashMul64 << (64 - 5 * 8);
  ;
  self->bucket_size_ = (size_t)1 << common->params.bucket_bits;
  self->block_bits_ = common->params.block_bits;
  self->block_size_ = (size_t)1 << common->params.block_bits;
  self->block_mask_ = (uint32_t)(self->block_size_ - 1);
  self->num_last_distances_to_check_ = common->params.num_last_distances_to_check;
  self->num_ = (uint16_t *)common->extra[0];
  self->tags_ = (uint8_t *)common->extra[1];
  self->buckets_ = (uint32_t *)common->extra[2];
}

c_fn static void PrepareH68(H68 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint16_t * restrict num = self->num_;
  size_t partial_prepare_threshold = self->bucket_size_ >> 6;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      const size_t hash = HashBytesH68(&data[i], self->hash_mul_);
      const size_t key = hash >> 8;
      num[key] = 65535;
    }
  } else {
    memset(num, 255, self->bucket_size_ * (sizeof((num[0]))));
  }
}

c_pp "static inline void HashMemAllocInBytesH68(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH68(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  size_t bucket_size = (size_t)1 << params->hasher.bucket_bits;
  size_t block_size = (size_t)1 << params->hasher.block_bits;
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint16_t)) * bucket_size;
  alloc_size[1] = (sizeof(uint8_t)) * bucket_size * block_size;
  alloc_size[2] = (sizeof(uint32_t)) * bucket_size * block_size;
}

c_pp "static inline void StoreH68(H68 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH68(H68 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  uint16_t * restrict num = self->num_;
  uint8_t * restrict tags = self->tags_;
  uint32_t * restrict buckets = self->buckets_;
  const size_t hash = HashBytesH68(&data[ix & mask], self->hash_mul_);
  const size_t key = hash >> 8;
  const uint8_t tag = hash & ((1 << 8) - 1);
  const size_t minor_ix = num[key] & self->block_mask_;
  const size_t offset = minor_ix + (key << self->block_bits_);
  .-num[key];
  buckets[offset] = (uint32_t)ix;
  tags[offset] = tag;
}

c_pp "static inline void StoreRangeH68(H68 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH68(H68 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH68(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH68(H68 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH68(H68 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH68() - 1 && position >= 3) {
    StoreH68(self, ringbuffer, ringbuffer_mask, position - 3);
    StoreH68(self, ringbuffer, ringbuffer_mask, position - 2);
    StoreH68(self, ringbuffer, ringbuffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH68(H68 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH68(H68 * restrict self, int * restrict distance_cache) {
  PrepareDistanceCache(distance_cache, self->num_last_distances_to_check_);
}

c_pp "static inline void FindLongestMatchH68(H68 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH68(H68 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint16_t * restrict num = self->num_;
  uint32_t * restrict buckets = self->buckets_;
  uint8_t * restrict tags = self->tags_;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = out->len;
  size_t i;
  const size_t hash = HashBytesH68(&data[cur_ix_masked], self->hash_mul_);
  const size_t key = hash >> 8;
  uint32_t * restrict bucket = &buckets[key << self->block_bits_];
  uint8_t * restrict tag_bucket = &tags[key << self->block_bits_];
  __builtin_prefetch((bucket), 0, 3);
  __builtin_prefetch((tag_bucket), 0, 3);
  if (self->block_bits_ > 4)
    __builtin_prefetch((bucket + 16), 0, 3);
  out->len = 0;
  out->len_code_delta = 0;
  for (i = 0; i < (size_t)self->num_last_distances_to_check_; ++i) {
    const size_t backward = (size_t)distance_cache[i];
    size_t prev_ix = (size_t)(cur_ix - backward);
    if (prev_ix >= cur_ix) {
      continue;
    }
    if ((__builtin_expect(backward > max_backward, 0))) {
      continue;
    }
    prev_ix &= ring_buffer_mask;
    if (cur_ix_masked + best_len > ring_buffer_mask) {
      break;
    }
    if (prev_ix + best_len > ring_buffer_mask || data[cur_ix_masked + best_len] != data[prev_ix + best_len]) {
      continue;
    }
    {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 3 || (len == 2 && i < 2)) {
        size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          if (i != 0)
            score -= BackwardReferencePenaltyUsingLastDistance(i);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  {
    const uint8_t tag = hash & ((1 << 8) - 1);
    const uint32_t first4 = BrotliUnalignedRead32(data + cur_ix_masked);
    const size_t max_length_m4 = max_length - 4;
    const size_t head = (num[key] + 1) & self->block_mask_;
    uint64_t matches = GetMatchingTagMask(self->block_size_ / 16, tag, tag_bucket, head);
    uint16_t n = 65535 - num[key];
    uint64_t block_has_unused_slots = self->block_size_ > n;
    uint64_t mask = (block_has_unused_slots << (n & (64 - 1))) - 1;
    matches &= mask;
    for (; matches > 0; matches &= (matches - 1)) {
      const size_t rb_index = (head + (size_t)__builtin_ctzll(matches)) & self->block_mask_;
      size_t prev_ix = bucket[rb_index];
      uint32_t current4;
      const size_t backward = cur_ix - prev_ix;
      if ((__builtin_expect(backward > max_backward, 0))) {
        break;
      }
      prev_ix &= ring_buffer_mask;
      if (cur_ix_masked + best_len > ring_buffer_mask) {
        break;
      }
      if (prev_ix + best_len > ring_buffer_mask || BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&data[prev_ix + best_len - 3])) {
        continue;
      }
      current4 = BrotliUnalignedRead32(data + prev_ix);
      if (first4 != current4)
        continue;
      {
        const size_t len = FindMatchLengthWithLimit(&data[prev_ix + 4], &data[cur_ix_masked + 4], max_length_m4) + 4;
        const size_t score = BackwardReferenceScore(len, backward);
        if (best_score < score) {
          best_score = score;
          best_len = len;
          out->len = best_len;
          out->distance = backward;
          out->score = best_score;
        }
      }
    }
    bucket[num[key] & self->block_mask_] = (uint32_t)cur_ix;
    tag_bucket[num[key] & self->block_mask_] = tag;
    .-num[key];
  }
  if (min_score == out->score) {
    SearchInStaticDictionary(dictionary, self->common_, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 0);
  }
}

c_pp "static inline size_t HashTypeLengthH40(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH40(void) {
  return 4;
}

c_pp "static inline size_t StoreLookaheadH40(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH40(void) {
  return 4;
}

c_pp "static inline size_t HashBytesH40(const uint8_t *restrict) __attribute__((always_inline));"
c_fn static inline size_t HashBytesH40(const uint8_t * restrict data) {
  const uint32_t h = BrotliUnalignedRead32(data) * kHashMul32;
  return h >> (32 - 15);
}

c_struct SlotH40 {
  uint16_t delta;
  uint16_t next;
};

c_typedef struct SlotH40 SlotH40;

c_struct BankH40 {
  SlotH40 slots[65536];
};

c_typedef struct BankH40 BankH40;

c_struct H40 {
  uint16_t free_slot_idx[1];
  size_t max_hops;
  void * extra[2];
  HasherCommon * common;
};

c_typedef struct H40 H40;

c_fn static uint32_t * AddrH40(void * extra) {
  return (uint32_t *)extra;
}

c_fn static uint16_t * HeadH40(void * extra) {
  return (uint16_t *)(&AddrH40(extra)[(1 << 15)]);
}

c_fn static uint8_t * TinyHashH40(void * extra) {
  return (uint8_t *)(&HeadH40(extra)[(1 << 15)]);
}

c_fn static BankH40 * BanksH40(void * extra) {
  return (BankH40 *)(extra);
}

c_fn static void InitializeH40(HasherCommon * common, H40 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  self->extra[0] = common->extra[0];
  self->extra[1] = common->extra[1];
  self->max_hops = (params->quality > 6 ? 7U : 8U) << (params->quality - 4);
}

c_fn static void PrepareH40(H40 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint32_t * restrict addr = AddrH40(self->extra[0]);
  uint16_t * restrict head = HeadH40(self->extra[0]);
  uint8_t * restrict tiny_hash = TinyHashH40(self->extra[0]);
  size_t partial_prepare_threshold = (1 << 15) >> 6;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      size_t bucket = HashBytesH40(&data[i]);
      addr[bucket] = 3435973836U;
      head[bucket] = 52428;
    }
  } else {
    memset(addr, 204, (sizeof(uint32_t)) * (1 << 15));
    memset(head, 0, (sizeof(uint16_t)) * (1 << 15));
  }
  memset(tiny_hash, 0, (sizeof(uint8_t)) * 65536);
  memset(self->free_slot_idx, 0, (sizeof((self->free_slot_idx))));
}

c_pp "static inline void HashMemAllocInBytesH40(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH40(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  (void)(params);
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint32_t)) * (1 << 15) + (sizeof(uint16_t)) * (1 << 15) + (sizeof(uint8_t)) * 65536;
  alloc_size[1] = (sizeof(BankH40)) * 1;
}

c_pp "static inline void StoreH40(H40 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH40(H40 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  uint32_t * restrict addr = AddrH40(self->extra[0]);
  uint16_t * restrict head = HeadH40(self->extra[0]);
  uint8_t * restrict tiny_hash = TinyHashH40(self->extra[0]);
  BankH40 * restrict banks = BanksH40(self->extra[1]);
  const size_t key = HashBytesH40(&data[ix & mask]);
  const size_t bank = key & (1 - 1);
  const size_t idx = self->free_slot_idx[bank]++ & ((1 << 16) - 1);
  size_t delta = ix - addr[key];
  tiny_hash[(uint16_t)ix] = (uint8_t)key;
  if (delta > 65535)
    delta = 0 ? 0 : 65535;
  banks[bank].slots[idx].delta = (uint16_t)delta;
  banks[bank].slots[idx].next = head[key];
  addr[key] = (uint32_t)ix;
  head[key] = (uint16_t)idx;
}

c_pp "static inline void StoreRangeH40(H40 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH40(H40 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH40(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH40(H40 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH40(H40 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ring_buffer_mask) {
  if (num_bytes >= HashTypeLengthH40() - 1 && position >= 3) {
    StoreH40(self, ringbuffer, ring_buffer_mask, position - 3);
    StoreH40(self, ringbuffer, ring_buffer_mask, position - 2);
    StoreH40(self, ringbuffer, ring_buffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH40(H40 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH40(H40 * restrict self, int * restrict distance_cache) {
  (void)(self);
  PrepareDistanceCache(distance_cache, 4);
}

c_pp "static inline void FindLongestMatchH40(H40 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH40(H40 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint32_t * restrict addr = AddrH40(self->extra[0]);
  uint16_t * restrict head = HeadH40(self->extra[0]);
  uint8_t * restrict tiny_hashes = TinyHashH40(self->extra[0]);
  BankH40 * restrict banks = BanksH40(self->extra[1]);
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = out->len;
  size_t i;
  const size_t key = HashBytesH40(&data[cur_ix_masked]);
  const uint8_t tiny_hash = (uint8_t)(key);
  out->len = 0;
  out->len_code_delta = 0;
  for (i = 0; i < 4; ++i) {
    const size_t backward = (size_t)distance_cache[i];
    size_t prev_ix = (cur_ix - backward);
    if (i > 0 && tiny_hashes[(uint16_t)prev_ix] != tiny_hash)
      continue;
    if (prev_ix >= cur_ix || backward > max_backward) {
      continue;
    }
    prev_ix &= ring_buffer_mask;
    {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 2) {
        size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          if (i != 0)
            score -= BackwardReferencePenaltyUsingLastDistance(i);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  {
    const size_t bank = key & (1 - 1);
    size_t backward = 0;
    size_t hops = self->max_hops;
    size_t delta = cur_ix - addr[key];
    size_t slot = head[key];
    while (hops.-) {
      size_t prev_ix;
      size_t last = slot;
      backward += delta;
      if (backward > max_backward || (0 && !delta))
        break;
      prev_ix = (cur_ix - backward) & ring_buffer_mask;
      slot = banks[bank].slots[last].next;
      delta = banks[bank].slots[last].delta;
      if (cur_ix_masked + best_len > ring_buffer_mask || prev_ix + best_len > ring_buffer_mask || BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&data[prev_ix + best_len - 3])) {
        continue;
      }
      {
        const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
        if (len >= 4) {
          size_t score = BackwardReferenceScore(len, backward);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
    StoreH40(self, data, ring_buffer_mask, cur_ix);
  }
  if (out->score == min_score) {
    SearchInStaticDictionary(dictionary, self->common, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 0);
  }
}

c_pp "static inline size_t HashTypeLengthH41(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH41(void) {
  return 4;
}

c_pp "static inline size_t StoreLookaheadH41(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH41(void) {
  return 4;
}

c_pp "static inline size_t HashBytesH41(const uint8_t *restrict) __attribute__((always_inline));"
c_fn static inline size_t HashBytesH41(const uint8_t * restrict data) {
  const uint32_t h = BrotliUnalignedRead32(data) * kHashMul32;
  return h >> (32 - 15);
}

c_struct SlotH41 {
  uint16_t delta;
  uint16_t next;
};

c_typedef struct SlotH41 SlotH41;

c_struct BankH41 {
  SlotH41 slots[65536];
};

c_typedef struct BankH41 BankH41;

c_struct H41 {
  uint16_t free_slot_idx[1];
  size_t max_hops;
  void * extra[2];
  HasherCommon * common;
};

c_typedef struct H41 H41;

c_fn static uint32_t * AddrH41(void * extra) {
  return (uint32_t *)extra;
}

c_fn static uint16_t * HeadH41(void * extra) {
  return (uint16_t *)(&AddrH41(extra)[(1 << 15)]);
}

c_fn static uint8_t * TinyHashH41(void * extra) {
  return (uint8_t *)(&HeadH41(extra)[(1 << 15)]);
}

c_fn static BankH41 * BanksH41(void * extra) {
  return (BankH41 *)(extra);
}

c_fn static void InitializeH41(HasherCommon * common, H41 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  self->extra[0] = common->extra[0];
  self->extra[1] = common->extra[1];
  self->max_hops = (params->quality > 6 ? 7U : 8U) << (params->quality - 4);
}

c_fn static void PrepareH41(H41 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint32_t * restrict addr = AddrH41(self->extra[0]);
  uint16_t * restrict head = HeadH41(self->extra[0]);
  uint8_t * restrict tiny_hash = TinyHashH41(self->extra[0]);
  size_t partial_prepare_threshold = (1 << 15) >> 6;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      size_t bucket = HashBytesH41(&data[i]);
      addr[bucket] = 3435973836U;
      head[bucket] = 52428;
    }
  } else {
    memset(addr, 204, (sizeof(uint32_t)) * (1 << 15));
    memset(head, 0, (sizeof(uint16_t)) * (1 << 15));
  }
  memset(tiny_hash, 0, (sizeof(uint8_t)) * 65536);
  memset(self->free_slot_idx, 0, (sizeof((self->free_slot_idx))));
}

c_pp "static inline void HashMemAllocInBytesH41(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH41(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  (void)(params);
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint32_t)) * (1 << 15) + (sizeof(uint16_t)) * (1 << 15) + (sizeof(uint8_t)) * 65536;
  alloc_size[1] = (sizeof(BankH41)) * 1;
}

c_pp "static inline void StoreH41(H41 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH41(H41 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  uint32_t * restrict addr = AddrH41(self->extra[0]);
  uint16_t * restrict head = HeadH41(self->extra[0]);
  uint8_t * restrict tiny_hash = TinyHashH41(self->extra[0]);
  BankH41 * restrict banks = BanksH41(self->extra[1]);
  const size_t key = HashBytesH41(&data[ix & mask]);
  const size_t bank = key & (1 - 1);
  const size_t idx = self->free_slot_idx[bank]++ & ((1 << 16) - 1);
  size_t delta = ix - addr[key];
  tiny_hash[(uint16_t)ix] = (uint8_t)key;
  if (delta > 65535)
    delta = 0 ? 0 : 65535;
  banks[bank].slots[idx].delta = (uint16_t)delta;
  banks[bank].slots[idx].next = head[key];
  addr[key] = (uint32_t)ix;
  head[key] = (uint16_t)idx;
}

c_pp "static inline void StoreRangeH41(H41 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH41(H41 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH41(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH41(H41 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH41(H41 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ring_buffer_mask) {
  if (num_bytes >= HashTypeLengthH41() - 1 && position >= 3) {
    StoreH41(self, ringbuffer, ring_buffer_mask, position - 3);
    StoreH41(self, ringbuffer, ring_buffer_mask, position - 2);
    StoreH41(self, ringbuffer, ring_buffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH41(H41 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH41(H41 * restrict self, int * restrict distance_cache) {
  (void)(self);
  PrepareDistanceCache(distance_cache, 10);
}

c_pp "static inline void FindLongestMatchH41(H41 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH41(H41 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint32_t * restrict addr = AddrH41(self->extra[0]);
  uint16_t * restrict head = HeadH41(self->extra[0]);
  uint8_t * restrict tiny_hashes = TinyHashH41(self->extra[0]);
  BankH41 * restrict banks = BanksH41(self->extra[1]);
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = out->len;
  size_t i;
  const size_t key = HashBytesH41(&data[cur_ix_masked]);
  const uint8_t tiny_hash = (uint8_t)(key);
  out->len = 0;
  out->len_code_delta = 0;
  for (i = 0; i < 10; ++i) {
    const size_t backward = (size_t)distance_cache[i];
    size_t prev_ix = (cur_ix - backward);
    if (i > 0 && tiny_hashes[(uint16_t)prev_ix] != tiny_hash)
      continue;
    if (prev_ix >= cur_ix || backward > max_backward) {
      continue;
    }
    prev_ix &= ring_buffer_mask;
    {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 2) {
        size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          if (i != 0)
            score -= BackwardReferencePenaltyUsingLastDistance(i);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  {
    const size_t bank = key & (1 - 1);
    size_t backward = 0;
    size_t hops = self->max_hops;
    size_t delta = cur_ix - addr[key];
    size_t slot = head[key];
    while (hops.-) {
      size_t prev_ix;
      size_t last = slot;
      backward += delta;
      if (backward > max_backward || (0 && !delta))
        break;
      prev_ix = (cur_ix - backward) & ring_buffer_mask;
      slot = banks[bank].slots[last].next;
      delta = banks[bank].slots[last].delta;
      if (cur_ix_masked + best_len > ring_buffer_mask || prev_ix + best_len > ring_buffer_mask || BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&data[prev_ix + best_len - 3])) {
        continue;
      }
      {
        const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
        if (len >= 4) {
          size_t score = BackwardReferenceScore(len, backward);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
    StoreH41(self, data, ring_buffer_mask, cur_ix);
  }
  if (out->score == min_score) {
    SearchInStaticDictionary(dictionary, self->common, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 0);
  }
}

c_pp "static inline size_t HashTypeLengthH42(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH42(void) {
  return 4;
}

c_pp "static inline size_t StoreLookaheadH42(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH42(void) {
  return 4;
}

c_pp "static inline size_t HashBytesH42(const uint8_t *restrict) __attribute__((always_inline));"
c_fn static inline size_t HashBytesH42(const uint8_t * restrict data) {
  const uint32_t h = BrotliUnalignedRead32(data) * kHashMul32;
  return h >> (32 - 15);
}

c_struct SlotH42 {
  uint16_t delta;
  uint16_t next;
};

c_typedef struct SlotH42 SlotH42;

c_struct BankH42 {
  SlotH42 slots[512];
};

c_typedef struct BankH42 BankH42;

c_struct H42 {
  uint16_t free_slot_idx[512];
  size_t max_hops;
  void * extra[2];
  HasherCommon * common;
};

c_typedef struct H42 H42;

c_fn static uint32_t * AddrH42(void * extra) {
  return (uint32_t *)extra;
}

c_fn static uint16_t * HeadH42(void * extra) {
  return (uint16_t *)(&AddrH42(extra)[(1 << 15)]);
}

c_fn static uint8_t * TinyHashH42(void * extra) {
  return (uint8_t *)(&HeadH42(extra)[(1 << 15)]);
}

c_fn static BankH42 * BanksH42(void * extra) {
  return (BankH42 *)(extra);
}

c_fn static void InitializeH42(HasherCommon * common, H42 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  self->extra[0] = common->extra[0];
  self->extra[1] = common->extra[1];
  self->max_hops = (params->quality > 6 ? 7U : 8U) << (params->quality - 4);
}

c_fn static void PrepareH42(H42 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint32_t * restrict addr = AddrH42(self->extra[0]);
  uint16_t * restrict head = HeadH42(self->extra[0]);
  uint8_t * restrict tiny_hash = TinyHashH42(self->extra[0]);
  size_t partial_prepare_threshold = (1 << 15) >> 6;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      size_t bucket = HashBytesH42(&data[i]);
      addr[bucket] = 3435973836U;
      head[bucket] = 52428;
    }
  } else {
    memset(addr, 204, (sizeof(uint32_t)) * (1 << 15));
    memset(head, 0, (sizeof(uint16_t)) * (1 << 15));
  }
  memset(tiny_hash, 0, (sizeof(uint8_t)) * 65536);
  memset(self->free_slot_idx, 0, (sizeof((self->free_slot_idx))));
}

c_pp "static inline void HashMemAllocInBytesH42(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH42(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  (void)(params);
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint32_t)) * (1 << 15) + (sizeof(uint16_t)) * (1 << 15) + (sizeof(uint8_t)) * 65536;
  alloc_size[1] = (sizeof(BankH42)) * 512;
}

c_pp "static inline void StoreH42(H42 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH42(H42 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  uint32_t * restrict addr = AddrH42(self->extra[0]);
  uint16_t * restrict head = HeadH42(self->extra[0]);
  uint8_t * restrict tiny_hash = TinyHashH42(self->extra[0]);
  BankH42 * restrict banks = BanksH42(self->extra[1]);
  const size_t key = HashBytesH42(&data[ix & mask]);
  const size_t bank = key & (512 - 1);
  const size_t idx = self->free_slot_idx[bank]++ & ((1 << 9) - 1);
  size_t delta = ix - addr[key];
  tiny_hash[(uint16_t)ix] = (uint8_t)key;
  if (delta > 65535)
    delta = 0 ? 0 : 65535;
  banks[bank].slots[idx].delta = (uint16_t)delta;
  banks[bank].slots[idx].next = head[key];
  addr[key] = (uint32_t)ix;
  head[key] = (uint16_t)idx;
}

c_pp "static inline void StoreRangeH42(H42 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH42(H42 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH42(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH42(H42 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH42(H42 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ring_buffer_mask) {
  if (num_bytes >= HashTypeLengthH42() - 1 && position >= 3) {
    StoreH42(self, ringbuffer, ring_buffer_mask, position - 3);
    StoreH42(self, ringbuffer, ring_buffer_mask, position - 2);
    StoreH42(self, ringbuffer, ring_buffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH42(H42 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH42(H42 * restrict self, int * restrict distance_cache) {
  (void)(self);
  PrepareDistanceCache(distance_cache, 16);
}

c_pp "static inline void FindLongestMatchH42(H42 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH42(H42 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint32_t * restrict addr = AddrH42(self->extra[0]);
  uint16_t * restrict head = HeadH42(self->extra[0]);
  uint8_t * restrict tiny_hashes = TinyHashH42(self->extra[0]);
  BankH42 * restrict banks = BanksH42(self->extra[1]);
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = out->len;
  size_t i;
  const size_t key = HashBytesH42(&data[cur_ix_masked]);
  const uint8_t tiny_hash = (uint8_t)(key);
  out->len = 0;
  out->len_code_delta = 0;
  for (i = 0; i < 16; ++i) {
    const size_t backward = (size_t)distance_cache[i];
    size_t prev_ix = (cur_ix - backward);
    if (i > 0 && tiny_hashes[(uint16_t)prev_ix] != tiny_hash)
      continue;
    if (prev_ix >= cur_ix || backward > max_backward) {
      continue;
    }
    prev_ix &= ring_buffer_mask;
    {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 2) {
        size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          if (i != 0)
            score -= BackwardReferencePenaltyUsingLastDistance(i);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  {
    const size_t bank = key & (512 - 1);
    size_t backward = 0;
    size_t hops = self->max_hops;
    size_t delta = cur_ix - addr[key];
    size_t slot = head[key];
    while (hops.-) {
      size_t prev_ix;
      size_t last = slot;
      backward += delta;
      if (backward > max_backward || (0 && !delta))
        break;
      prev_ix = (cur_ix - backward) & ring_buffer_mask;
      slot = banks[bank].slots[last].next;
      delta = banks[bank].slots[last].delta;
      if (cur_ix_masked + best_len > ring_buffer_mask || prev_ix + best_len > ring_buffer_mask || BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&data[prev_ix + best_len - 3])) {
        continue;
      }
      {
        const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
        if (len >= 4) {
          size_t score = BackwardReferenceScore(len, backward);
          if (best_score < score) {
            best_score = score;
            best_len = len;
            out->len = best_len;
            out->distance = backward;
            out->score = best_score;
          }
        }
      }
    }
    StoreH42(self, data, ring_buffer_mask, cur_ix);
  }
  if (out->score == min_score) {
    SearchInStaticDictionary(dictionary, self->common, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 0);
  }
}

c_pp "static inline size_t HashTypeLengthH54(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH54(void) {
  return 8;
}

c_pp "static inline size_t StoreLookaheadH54(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH54(void) {
  return 8;
}

c_fn static uint32_t HashBytesH54(const uint8_t * data) {
  const uint64_t h = ((BrotliUnalignedRead64(data) << (64 - 8 * 7)) * kHashMul64);
  return (uint32_t)(h >> (64 - 20));
}

c_struct H54 {
  HasherCommon * common;
  uint32_t * buckets_;
};

c_typedef struct H54 H54;

c_fn static void InitializeH54(HasherCommon * common, H54 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  (void)(params);
  self->buckets_ = (uint32_t *)common->extra[0];
}

c_fn static void PrepareH54(H54 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  uint32_t * restrict buckets = self->buckets_;
  size_t partial_prepare_threshold = (1 << 20) >> 5;
  if (one_shot && input_size <= partial_prepare_threshold) {
    size_t i;
    for (i = 0; i < input_size; ++i) {
      const uint32_t key = HashBytesH54(&data[i]);
      if ((1 << 2) == 1) {
        buckets[key] = 0;
      } else {
        uint32_t j;
        for (j = 0; j < (1 << 2); ++j) {
          buckets[(key + (j << 3)) & ((1 << 20) - 1)] = 0;
        }
      }
    }
  } else {
    memset(buckets, 0, (sizeof(uint32_t)) * (1 << 20));
  }
}

c_pp "static inline void HashMemAllocInBytesH54(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH54(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  (void)(params);
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = (sizeof(uint32_t)) * (1 << 20);
}

c_pp "static inline void StoreH54(H54 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH54(H54 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  const uint32_t key = HashBytesH54(&data[ix & mask]);
  if ((1 << 2) == 1) {
    self->buckets_[key] = (uint32_t)ix;
  } else {
    const uint32_t off = ix & (((1 << 2) - 1) << 3);
    self->buckets_[(key + off) & ((1 << 20) - 1)] = (uint32_t)ix;
  }
}

c_pp "static inline void StoreRangeH54(H54 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH54(H54 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  size_t i;
  for (i = ix_start; i < ix_end; ++i) {
    StoreH54(self, data, mask, i);
  }
}

c_pp "static inline void StitchToPreviousBlockH54(H54 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH54(H54 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask) {
  if (num_bytes >= HashTypeLengthH54() - 1 && position >= 3) {
    StoreH54(self, ringbuffer, ringbuffer_mask, position - 3);
    StoreH54(self, ringbuffer, ringbuffer_mask, position - 2);
    StoreH54(self, ringbuffer, ringbuffer_mask, position - 1);
  }
}

c_pp "static inline void PrepareDistanceCacheH54(H54 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH54(H54 * restrict self, int * restrict distance_cache) {
  (void)(self);
  (void)(distance_cache);
}

c_pp "static inline void FindLongestMatchH54(H54 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH54(H54 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  uint32_t * restrict buckets = self->buckets_;
  const size_t best_len_in = out->len;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  int compare_char = data[cur_ix_masked + best_len_in];
  size_t key = HashBytesH54(&data[cur_ix_masked]);
  size_t key_out;
  size_t min_score = out->score;
  size_t best_score = out->score;
  size_t best_len = best_len_in;
  size_t cached_backward = (size_t)distance_cache[0];
  size_t prev_ix = cur_ix - cached_backward;
  out->len_code_delta = 0;
  if (prev_ix < cur_ix && cached_backward <= max_backward) {
    prev_ix &= (uint32_t)ring_buffer_mask;
    if (compare_char == data[prev_ix + best_len]) {
      const size_t len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 4) {
        const size_t score = BackwardReferenceScoreUsingLastDistance(len);
        if (best_score < score) {
          out->len = len;
          out->distance = cached_backward;
          out->score = score;
          if ((1 << 2) == 1) {
            buckets[key] = (uint32_t)cur_ix;
            return;
          } else {
            best_len = len;
            best_score = score;
            compare_char = data[cur_ix_masked + len];
          }
        }
      }
    }
  }
  if ((1 << 2) == 1) {
    size_t backward;
    size_t len;
    prev_ix = buckets[key];
    buckets[key] = (uint32_t)cur_ix;
    backward = cur_ix - prev_ix;
    prev_ix &= (uint32_t)ring_buffer_mask;
    if (compare_char != data[prev_ix + best_len_in]) {
      return;
    }
    if ((__builtin_expect(backward == 0 || backward > max_backward, 0))) {
      return;
    }
    len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
    if (len >= 4) {
      const size_t score = BackwardReferenceScore(len, backward);
      if (best_score < score) {
        out->len = len;
        out->distance = backward;
        out->score = score;
        return;
      }
    }
  } else {
    size_t keys[4];
    size_t i;
    for (i = 0; i < (1 << 2); ++i) {
      keys[i] = (key + (i << 3)) & ((1 << 20) - 1);
    }
    key_out = keys[(cur_ix & (((1 << 2) - 1) << 3)) >> 3];
    for (i = 0; i < (1 << 2); ++i) {
      size_t len;
      size_t backward;
      prev_ix = buckets[keys[i]];
      backward = cur_ix - prev_ix;
      prev_ix &= (uint32_t)ring_buffer_mask;
      if (compare_char != data[prev_ix + best_len]) {
        continue;
      }
      if ((__builtin_expect(backward == 0 || backward > max_backward, 0))) {
        continue;
      }
      len = FindMatchLengthWithLimit(&data[prev_ix], &data[cur_ix_masked], max_length);
      if (len >= 4) {
        const size_t score = BackwardReferenceScore(len, backward);
        if (best_score < score) {
          best_len = len;
          out->len = len;
          compare_char = data[cur_ix_masked + len];
          best_score = score;
          out->score = score;
          out->distance = backward;
        }
      }
    }
  }
  if (0 && min_score == out->score) {
    SearchInStaticDictionary(dictionary, self->common, &data[cur_ix_masked], max_length, dictionary_distance, max_distance, out, 1);
  }
  if ((1 << 2) != 1) {
    buckets[key_out] = (uint32_t)cur_ix;
  }
}

c_global static const uint32_t kRollingHashMul32HROLLING_FAST = 69069;

c_global static const uint32_t kInvalidPosHROLLING_FAST = 4294967295U;

c_pp "static inline size_t HashTypeLengthHROLLING_FAST(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthHROLLING_FAST(void) {
  return 4;
}

c_pp "static inline size_t StoreLookaheadHROLLING_FAST(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadHROLLING_FAST(void) {
  return 4;
}

c_fn static uint32_t HashByteHROLLING_FAST(uint8_t byte) {
  return (uint32_t)byte + 1U;
}

c_fn static uint32_t HashRollingFunctionInitialHROLLING_FAST(uint32_t state, uint8_t add, uint32_t factor) {
  return (uint32_t)(factor * state + HashByteHROLLING_FAST(add));
}

c_fn static uint32_t HashRollingFunctionHROLLING_FAST(uint32_t state, uint8_t add, uint8_t rem, uint32_t factor, uint32_t factor_remove) {
  return (uint32_t)(factor * state + HashByteHROLLING_FAST(add) - factor_remove * HashByteHROLLING_FAST(rem));
}

c_struct HROLLING_FAST {
  uint32_t state;
  uint32_t * table;
  size_t next_ix;
  uint32_t chunk_len;
  uint32_t factor;
  uint32_t factor_remove;
};

c_typedef struct HROLLING_FAST HROLLING_FAST;

c_fn static void InitializeHROLLING_FAST(HasherCommon * common, HROLLING_FAST * restrict self, const BrotliEncoderParams * params) {
  size_t i;
  self->state = 0;
  self->next_ix = 0;
  self->factor = kRollingHashMul32HROLLING_FAST;
  self->factor_remove = 1;
  for (i = 0; i < 32; i += 4) {
    self->factor_remove *= self->factor;
  }
  self->table = (uint32_t *)common->extra[0];
  for (i = 0; i < 16777216; i++) {
    self->table[i] = kInvalidPosHROLLING_FAST;
  }
  (void)(params);
}

c_fn static void PrepareHROLLING_FAST(HROLLING_FAST * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  size_t i;
  if (input_size < 32)
    return;
  self->state = 0;
  for (i = 0; i < 32; i += 4) {
    self->state = HashRollingFunctionInitialHROLLING_FAST(self->state, data[i], self->factor);
  }
  (void)(one_shot);
}

c_pp "static inline void HashMemAllocInBytesHROLLING_FAST(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesHROLLING_FAST(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  (void)(params);
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = 16777216 * (sizeof(uint32_t));
}

c_pp "static inline void StoreHROLLING_FAST(HROLLING_FAST *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreHROLLING_FAST(HROLLING_FAST * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  (void)(self);
  (void)(data);
  (void)(mask);
  (void)(ix);
}

c_pp "static inline void StoreRangeHROLLING_FAST(HROLLING_FAST *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeHROLLING_FAST(HROLLING_FAST * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  (void)(self);
  (void)(data);
  (void)(mask);
  (void)(ix_start);
  (void)(ix_end);
}

c_pp "static inline void StitchToPreviousBlockHROLLING_FAST(HROLLING_FAST *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockHROLLING_FAST(HROLLING_FAST * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ring_buffer_mask) {
  size_t position_masked;
  size_t available = num_bytes;
  if ((position & (4 - 1)) != 0) {
    size_t diff = 4 - (position & (4 - 1));
    available = (diff > available) ? 0 : (available - diff);
    position += diff;
  }
  position_masked = position & ring_buffer_mask;
  if (available > ring_buffer_mask - position_masked) {
    available = ring_buffer_mask - position_masked;
  }
  PrepareHROLLING_FAST(self, 0, available, ringbuffer + (position & ring_buffer_mask));
  self->next_ix = position;
  (void)(num_bytes);
}

c_pp "static inline void PrepareDistanceCacheHROLLING_FAST(HROLLING_FAST *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheHROLLING_FAST(HROLLING_FAST * restrict self, int * restrict distance_cache) {
  (void)(self);
  (void)(distance_cache);
}

c_pp "static inline void FindLongestMatchHROLLING_FAST(HROLLING_FAST *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchHROLLING_FAST(HROLLING_FAST * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t pos;
  if ((cur_ix & (4 - 1)) != 0)
    return;
  if (max_length < 32)
    return;
  for (pos = self->next_ix; pos <= cur_ix; pos += 4) {
    uint32_t code = self->state & ((16777216 * 64) - 1);
    uint8_t rem = data[pos & ring_buffer_mask];
    uint8_t add = data[(pos + 32) & ring_buffer_mask];
    size_t found_ix = kInvalidPosHROLLING_FAST;
    self->state = HashRollingFunctionHROLLING_FAST(self->state, add, rem, self->factor, self->factor_remove);
    if (code < 16777216) {
      found_ix = self->table[code];
      self->table[code] = (uint32_t)pos;
      if (pos == cur_ix && found_ix != kInvalidPosHROLLING_FAST) {
        size_t backward = (uint32_t)(cur_ix - found_ix);
        if (backward <= max_backward) {
          const size_t found_ix_masked = found_ix & ring_buffer_mask;
          const size_t len = FindMatchLengthWithLimit(&data[found_ix_masked], &data[cur_ix_masked], max_length);
          if (len >= 4 && len > out->len) {
            size_t score = BackwardReferenceScore(len, backward);
            if (score > out->score) {
              out->len = len;
              out->distance = backward;
              out->score = score;
              out->len_code_delta = 0;
            }
          }
        }
      }
    }
  }
  self->next_ix = cur_ix + 4;
  (void)(dictionary);
  (void)(distance_cache);
  (void)(dictionary_distance);
  (void)(max_distance);
}

c_global static const uint32_t kRollingHashMul32HROLLING = 69069;

c_global static const uint32_t kInvalidPosHROLLING = 4294967295U;

c_pp "static inline size_t HashTypeLengthHROLLING(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthHROLLING(void) {
  return 4;
}

c_pp "static inline size_t StoreLookaheadHROLLING(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadHROLLING(void) {
  return 4;
}

c_fn static uint32_t HashByteHROLLING(uint8_t byte) {
  return (uint32_t)byte + 1U;
}

c_fn static uint32_t HashRollingFunctionInitialHROLLING(uint32_t state, uint8_t add, uint32_t factor) {
  return (uint32_t)(factor * state + HashByteHROLLING(add));
}

c_fn static uint32_t HashRollingFunctionHROLLING(uint32_t state, uint8_t add, uint8_t rem, uint32_t factor, uint32_t factor_remove) {
  return (uint32_t)(factor * state + HashByteHROLLING(add) - factor_remove * HashByteHROLLING(rem));
}

c_struct HROLLING {
  uint32_t state;
  uint32_t * table;
  size_t next_ix;
  uint32_t chunk_len;
  uint32_t factor;
  uint32_t factor_remove;
};

c_typedef struct HROLLING HROLLING;

c_fn static void InitializeHROLLING(HasherCommon * common, HROLLING * restrict self, const BrotliEncoderParams * params) {
  size_t i;
  self->state = 0;
  self->next_ix = 0;
  self->factor = kRollingHashMul32HROLLING;
  self->factor_remove = 1;
  for (i = 0; i < 32; i += 1) {
    self->factor_remove *= self->factor;
  }
  self->table = (uint32_t *)common->extra[0];
  for (i = 0; i < 16777216; i++) {
    self->table[i] = kInvalidPosHROLLING;
  }
  (void)(params);
}

c_fn static void PrepareHROLLING(HROLLING * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  size_t i;
  if (input_size < 32)
    return;
  self->state = 0;
  for (i = 0; i < 32; i += 1) {
    self->state = HashRollingFunctionInitialHROLLING(self->state, data[i], self->factor);
  }
  (void)(one_shot);
}

c_pp "static inline void HashMemAllocInBytesHROLLING(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesHROLLING(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  (void)(params);
  (void)(one_shot);
  (void)(input_size);
  alloc_size[0] = 16777216 * (sizeof(uint32_t));
}

c_pp "static inline void StoreHROLLING(HROLLING *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreHROLLING(HROLLING * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  (void)(self);
  (void)(data);
  (void)(mask);
  (void)(ix);
}

c_pp "static inline void StoreRangeHROLLING(HROLLING *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeHROLLING(HROLLING * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  (void)(self);
  (void)(data);
  (void)(mask);
  (void)(ix_start);
  (void)(ix_end);
}

c_pp "static inline void StitchToPreviousBlockHROLLING(HROLLING *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockHROLLING(HROLLING * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ring_buffer_mask) {
  size_t position_masked;
  size_t available = num_bytes;
  if ((position & (1 - 1)) != 0) {
    size_t diff = 1 - (position & (1 - 1));
    available = (diff > available) ? 0 : (available - diff);
    position += diff;
  }
  position_masked = position & ring_buffer_mask;
  if (available > ring_buffer_mask - position_masked) {
    available = ring_buffer_mask - position_masked;
  }
  PrepareHROLLING(self, 0, available, ringbuffer + (position & ring_buffer_mask));
  self->next_ix = position;
  (void)(num_bytes);
}

c_pp "static inline void PrepareDistanceCacheHROLLING(HROLLING *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheHROLLING(HROLLING * restrict self, int * restrict distance_cache) {
  (void)(self);
  (void)(distance_cache);
}

c_pp "static inline void FindLongestMatchHROLLING(HROLLING *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchHROLLING(HROLLING * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t pos;
  if ((cur_ix & (1 - 1)) != 0)
    return;
  if (max_length < 32)
    return;
  for (pos = self->next_ix; pos <= cur_ix; pos += 1) {
    uint32_t code = self->state & ((16777216 * 64) - 1);
    uint8_t rem = data[pos & ring_buffer_mask];
    uint8_t add = data[(pos + 32) & ring_buffer_mask];
    size_t found_ix = kInvalidPosHROLLING;
    self->state = HashRollingFunctionHROLLING(self->state, add, rem, self->factor, self->factor_remove);
    if (code < 16777216) {
      found_ix = self->table[code];
      self->table[code] = (uint32_t)pos;
      if (pos == cur_ix && found_ix != kInvalidPosHROLLING) {
        size_t backward = (uint32_t)(cur_ix - found_ix);
        if (backward <= max_backward) {
          const size_t found_ix_masked = found_ix & ring_buffer_mask;
          const size_t len = FindMatchLengthWithLimit(&data[found_ix_masked], &data[cur_ix_masked], max_length);
          if (len >= 4 && len > out->len) {
            size_t score = BackwardReferenceScore(len, backward);
            if (score > out->score) {
              out->len = len;
              out->distance = backward;
              out->score = score;
              out->len_code_delta = 0;
            }
          }
        }
      }
    }
  }
  self->next_ix = cur_ix + 1;
  (void)(dictionary);
  (void)(distance_cache);
  (void)(dictionary_distance);
  (void)(max_distance);
}

c_pp "static inline size_t HashTypeLengthH35(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH35(void) {
  size_t a = HashTypeLengthH3();
  size_t b = HashTypeLengthHROLLING_FAST();
  return a > b ? a : b;
}

c_pp "static inline size_t StoreLookaheadH35(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH35(void) {
  size_t a = StoreLookaheadH3();
  size_t b = StoreLookaheadHROLLING_FAST();
  return a > b ? a : b;
}

c_struct H35 {
  H3 ha;
  HROLLING_FAST hb;
  HasherCommon ha_common;
  HasherCommon hb_common;
  HasherCommon * common;
  int fresh;
  const BrotliEncoderParams * params;
};

c_typedef struct H35 H35;

c_fn static void InitializeH35(HasherCommon * common, H35 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  self->ha_common = *self->common;
  self->hb_common = *self->common;
  self->fresh = 1;
  self->params = params;
}

c_fn static void PrepareH35(H35 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  if (self->fresh) {
    self->fresh = 0;
    self->ha_common.extra[0] = self->common->extra[0];
    self->ha_common.extra[1] = self->common->extra[1];
    self->ha_common.extra[2] = ((void *)0);
    self->ha_common.extra[3] = ((void *)0);
    self->hb_common.extra[0] = self->common->extra[2];
    self->hb_common.extra[1] = self->common->extra[3];
    self->hb_common.extra[2] = ((void *)0);
    self->hb_common.extra[3] = ((void *)0);
    InitializeH3(&self->ha_common, &self->ha, self->params);
    InitializeHROLLING_FAST(&self->hb_common, &self->hb, self->params);
  }
  PrepareH3(&self->ha, one_shot, input_size, data);
  PrepareHROLLING_FAST(&self->hb, one_shot, input_size, data);
}

c_pp "static inline void HashMemAllocInBytesH35(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH35(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  size_t alloc_size_a[4] = { 0 };
  size_t alloc_size_b[4] = { 0 };
  HashMemAllocInBytesH3(params, one_shot, input_size, alloc_size_a);
  HashMemAllocInBytesHROLLING_FAST(params, one_shot, input_size, alloc_size_b);
  if (alloc_size_a[2] != 0 || alloc_size_a[3] != 0)
    exit(1);
  if (alloc_size_b[2] != 0 || alloc_size_b[3] != 0)
    exit(1);
  alloc_size[0] = alloc_size_a[0];
  alloc_size[1] = alloc_size_a[1];
  alloc_size[2] = alloc_size_b[0];
  alloc_size[3] = alloc_size_b[1];
}

c_pp "static inline void StoreH35(H35 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH35(H35 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  StoreH3(&self->ha, data, mask, ix);
  StoreHROLLING_FAST(&self->hb, data, mask, ix);
}

c_pp "static inline void StoreRangeH35(H35 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH35(H35 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  StoreRangeH3(&self->ha, data, mask, ix_start, ix_end);
  StoreRangeHROLLING_FAST(&self->hb, data, mask, ix_start, ix_end);
}

c_pp "static inline void StitchToPreviousBlockH35(H35 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH35(H35 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ring_buffer_mask) {
  StitchToPreviousBlockH3(&self->ha, num_bytes, position, ringbuffer, ring_buffer_mask);
  StitchToPreviousBlockHROLLING_FAST(&self->hb, num_bytes, position, ringbuffer, ring_buffer_mask);
}

c_pp "static inline void PrepareDistanceCacheH35(H35 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH35(H35 * restrict self, int * restrict distance_cache) {
  PrepareDistanceCacheH3(&self->ha, distance_cache);
  PrepareDistanceCacheHROLLING_FAST(&self->hb, distance_cache);
}

c_pp "static inline void FindLongestMatchH35(H35 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH35(H35 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  FindLongestMatchH3(&self->ha, dictionary, data, ring_buffer_mask, distance_cache, cur_ix, max_length, max_backward, dictionary_distance, max_distance, out);
  FindLongestMatchHROLLING_FAST(&self->hb, dictionary, data, ring_buffer_mask, distance_cache, cur_ix, max_length, max_backward, dictionary_distance, max_distance, out);
}

c_pp "static inline size_t HashTypeLengthH55(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH55(void) {
  size_t a = HashTypeLengthH54();
  size_t b = HashTypeLengthHROLLING_FAST();
  return a > b ? a : b;
}

c_pp "static inline size_t StoreLookaheadH55(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH55(void) {
  size_t a = StoreLookaheadH54();
  size_t b = StoreLookaheadHROLLING_FAST();
  return a > b ? a : b;
}

c_struct H55 {
  H54 ha;
  HROLLING_FAST hb;
  HasherCommon ha_common;
  HasherCommon hb_common;
  HasherCommon * common;
  int fresh;
  const BrotliEncoderParams * params;
};

c_typedef struct H55 H55;

c_fn static void InitializeH55(HasherCommon * common, H55 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  self->ha_common = *self->common;
  self->hb_common = *self->common;
  self->fresh = 1;
  self->params = params;
}

c_fn static void PrepareH55(H55 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  if (self->fresh) {
    self->fresh = 0;
    self->ha_common.extra[0] = self->common->extra[0];
    self->ha_common.extra[1] = self->common->extra[1];
    self->ha_common.extra[2] = ((void *)0);
    self->ha_common.extra[3] = ((void *)0);
    self->hb_common.extra[0] = self->common->extra[2];
    self->hb_common.extra[1] = self->common->extra[3];
    self->hb_common.extra[2] = ((void *)0);
    self->hb_common.extra[3] = ((void *)0);
    InitializeH54(&self->ha_common, &self->ha, self->params);
    InitializeHROLLING_FAST(&self->hb_common, &self->hb, self->params);
  }
  PrepareH54(&self->ha, one_shot, input_size, data);
  PrepareHROLLING_FAST(&self->hb, one_shot, input_size, data);
}

c_pp "static inline void HashMemAllocInBytesH55(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH55(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  size_t alloc_size_a[4] = { 0 };
  size_t alloc_size_b[4] = { 0 };
  HashMemAllocInBytesH54(params, one_shot, input_size, alloc_size_a);
  HashMemAllocInBytesHROLLING_FAST(params, one_shot, input_size, alloc_size_b);
  if (alloc_size_a[2] != 0 || alloc_size_a[3] != 0)
    exit(1);
  if (alloc_size_b[2] != 0 || alloc_size_b[3] != 0)
    exit(1);
  alloc_size[0] = alloc_size_a[0];
  alloc_size[1] = alloc_size_a[1];
  alloc_size[2] = alloc_size_b[0];
  alloc_size[3] = alloc_size_b[1];
}

c_pp "static inline void StoreH55(H55 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH55(H55 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  StoreH54(&self->ha, data, mask, ix);
  StoreHROLLING_FAST(&self->hb, data, mask, ix);
}

c_pp "static inline void StoreRangeH55(H55 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH55(H55 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  StoreRangeH54(&self->ha, data, mask, ix_start, ix_end);
  StoreRangeHROLLING_FAST(&self->hb, data, mask, ix_start, ix_end);
}

c_pp "static inline void StitchToPreviousBlockH55(H55 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH55(H55 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ring_buffer_mask) {
  StitchToPreviousBlockH54(&self->ha, num_bytes, position, ringbuffer, ring_buffer_mask);
  StitchToPreviousBlockHROLLING_FAST(&self->hb, num_bytes, position, ringbuffer, ring_buffer_mask);
}

c_pp "static inline void PrepareDistanceCacheH55(H55 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH55(H55 * restrict self, int * restrict distance_cache) {
  PrepareDistanceCacheH54(&self->ha, distance_cache);
  PrepareDistanceCacheHROLLING_FAST(&self->hb, distance_cache);
}

c_pp "static inline void FindLongestMatchH55(H55 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH55(H55 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  FindLongestMatchH54(&self->ha, dictionary, data, ring_buffer_mask, distance_cache, cur_ix, max_length, max_backward, dictionary_distance, max_distance, out);
  FindLongestMatchHROLLING_FAST(&self->hb, dictionary, data, ring_buffer_mask, distance_cache, cur_ix, max_length, max_backward, dictionary_distance, max_distance, out);
}

c_pp "static inline size_t HashTypeLengthH65(void) __attribute__((always_inline));"
c_fn static inline size_t HashTypeLengthH65(void) {
  size_t a = HashTypeLengthH6();
  size_t b = HashTypeLengthHROLLING();
  return a > b ? a : b;
}

c_pp "static inline size_t StoreLookaheadH65(void) __attribute__((always_inline));"
c_fn static inline size_t StoreLookaheadH65(void) {
  size_t a = StoreLookaheadH6();
  size_t b = StoreLookaheadHROLLING();
  return a > b ? a : b;
}

c_struct H65 {
  H6 ha;
  HROLLING hb;
  HasherCommon ha_common;
  HasherCommon hb_common;
  HasherCommon * common;
  int fresh;
  const BrotliEncoderParams * params;
};

c_typedef struct H65 H65;

c_fn static void InitializeH65(HasherCommon * common, H65 * restrict self, const BrotliEncoderParams * params) {
  self->common = common;
  self->ha_common = *self->common;
  self->hb_common = *self->common;
  self->fresh = 1;
  self->params = params;
}

c_fn static void PrepareH65(H65 * restrict self, int one_shot, size_t input_size, const uint8_t * restrict data) {
  if (self->fresh) {
    self->fresh = 0;
    self->ha_common.extra[0] = self->common->extra[0];
    self->ha_common.extra[1] = self->common->extra[1];
    self->ha_common.extra[2] = ((void *)0);
    self->ha_common.extra[3] = ((void *)0);
    self->hb_common.extra[0] = self->common->extra[2];
    self->hb_common.extra[1] = self->common->extra[3];
    self->hb_common.extra[2] = ((void *)0);
    self->hb_common.extra[3] = ((void *)0);
    InitializeH6(&self->ha_common, &self->ha, self->params);
    InitializeHROLLING(&self->hb_common, &self->hb, self->params);
  }
  PrepareH6(&self->ha, one_shot, input_size, data);
  PrepareHROLLING(&self->hb, one_shot, input_size, data);
}

c_pp "static inline void HashMemAllocInBytesH65(const BrotliEncoderParams *, int, size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HashMemAllocInBytesH65(const BrotliEncoderParams * params, int one_shot, size_t input_size, size_t * alloc_size) {
  size_t alloc_size_a[4] = { 0 };
  size_t alloc_size_b[4] = { 0 };
  HashMemAllocInBytesH6(params, one_shot, input_size, alloc_size_a);
  HashMemAllocInBytesHROLLING(params, one_shot, input_size, alloc_size_b);
  if (alloc_size_a[2] != 0 || alloc_size_a[3] != 0)
    exit(1);
  if (alloc_size_b[2] != 0 || alloc_size_b[3] != 0)
    exit(1);
  alloc_size[0] = alloc_size_a[0];
  alloc_size[1] = alloc_size_a[1];
  alloc_size[2] = alloc_size_b[0];
  alloc_size[3] = alloc_size_b[1];
}

c_pp "static inline void StoreH65(H65 *restrict, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreH65(H65 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix) {
  StoreH6(&self->ha, data, mask, ix);
  StoreHROLLING(&self->hb, data, mask, ix);
}

c_pp "static inline void StoreRangeH65(H65 *restrict, const uint8_t *restrict, const size_t, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void StoreRangeH65(H65 * restrict self, const uint8_t * restrict data, const size_t mask, const size_t ix_start, const size_t ix_end) {
  StoreRangeH6(&self->ha, data, mask, ix_start, ix_end);
  StoreRangeHROLLING(&self->hb, data, mask, ix_start, ix_end);
}

c_pp "static inline void StitchToPreviousBlockH65(H65 *restrict, size_t, size_t, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline void StitchToPreviousBlockH65(H65 * restrict self, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ring_buffer_mask) {
  StitchToPreviousBlockH6(&self->ha, num_bytes, position, ringbuffer, ring_buffer_mask);
  StitchToPreviousBlockHROLLING(&self->hb, num_bytes, position, ringbuffer, ring_buffer_mask);
}

c_pp "static inline void PrepareDistanceCacheH65(H65 *restrict, int *restrict) __attribute__((always_inline));"
c_fn static inline void PrepareDistanceCacheH65(H65 * restrict self, int * restrict distance_cache) {
  PrepareDistanceCacheH6(&self->ha, distance_cache);
  PrepareDistanceCacheHROLLING(&self->hb, distance_cache);
}

c_pp "static inline void FindLongestMatchH65(H65 *restrict, const BrotliEncoderDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindLongestMatchH65(H65 * restrict self, const BrotliEncoderDictionary * dictionary, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_backward, const size_t dictionary_distance, const size_t max_distance, HasherSearchResult * restrict out) {
  FindLongestMatchH6(&self->ha, dictionary, data, ring_buffer_mask, distance_cache, cur_ix, max_length, max_backward, dictionary_distance, max_distance, out);
  FindLongestMatchHROLLING(&self->hb, dictionary, data, ring_buffer_mask, distance_cache, cur_ix, max_length, max_backward, dictionary_distance, max_distance, out);
}

c_typedef struct {
  HasherCommon common;
  union {
    H2 _H2;
    H3 _H3;
    H4 _H4;
    H5 _H5;
    H6 _H6;
    H40 _H40;
    H41 _H41;
    H42 _H42;
    H54 _H54;
    H58 _H58;
    H59 _H59;
    H68 _H68;
    H35 _H35;
    H55 _H55;
    H65 _H65;
    H10 _H10;
  } privat;
} Hasher;

c_pp "static inline void HasherInit(Hasher *) __attribute__((always_inline));"
c_fn static inline void HasherInit(Hasher * hasher) {
  hasher->common.is_setup_ = 0;
  hasher->common.extra[0] = ((void *)0);
  hasher->common.extra[1] = ((void *)0);
  hasher->common.extra[2] = ((void *)0);
  hasher->common.extra[3] = ((void *)0);
  hasher->common.base64_regions = ((void *)0);
}

c_pp "static inline void DestroyHasher(MemoryManager *, Hasher *) __attribute__((always_inline));"
c_fn static inline void DestroyHasher(MemoryManager * m, Hasher * hasher) {
  if (hasher->common.extra[0] != ((void *)0)) {
    BrotliFree((m), (hasher->common.extra[0]));
    hasher->common.extra[0] = ((void *)0);
  }
  ;
  if (hasher->common.extra[1] != ((void *)0)) {
    BrotliFree((m), (hasher->common.extra[1]));
    hasher->common.extra[1] = ((void *)0);
  }
  ;
  if (hasher->common.extra[2] != ((void *)0)) {
    BrotliFree((m), (hasher->common.extra[2]));
    hasher->common.extra[2] = ((void *)0);
  }
  ;
  if (hasher->common.extra[3] != ((void *)0)) {
    BrotliFree((m), (hasher->common.extra[3]));
    hasher->common.extra[3] = ((void *)0);
  }
  ;
  if (hasher->common.base64_regions != ((void *)0)) {
    {
      BrotliFree((m), (hasher->common.base64_regions));
      hasher->common.base64_regions = ((void *)0);
    }
    ;
  }
}

c_pp "static inline void HasherReset(Hasher *) __attribute__((always_inline));"
c_fn static inline void HasherReset(Hasher * hasher) {
  hasher->common.is_prepared_ = 0;
}

c_pp "static inline void HasherSize(const BrotliEncoderParams *, int, const size_t, size_t *) __attribute__((always_inline));"
c_fn static inline void HasherSize(const BrotliEncoderParams * params, int one_shot, const size_t input_size, size_t * alloc_size) {
  switch (params->hasher.type) {
  case 2:
    HashMemAllocInBytesH2(params, one_shot, input_size, alloc_size);
  break;
  case 3:
    HashMemAllocInBytesH3(params, one_shot, input_size, alloc_size);
  break;
  case 4:
    HashMemAllocInBytesH4(params, one_shot, input_size, alloc_size);
  break;
  case 5:
    HashMemAllocInBytesH5(params, one_shot, input_size, alloc_size);
  break;
  case 6:
    HashMemAllocInBytesH6(params, one_shot, input_size, alloc_size);
  break;
  case 40:
    HashMemAllocInBytesH40(params, one_shot, input_size, alloc_size);
  break;
  case 41:
    HashMemAllocInBytesH41(params, one_shot, input_size, alloc_size);
  break;
  case 42:
    HashMemAllocInBytesH42(params, one_shot, input_size, alloc_size);
  break;
  case 54:
    HashMemAllocInBytesH54(params, one_shot, input_size, alloc_size);
  break;
  case 58:
    HashMemAllocInBytesH58(params, one_shot, input_size, alloc_size);
  break;
  case 59:
    HashMemAllocInBytesH59(params, one_shot, input_size, alloc_size);
  break;
  case 68:
    HashMemAllocInBytesH68(params, one_shot, input_size, alloc_size);
  break;
  case 35:
    HashMemAllocInBytesH35(params, one_shot, input_size, alloc_size);
  break;
  case 55:
    HashMemAllocInBytesH55(params, one_shot, input_size, alloc_size);
  break;
  case 65:
    HashMemAllocInBytesH65(params, one_shot, input_size, alloc_size);
  break;
  case 10:
    HashMemAllocInBytesH10(params, one_shot, input_size, alloc_size);
  break;
  default:
    break;
  }
}

c_pp "static inline void HasherSetup(MemoryManager *, Hasher *, BrotliEncoderParams *, const uint8_t *, size_t, size_t, int) __attribute__((always_inline));"
c_fn static inline void HasherSetup(MemoryManager * m, Hasher * hasher, BrotliEncoderParams * params, const uint8_t * data, size_t position, size_t input_size, int is_last) {
  int one_shot = (position == 0 && is_last);
  if (!hasher->common.is_setup_) {
    size_t alloc_size[4] = { 0 };
    size_t i;
    ChooseHasher(params, &params->hasher);
    hasher->common.params = params->hasher;
    hasher->common.dict_num_lookups = 0;
    hasher->common.dict_num_matches = 0;
    HasherSize(params, one_shot, input_size, alloc_size);
    for (i = 0; i < 4; ++i) {
      if (alloc_size[i] == 0)
        continue;
      hasher->common.extra[i] = ((alloc_size[i]) > 0 ? ((uint8_t *)BrotliAllocate((m), (alloc_size[i]) * (sizeof(uint8_t)))) : ((void *)0));
      if ((!!0) || (!!0))
        return;
    }
    if (params->base64_mode && params->max_base64_regions > 0) {
      hasher->common.base64_regions = ((params->max_base64_regions) > 0 ? ((Base64Region *)BrotliAllocate((m), (params->max_base64_regions) * (sizeof(Base64Region)))) : ((void *)0));
      if ((!!0) || (!!0)) {
        return;
      }
    }
    switch (hasher->common.params.type) {
    case 2:
      InitializeH2(&hasher->common, &hasher->privat._H2, params);
    break;
    case 3:
      InitializeH3(&hasher->common, &hasher->privat._H3, params);
    break;
    case 4:
      InitializeH4(&hasher->common, &hasher->privat._H4, params);
    break;
    case 5:
      InitializeH5(&hasher->common, &hasher->privat._H5, params);
    break;
    case 6:
      InitializeH6(&hasher->common, &hasher->privat._H6, params);
    break;
    case 40:
      InitializeH40(&hasher->common, &hasher->privat._H40, params);
    break;
    case 41:
      InitializeH41(&hasher->common, &hasher->privat._H41, params);
    break;
    case 42:
      InitializeH42(&hasher->common, &hasher->privat._H42, params);
    break;
    case 54:
      InitializeH54(&hasher->common, &hasher->privat._H54, params);
    break;
    case 58:
      InitializeH58(&hasher->common, &hasher->privat._H58, params);
    break;
    case 59:
      InitializeH59(&hasher->common, &hasher->privat._H59, params);
    break;
    case 68:
      InitializeH68(&hasher->common, &hasher->privat._H68, params);
    break;
    case 35:
      InitializeH35(&hasher->common, &hasher->privat._H35, params);
    break;
    case 55:
      InitializeH55(&hasher->common, &hasher->privat._H55, params);
    break;
    case 65:
      InitializeH65(&hasher->common, &hasher->privat._H65, params);
    break;
    case 10:
      InitializeH10(&hasher->common, &hasher->privat._H10, params);
    break;
    ;
    default:
      break;
    }
    HasherReset(hasher);
    hasher->common.is_setup_ = 1;
  }
  if (!hasher->common.is_prepared_) {
    switch (hasher->common.params.type) {
    case 2:
      PrepareH2(&hasher->privat._H2, one_shot, input_size, data);
    break;
    case 3:
      PrepareH3(&hasher->privat._H3, one_shot, input_size, data);
    break;
    case 4:
      PrepareH4(&hasher->privat._H4, one_shot, input_size, data);
    break;
    case 5:
      PrepareH5(&hasher->privat._H5, one_shot, input_size, data);
    break;
    case 6:
      PrepareH6(&hasher->privat._H6, one_shot, input_size, data);
    break;
    case 40:
      PrepareH40(&hasher->privat._H40, one_shot, input_size, data);
    break;
    case 41:
      PrepareH41(&hasher->privat._H41, one_shot, input_size, data);
    break;
    case 42:
      PrepareH42(&hasher->privat._H42, one_shot, input_size, data);
    break;
    case 54:
      PrepareH54(&hasher->privat._H54, one_shot, input_size, data);
    break;
    case 58:
      PrepareH58(&hasher->privat._H58, one_shot, input_size, data);
    break;
    case 59:
      PrepareH59(&hasher->privat._H59, one_shot, input_size, data);
    break;
    case 68:
      PrepareH68(&hasher->privat._H68, one_shot, input_size, data);
    break;
    case 35:
      PrepareH35(&hasher->privat._H35, one_shot, input_size, data);
    break;
    case 55:
      PrepareH55(&hasher->privat._H55, one_shot, input_size, data);
    break;
    case 65:
      PrepareH65(&hasher->privat._H65, one_shot, input_size, data);
    break;
    case 10:
      PrepareH10(&hasher->privat._H10, one_shot, input_size, data);
    break;
    default:
      break;
    }
    hasher->common.is_prepared_ = 1;
  }
}

c_pp "static inline void InitOrStitchToPreviousBlock(MemoryManager *, Hasher *, const uint8_t *, size_t, BrotliEncoderParams *, size_t, size_t, int) __attribute__((always_inline));"
c_fn static inline void InitOrStitchToPreviousBlock(MemoryManager * m, Hasher * hasher, const uint8_t * data, size_t mask, BrotliEncoderParams * params, size_t position, size_t input_size, int is_last) {
  HasherSetup(m, hasher, params, data, position, input_size, is_last);
  if ((!!0))
    return;
  switch (hasher->common.params.type) {
  case 2:
    StitchToPreviousBlockH2(&hasher->privat._H2, input_size, position, data, mask);
  break;
  case 3:
    StitchToPreviousBlockH3(&hasher->privat._H3, input_size, position, data, mask);
  break;
  case 4:
    StitchToPreviousBlockH4(&hasher->privat._H4, input_size, position, data, mask);
  break;
  case 5:
    StitchToPreviousBlockH5(&hasher->privat._H5, input_size, position, data, mask);
  break;
  case 6:
    StitchToPreviousBlockH6(&hasher->privat._H6, input_size, position, data, mask);
  break;
  case 40:
    StitchToPreviousBlockH40(&hasher->privat._H40, input_size, position, data, mask);
  break;
  case 41:
    StitchToPreviousBlockH41(&hasher->privat._H41, input_size, position, data, mask);
  break;
  case 42:
    StitchToPreviousBlockH42(&hasher->privat._H42, input_size, position, data, mask);
  break;
  case 54:
    StitchToPreviousBlockH54(&hasher->privat._H54, input_size, position, data, mask);
  break;
  case 58:
    StitchToPreviousBlockH58(&hasher->privat._H58, input_size, position, data, mask);
  break;
  case 59:
    StitchToPreviousBlockH59(&hasher->privat._H59, input_size, position, data, mask);
  break;
  case 68:
    StitchToPreviousBlockH68(&hasher->privat._H68, input_size, position, data, mask);
  break;
  case 35:
    StitchToPreviousBlockH35(&hasher->privat._H35, input_size, position, data, mask);
  break;
  case 55:
    StitchToPreviousBlockH55(&hasher->privat._H55, input_size, position, data, mask);
  break;
  case 65:
    StitchToPreviousBlockH65(&hasher->privat._H65, input_size, position, data, mask);
  break;
  case 10:
    StitchToPreviousBlockH10(&hasher->privat._H10, input_size, position, data, mask);
  break;
  default:
    break;
  }
}

c_pp "static inline void FindCompoundDictionaryMatch(const PreparedDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindCompoundDictionaryMatch(const PreparedDictionary * self, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t distance_offset, const size_t max_distance, HasherSearchResult * restrict out) {
  const uint32_t source_size = self->source_size;
  const size_t boundary = distance_offset - source_size;
  const uint32_t hash_bits = self->hash_bits;
  const uint32_t bucket_bits = self->bucket_bits;
  const uint32_t slot_bits = self->slot_bits;
  const uint32_t hash_shift = 64U - bucket_bits;
  const uint32_t slot_mask = (~((uint32_t)0U)) >> (32 - slot_bits);
  const uint64_t hash_mask = (~((uint64_t)0U)) >> (64 - hash_bits);
  const uint32_t * slot_offsets = (uint32_t *)(&self[1]);
  const uint16_t * heads = (uint16_t *)(&slot_offsets[(size_t)1U << slot_bits]);
  const uint32_t * items = (uint32_t *)(&heads[(size_t)1U << bucket_bits]);
  const uint8_t * source = ((void *)0);
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t best_score = out->score;
  size_t best_len = out->len;
  size_t i;
  const uint64_t h = (BrotliUnalignedRead64(&data[cur_ix_masked]) & hash_mask) * kPreparedDictionaryHashMul64Long;
  const uint32_t key = (uint32_t)(h >> hash_shift);
  const uint32_t slot = key & slot_mask;
  const uint32_t head = heads[key];
  const uint32_t * restrict chain = &items[slot_offsets[slot] + head];
  uint32_t item = (head == 65535) ? 1 : 0;
  const void * tail = (void *)&items[self->num_items];
  if (self->magic == kPreparedDictionaryMagic) {
    source = (const uint8_t *)tail;
  } else {
    source = (const uint8_t *)BROTLI_UNALIGNED_LOAD_PTR((const uint8_t * *)tail);
  }
  for (i = 0; i < 4; ++i) {
    const size_t distance = (size_t)distance_cache[i];
    size_t offset;
    size_t limit;
    size_t len;
    if (distance <= boundary || distance > distance_offset)
      continue;
    offset = distance_offset - distance;
    limit = source_size - offset;
    limit = limit > max_length ? max_length : limit;
    len = FindMatchLengthWithLimit(&source[offset], &data[cur_ix_masked], limit);
    if (len >= 2) {
      size_t score = BackwardReferenceScoreUsingLastDistance(len);
      if (best_score < score) {
        if (i != 0)
          score -= BackwardReferencePenaltyUsingLastDistance(i);
        if (best_score < score) {
          best_score = score;
          if (len > best_len)
            best_len = len;
          out->len = len;
          out->len_code_delta = 0;
          out->distance = distance;
          out->score = best_score;
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  while (item == 0) {
    size_t offset;
    size_t distance;
    size_t limit;
    item = *chain;
    chain++;
    offset = item & 2147483647;
    item &= 2147483648U;
    distance = distance_offset - offset;
    limit = source_size - offset;
    limit = (limit > max_length) ? max_length : limit;
    if (distance > max_distance)
      continue;
    if (cur_ix_masked + best_len > ring_buffer_mask || best_len >= limit || BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&source[offset + best_len - 3])) {
      continue;
    }
    {
      const size_t len = FindMatchLengthWithLimit(&source[offset], &data[cur_ix_masked], limit);
      if (len >= 4) {
        size_t score = BackwardReferenceScore(len, distance);
        if (best_score < score) {
          best_score = score;
          best_len = len;
          out->len = best_len;
          out->len_code_delta = 0;
          out->distance = distance;
          out->score = best_score;
        }
      }
    }
  }
}

c_pp "static inline size_t FindAllCompoundDictionaryMatches(const PreparedDictionary *, const uint8_t *restrict, const size_t, const size_t, const size_t, const size_t, const size_t, const size_t, BackwardMatch *, size_t) __attribute__((always_inline));"
c_fn static inline size_t FindAllCompoundDictionaryMatches(const PreparedDictionary * self, const uint8_t * restrict data, const size_t ring_buffer_mask, const size_t cur_ix, const size_t min_length, const size_t max_length, const size_t distance_offset, const size_t max_distance, BackwardMatch * matches, size_t match_limit) {
  const uint32_t source_size = self->source_size;
  const uint32_t hash_bits = self->hash_bits;
  const uint32_t bucket_bits = self->bucket_bits;
  const uint32_t slot_bits = self->slot_bits;
  const uint32_t hash_shift = 64U - bucket_bits;
  const uint32_t slot_mask = (~((uint32_t)0U)) >> (32 - slot_bits);
  const uint64_t hash_mask = (~((uint64_t)0U)) >> (64 - hash_bits);
  const uint32_t * slot_offsets = (uint32_t *)(&self[1]);
  const uint16_t * heads = (uint16_t *)(&slot_offsets[(size_t)1U << slot_bits]);
  const uint32_t * items = (uint32_t *)(&heads[(size_t)1U << bucket_bits]);
  const uint8_t * source = ((void *)0);
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t best_len = min_length;
  const uint64_t h = (BrotliUnalignedRead64(&data[cur_ix_masked]) & hash_mask) * kPreparedDictionaryHashMul64Long;
  const uint32_t key = (uint32_t)(h >> hash_shift);
  const uint32_t slot = key & slot_mask;
  const uint32_t head = heads[key];
  const uint32_t * restrict chain = &items[slot_offsets[slot] + head];
  uint32_t item = (head == 65535) ? 1 : 0;
  size_t found = 0;
  const void * tail = (void *)&items[self->num_items];
  if (self->magic == kPreparedDictionaryMagic) {
    source = (const uint8_t *)tail;
  } else {
    source = (const uint8_t *)BROTLI_UNALIGNED_LOAD_PTR((const uint8_t * *)tail);
  }
  while (item == 0) {
    size_t offset;
    size_t distance;
    size_t limit;
    size_t len;
    item = *chain;
    chain++;
    offset = item & 2147483647;
    item &= 2147483648U;
    distance = distance_offset - offset;
    limit = source_size - offset;
    limit = (limit > max_length) ? max_length : limit;
    if (distance > max_distance)
      continue;
    if (cur_ix_masked + best_len > ring_buffer_mask || best_len >= limit || data[cur_ix_masked + best_len] != source[offset + best_len]) {
      continue;
    }
    len = FindMatchLengthWithLimit(&source[offset], &data[cur_ix_masked], limit);
    if (len > best_len) {
      best_len = len;
      InitBackwardMatch(matches++, distance, len);
      found++;
      if (found == match_limit)
        break;
    }
  }
  return found;
}

c_pp "static inline void LookupCompoundDictionaryMatch(const CompoundDictionary *, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *) __attribute__((always_inline));"
c_fn static inline void LookupCompoundDictionaryMatch(const CompoundDictionary * addon, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_ring_buffer_distance, const size_t max_distance, HasherSearchResult * sr) {
  size_t base_offset = max_ring_buffer_distance + 1 + addon->total_size - 1;
  size_t d;
  for (d = 0; d < addon->num_chunks; ++d) {
    FindCompoundDictionaryMatch((const PreparedDictionary *)addon->chunks[d], data, ring_buffer_mask, distance_cache, cur_ix, max_length, base_offset - addon->chunk_offsets[d], max_distance, sr);
  }
}

c_pp "static inline size_t LookupAllCompoundDictionaryMatches(const CompoundDictionary *, const uint8_t *restrict, const size_t, const size_t, size_t, const size_t, const size_t, const size_t, BackwardMatch *, size_t) __attribute__((always_inline));"
c_fn static inline size_t LookupAllCompoundDictionaryMatches(const CompoundDictionary * addon, const uint8_t * restrict data, const size_t ring_buffer_mask, const size_t cur_ix, size_t min_length, const size_t max_length, const size_t max_ring_buffer_distance, const size_t max_distance, BackwardMatch * matches, size_t match_limit) {
  size_t base_offset = max_ring_buffer_distance + 1 + addon->total_size - 1;
  size_t d;
  size_t total_found = 0;
  for (d = 0; d < addon->num_chunks; ++d) {
    total_found += FindAllCompoundDictionaryMatches((const PreparedDictionary *)addon->chunks[d], data, ring_buffer_mask, cur_ix, min_length, max_length, base_offset - addon->chunk_offsets[d], max_distance, matches + total_found, match_limit - total_found);
    if (total_found == match_limit)
      break;
    if (total_found > 0) {
      min_length = BackwardMatchLength(&matches[total_found - 1]);
    }
  }
  return total_found;
}

c_struct PreparedDictionaryProbe {
  const uint32_t * chain;
  uint32_t item;
};

c_typedef struct PreparedDictionaryProbe PreparedDictionaryProbe;

c_pp "static inline void PrefetchCompoundDictionaryMatchOpt(const CompoundDictionary *, const uint8_t *restrict, const size_t, const size_t, PreparedDictionaryProbe *restrict) __attribute__((always_inline));"
c_fn static inline void PrefetchCompoundDictionaryMatchOpt(const CompoundDictionary * addon, const uint8_t * restrict data, const size_t ring_buffer_mask, const size_t cur_ix, PreparedDictionaryProbe * restrict probes) {
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  const uint64_t bytes = BrotliUnalignedRead64(&data[cur_ix_masked]);
  size_t d;
  for (d = 0; d < addon->num_chunks; ++d) {
    const PreparedDictionaryView * view = &addon->chunk_views[d];
    const uint64_t h = (bytes & view->hash_mask) * kPreparedDictionaryHashMul64Long;
    const uint32_t key = (uint32_t)(h >> view->hash_shift);
    const uint32_t slot = key & view->slot_mask;
    const uint32_t head = view->heads[key];
    const uint32_t * chain = &view->items[view->slot_offsets[slot] + head];
    __builtin_prefetch((chain), 0, 3);
    probes[d].chain = chain;
    probes[d].item = (head == 65535) ? 1 : 0;
    {
      const uint64_t h1 = ((bytes >> 8) & view->hash_mask) * kPreparedDictionaryHashMul64Long;
      __builtin_prefetch((&view->heads[(uint32_t)(h1 >> view->hash_shift)]), 0, 3);
    }
  }
}

c_pp "static inline void PrefetchCompoundDictionaryHeadsOpt(const CompoundDictionary *, const uint8_t *restrict, const size_t, const size_t) __attribute__((always_inline));"
c_fn static inline void PrefetchCompoundDictionaryHeadsOpt(const CompoundDictionary * addon, const uint8_t * restrict data, const size_t ring_buffer_mask, const size_t cur_ix) {
  const uint64_t bytes = BrotliUnalignedRead64(&data[cur_ix & ring_buffer_mask]);
  size_t d;
  for (d = 0; d < addon->num_chunks; ++d) {
    const PreparedDictionaryView * view = &addon->chunk_views[d];
    const uint64_t h = (bytes & view->hash_mask) * kPreparedDictionaryHashMul64Long;
    __builtin_prefetch((&view->heads[(uint32_t)(h >> view->hash_shift)]), 0, 3);
  }
}

c_pp "static inline void FindCompoundDictionaryMatchOpt(const PreparedDictionaryView *, const PreparedDictionaryProbe *restrict, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *restrict) __attribute__((always_inline));"
c_fn static inline void FindCompoundDictionaryMatchOpt(const PreparedDictionaryView * self, const PreparedDictionaryProbe * restrict probe, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t distance_offset, const size_t max_distance, HasherSearchResult * restrict out) {
  const uint32_t source_size = self->source_size;
  const size_t boundary = distance_offset - source_size;
  const uint8_t * source = self->source;
  const size_t cur_ix_masked = cur_ix & ring_buffer_mask;
  size_t best_score = out->score;
  size_t best_len = out->len;
  size_t i;
  const uint32_t * restrict chain = probe->chain;
  uint32_t item = probe->item;
  for (i = 0; i < 4; ++i) {
    const size_t distance = (size_t)distance_cache[i];
    size_t offset;
    size_t limit;
    size_t len;
    if (distance <= boundary || distance > distance_offset)
      continue;
    offset = distance_offset - distance;
    limit = source_size - offset;
    limit = limit > max_length ? max_length : limit;
    len = FindMatchLengthWithLimit(&source[offset], &data[cur_ix_masked], limit);
    if (len >= 2) {
      size_t score = BackwardReferenceScoreUsingLastDistance(len);
      if (best_score < score) {
        if (i != 0)
          score -= BackwardReferencePenaltyUsingLastDistance(i);
        if (best_score < score) {
          best_score = score;
          if (len > best_len)
            best_len = len;
          out->len = len;
          out->len_code_delta = 0;
          out->distance = distance;
          out->score = best_score;
        }
      }
    }
  }
  if (best_len < 3) {
    best_len = 3;
  }
  while (item == 0) {
    size_t offset;
    size_t distance;
    size_t limit;
    item = *chain;
    chain++;
    offset = item & 2147483647;
    item &= 2147483648U;
    distance = distance_offset - offset;
    limit = source_size - offset;
    limit = (limit > max_length) ? max_length : limit;
    if (distance > max_distance)
      continue;
    if (best_len >= limit || BrotliUnalignedRead32(&data[cur_ix_masked + best_len - 3]) != BrotliUnalignedRead32(&source[offset + best_len - 3])) {
      continue;
    }
    {
      const size_t len = FindMatchLengthWithLimit(&source[offset], &data[cur_ix_masked], limit);
      if (len >= 4) {
        size_t score = BackwardReferenceScore(len, distance);
        if (best_score < score) {
          best_score = score;
          best_len = len;
          out->len = best_len;
          out->len_code_delta = 0;
          out->distance = distance;
          out->score = best_score;
        }
      }
    }
  }
}

c_pp "static inline void LookupCompoundDictionaryMatchOpt(const CompoundDictionary *, const PreparedDictionaryProbe *restrict, const uint8_t *restrict, const size_t, const int *restrict, const size_t, const size_t, const size_t, const size_t, HasherSearchResult *) __attribute__((always_inline));"
c_fn static inline void LookupCompoundDictionaryMatchOpt(const CompoundDictionary * addon, const PreparedDictionaryProbe * restrict probes, const uint8_t * restrict data, const size_t ring_buffer_mask, const int * restrict distance_cache, const size_t cur_ix, const size_t max_length, const size_t max_ring_buffer_distance, const size_t max_distance, HasherSearchResult * sr) {
  size_t base_offset = max_ring_buffer_distance + 1 + addon->total_size - 1;
  size_t d;
  for (d = 0; d < addon->num_chunks; ++d) {
    FindCompoundDictionaryMatchOpt(&addon->chunk_views[d], &probes[d], data, ring_buffer_mask, distance_cache, cur_ix, max_length, base_offset - addon->chunk_offsets[d], max_distance, sr);
  }
}

c_proto void C2L_HIDDEN BrotliCreateZopfliBackwardReferences(MemoryManager * m, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals);

c_proto void C2L_HIDDEN BrotliCreateHqZopfliBackwardReferences(MemoryManager * m, size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals);

c_proto void C2L_HIDDEN BrotliCreateBackwardReferences(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals);

c_struct BlockSplit {
  size_t num_types;
  size_t num_blocks;
  uint8_t * types;
  uint32_t * lengths;
  size_t types_alloc_size;
  size_t lengths_alloc_size;
};

c_typedef struct BlockSplit BlockSplit;

c_proto void C2L_HIDDEN BrotliInitBlockSplit(BlockSplit * self);

c_proto void C2L_HIDDEN BrotliDestroyBlockSplit(MemoryManager * m, BlockSplit * self);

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

c_proto double C2L_HIDDEN BrotliBitsEntropy(const uint32_t * population, size_t size);

c_struct HuffmanTree {
  uint32_t total_count_;
  int16_t index_left_;
  int16_t index_right_or_value_;
};

c_typedef struct HuffmanTree HuffmanTree;

c_pp "static inline void InitHuffmanTree(HuffmanTree *, uint32_t, int16_t, int16_t) __attribute__((always_inline));"
c_fn static inline void InitHuffmanTree(HuffmanTree * self, uint32_t count, int16_t left, int16_t right) {
  self->total_count_ = count;
  self->index_left_ = left;
  self->index_right_or_value_ = right;
}

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const size_t kBrotliShellGaps[6];
c_pp "#pragma GCC visibility pop"

c_typedef int (*HuffmanTreeComparator)(const HuffmanTree *, const HuffmanTree *);

c_pp "static inline void SortHuffmanTreeItems(HuffmanTree *, const size_t, HuffmanTreeComparator) __attribute__((always_inline));"
c_fn static inline void SortHuffmanTreeItems(HuffmanTree * items, const size_t n, HuffmanTreeComparator comparator) {
  if (n < 13) {
    size_t i;
    for (i = 1; i < n; ++i) {
      HuffmanTree tmp = items[i];
      size_t k = i;
      size_t j = i - 1;
      while (comparator(&tmp, &items[j])) {
        items[k] = items[j];
        k = j;
        if (!j.-)
          break;
      }
      items[k] = tmp;
    }
    return;
  } else {
    int g = n < 57 ? 2 : 0;
    for (; g < 6; ++g) {
      size_t gap = kBrotliShellGaps[g];
      size_t i;
      for (i = gap; i < n; ++i) {
        size_t j = i;
        HuffmanTree tmp = items[i];
        for (; j >= gap && comparator(&tmp, &items[j - gap]); j -= gap) {
          items[j] = items[j - gap];
        }
        items[j] = tmp;
      }
    }
  }
}

c_struct MetaBlockSplit {
  BlockSplit literal_split;
  BlockSplit command_split;
  BlockSplit distance_split;
  uint32_t * literal_context_map;
  size_t literal_context_map_size;
  uint32_t * distance_context_map;
  size_t distance_context_map_size;
  HistogramLiteral * literal_histograms;
  size_t literal_histograms_size;
  HistogramCommand * command_histograms;
  size_t command_histograms_size;
  HistogramDistance * distance_histograms;
  size_t distance_histograms_size;
  uint8_t literal_is_base64[32];
};

c_typedef struct MetaBlockSplit MetaBlockSplit;

c_pp "static inline void InitMetaBlockSplit(MetaBlockSplit *) __attribute__((always_inline));"
c_fn static inline void InitMetaBlockSplit(MetaBlockSplit * mb) {
  BrotliInitBlockSplit(&mb->literal_split);
  BrotliInitBlockSplit(&mb->command_split);
  BrotliInitBlockSplit(&mb->distance_split);
  mb->literal_context_map = 0;
  mb->literal_context_map_size = 0;
  mb->distance_context_map = 0;
  mb->distance_context_map_size = 0;
  mb->literal_histograms = 0;
  mb->literal_histograms_size = 0;
  mb->command_histograms = 0;
  mb->command_histograms_size = 0;
  mb->distance_histograms = 0;
  mb->distance_histograms_size = 0;
  memset(mb->literal_is_base64, 0, (sizeof((mb->literal_is_base64))));
}

c_pp "static inline void DestroyMetaBlockSplit(MemoryManager *, MetaBlockSplit *) __attribute__((always_inline));"
c_fn static inline void DestroyMetaBlockSplit(MemoryManager * m, MetaBlockSplit * mb) {
  BrotliDestroyBlockSplit(m, &mb->literal_split);
  BrotliDestroyBlockSplit(m, &mb->command_split);
  BrotliDestroyBlockSplit(m, &mb->distance_split);
  {
    BrotliFree((m), (mb->literal_context_map));
    mb->literal_context_map = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (mb->distance_context_map));
    mb->distance_context_map = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (mb->literal_histograms));
    mb->literal_histograms = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (mb->command_histograms));
    mb->command_histograms = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (mb->distance_histograms));
    mb->distance_histograms = ((void *)0);
  }
  ;
}

c_proto void C2L_HIDDEN BrotliBuildMetaBlock(MemoryManager * m, const uint8_t * ringbuffer, const size_t pos, const size_t mask, const Base64Region * base64_regions, size_t num_base64_regions, BrotliEncoderParams * params, uint8_t prev_byte, uint8_t prev_byte2, Command * cmds, size_t num_commands, ContextType literal_context_mode, MetaBlockSplit * mb);

c_proto void C2L_HIDDEN BrotliBuildMetaBlockGreedy(MemoryManager * m, const uint8_t * ringbuffer, size_t pos, size_t mask, const Base64Region * base64_regions, size_t num_base64_regions, uint8_t prev_byte, uint8_t prev_byte2, ContextLut literal_context_lut, size_t num_contexts, const uint32_t * static_context_map, const Command * commands, size_t n_commands, MetaBlockSplit * mb);

c_proto void C2L_HIDDEN BrotliOptimizeHistograms(uint32_t num_distance_codes, MetaBlockSplit * mb);

c_proto void C2L_HIDDEN BrotliInitDistanceParams(BrotliDistanceParams * params, uint32_t npostfix, uint32_t ndirect, int large_window);

c_proto void C2L_HIDDEN BrotliStoreMetaBlock(MemoryManager * m, const uint8_t * input, size_t start_pos, size_t length, size_t mask, uint8_t prev_byte, uint8_t prev_byte2, int is_last, const BrotliEncoderParams * params, ContextType literal_context_mode, const Command * commands, size_t n_commands, const MetaBlockSplit * mb, size_t * storage_ix, uint8_t * storage);

c_proto void C2L_HIDDEN BrotliStoreMetaBlockTrivial(MemoryManager * m, const uint8_t * input, size_t start_pos, size_t length, size_t mask, int is_last, const BrotliEncoderParams * params, const Command * commands, size_t n_commands, size_t * storage_ix, uint8_t * storage);

c_proto void C2L_HIDDEN BrotliStoreMetaBlockFast(MemoryManager * m, const uint8_t * input, size_t start_pos, size_t length, size_t mask, int is_last, const BrotliEncoderParams * params, const Command * commands, size_t n_commands, size_t * storage_ix, uint8_t * storage);

c_proto void C2L_HIDDEN BrotliStoreUncompressedMetaBlock(int is_final_block, const uint8_t * input, size_t position, size_t mask, size_t len, size_t * storage_ix, uint8_t * storage);

c_global static const size_t kCompressFragmentTwoPassBlockSize = 1 << 17;

c_struct BrotliTwoPassArena {
  uint32_t lit_histo[256];
  uint8_t lit_depth[256];
  uint16_t lit_bits[256];
  uint32_t cmd_histo[128];
  uint8_t cmd_depth[128];
  uint16_t cmd_bits[128];
  HuffmanTree tmp_tree[513];
  uint8_t tmp_depth[704];
  uint16_t tmp_bits[64];
};

c_typedef struct BrotliTwoPassArena BrotliTwoPassArena;

c_proto void C2L_HIDDEN BrotliCompressFragmentTwoPass(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t table_size, size_t * storage_ix, uint8_t * storage);

c_struct BrotliOnePassArena {
  uint8_t lit_depth[256];
  uint16_t lit_bits[256];
  uint8_t cmd_depth[128];
  uint16_t cmd_bits[128];
  uint32_t cmd_histo[128];
  uint8_t cmd_code[512];
  size_t cmd_code_numbits;
  HuffmanTree tree[513];
  uint32_t histogram[256];
  uint8_t tmp_depth[704];
  uint16_t tmp_bits[64];
};

c_typedef struct BrotliOnePassArena BrotliOnePassArena;

c_proto void C2L_HIDDEN BrotliCompressFragmentFast(BrotliOnePassArena * s, const uint8_t * input, size_t input_size, int is_last, int * table, size_t table_size, size_t * storage_ix, uint8_t * storage);

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const uint16_t kStaticDictionaryHashWords[32768];
c_pp "#pragma GCC visibility pop"

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const uint8_t kStaticDictionaryHashLengths[32768];
c_pp "#pragma GCC visibility pop"

c_struct RingBuffer {
  const uint32_t size_;
  const uint32_t mask_;
  const uint32_t tail_size_;
  const uint32_t total_size_;
  uint32_t cur_size_;
  uint32_t pos_;
  uint8_t * data_;
  uint8_t * buffer_;
};

c_typedef struct RingBuffer RingBuffer;

c_pp "static inline void RingBufferInit(RingBuffer *) __attribute__((always_inline));"
c_fn static inline void RingBufferInit(RingBuffer * rb) {
  rb->cur_size_ = 0;
  rb->pos_ = 0;
  rb->data_ = 0;
  rb->buffer_ = 0;
}

c_pp "static inline void RingBufferSetup(const BrotliEncoderParams *, RingBuffer *) __attribute__((always_inline));"
c_fn static inline void RingBufferSetup(const BrotliEncoderParams * params, RingBuffer * rb) {
  int window_bits = ComputeRbBits(params);
  int tail_bits = params->lgblock;
  *(uint32_t *)&rb->size_ = 1U << window_bits;
  *(uint32_t *)&rb->mask_ = (1U << window_bits) - 1;
  *(uint32_t *)&rb->tail_size_ = 1U << tail_bits;
  *(uint32_t *)&rb->total_size_ = rb->size_ + rb->tail_size_;
}

c_pp "static inline void RingBufferFree(MemoryManager *, RingBuffer *) __attribute__((always_inline));"
c_fn static inline void RingBufferFree(MemoryManager * m, RingBuffer * rb) {
  {
    BrotliFree((m), (rb->data_));
    rb->data_ = ((void *)0);
  }
  ;
}

c_pp "static inline void RingBufferInitBuffer(MemoryManager *, const uint32_t, RingBuffer *) __attribute__((always_inline));"
c_fn static inline void RingBufferInitBuffer(MemoryManager * m, const uint32_t buflen, RingBuffer * rb) {
  static const size_t kSlackForEightByteHashingEverywhere = 7;
  uint8_t * new_data = ((2 + buflen + kSlackForEightByteHashingEverywhere) > 0 ? ((uint8_t *)BrotliAllocate((m), (2 + buflen + kSlackForEightByteHashingEverywhere) * (sizeof(uint8_t)))) : ((void *)0));
  size_t i;
  if ((!!0) || (!!0))
    return;
  if (rb->data_) {
    memcpy(new_data, rb->data_, 2 + rb->cur_size_ + kSlackForEightByteHashingEverywhere);
    {
      BrotliFree((m), (rb->data_));
      rb->data_ = ((void *)0);
    }
    ;
  }
  rb->data_ = new_data;
  rb->cur_size_ = buflen;
  rb->buffer_ = rb->data_ + 2;
  rb->buffer_[-2] = rb->buffer_[-1] = 0;
  for (i = 0; i < kSlackForEightByteHashingEverywhere; ++i) {
    rb->buffer_[rb->cur_size_ + i] = 0;
  }
}

c_pp "static inline void RingBufferWriteTail(const uint8_t *, size_t, RingBuffer *) __attribute__((always_inline));"
c_fn static inline void RingBufferWriteTail(const uint8_t * bytes, size_t n, RingBuffer * rb) {
  const size_t masked_pos = rb->pos_ & rb->mask_;
  if ((__builtin_expect(masked_pos < rb->tail_size_, 0))) {
    const size_t p = rb->size_ + masked_pos;
    memcpy(&rb->buffer_[p], bytes, (brotli_min_size_t((n), (rb->tail_size_ - masked_pos))));
  }
}

c_pp "static inline void RingBufferWrite(MemoryManager *, const uint8_t *, size_t, RingBuffer *) __attribute__((always_inline));"
c_fn static inline void RingBufferWrite(MemoryManager * m, const uint8_t * bytes, size_t n, RingBuffer * rb) {
  if (rb->pos_ == 0 && n < rb->tail_size_) {
    rb->pos_ = (uint32_t)n;
    RingBufferInitBuffer(m, rb->pos_, rb);
    if ((!!0))
      return;
    memcpy(rb->buffer_, bytes, n);
    return;
  }
  if (rb->cur_size_ < rb->total_size_) {
    RingBufferInitBuffer(m, rb->total_size_, rb);
    if ((!!0))
      return;
    rb->buffer_[rb->size_ - 2] = 0;
    rb->buffer_[rb->size_ - 1] = 0;
    memcpy(&rb->buffer_[rb->size_], rb->buffer_, (brotli_min_size_t((rb->pos_), (rb->tail_size_))));
  }
  {
    const size_t masked_pos = rb->pos_ & rb->mask_;
    RingBufferWriteTail(bytes, n, rb);
    if ((__builtin_expect(!!(masked_pos + n <= rb->size_), 1))) {
      memcpy(&rb->buffer_[masked_pos], bytes, n);
    } else {
      memcpy(&rb->buffer_[masked_pos], bytes, (brotli_min_size_t((n), (rb->total_size_ - masked_pos))));
      memcpy(&rb->buffer_[0], bytes + (rb->size_ - masked_pos), n - (rb->size_ - masked_pos));
    }
  }
  {
    int not_first_lap = (rb->pos_ & (1U << 31)) != 0;
    uint32_t rb_pos_mask = (1U << 31) - 1;
    rb->buffer_[-2] = rb->buffer_[rb->size_ - 2];
    rb->buffer_[-1] = rb->buffer_[rb->size_ - 1];
    rb->pos_ = (rb->pos_ & rb_pos_mask) + (uint32_t)(n & rb_pos_mask);
    if (not_first_lap) {
      rb->pos_ |= 1U << 31;
    }
  }
}

c_enum BrotliEncoderStreamState {
  BROTLI_STREAM_PROCESSING = 0,
  BROTLI_STREAM_FLUSH_REQUESTED = 1,
  BROTLI_STREAM_FINISHED = 2,
  BROTLI_STREAM_METADATA_HEAD = 3,
  BROTLI_STREAM_METADATA_BODY = 4
};

c_typedef enum BrotliEncoderStreamState BrotliEncoderStreamState;

c_enum BrotliEncoderFlintState {
  BROTLI_FLINT_NEEDS_2_BYTES = 2,
  BROTLI_FLINT_NEEDS_1_BYTE = 1,
  BROTLI_FLINT_WAITING_FOR_PROCESSING = 0,
  BROTLI_FLINT_WAITING_FOR_FLUSHING = -1,
  BROTLI_FLINT_DONE = -2
};

c_struct BrotliEncoderStateStruct {
  BrotliEncoderParams params;
  MemoryManager memory_manager_;
  uint64_t input_pos_;
  RingBuffer ringbuffer_;
  size_t cmd_alloc_size_;
  Command * commands_;
  size_t num_commands_;
  size_t num_literals_;
  size_t last_insert_len_;
  uint64_t last_flush_pos_;
  uint64_t last_processed_pos_;
  int dist_cache_[16];
  int saved_dist_cache_[4];
  uint16_t last_bytes_;
  uint8_t last_bytes_bits_;
  int8_t flint_;
  uint8_t prev_byte_;
  uint8_t prev_byte2_;
  size_t storage_size_;
  uint8_t * storage_;
  Hasher hasher_;
  int small_table_[1024];
  int * large_table_;
  size_t large_table_size_;
  BrotliOnePassArena * one_pass_arena_;
  BrotliTwoPassArena * two_pass_arena_;
  uint32_t * command_buf_;
  uint8_t * literal_buf_;
  uint64_t total_in_;
  uint8_t * next_out_;
  size_t available_out_;
  uint64_t total_out_;
  union {
    uint64_t u64[2];
    uint8_t u8[16];
  } tiny_buf_;
  uint32_t remaining_metadata_bytes_;
  BrotliEncoderStreamState stream_state_;
  int is_last_block_emitted_;
  int is_initialized_;
};

c_typedef struct BrotliEncoderStateStruct BrotliEncoderStateInternal;

c_proto int C2L_HIDDEN BrotliEncoderEnsureStaticInit(void);

c_global static const double kMinUTF8Ratio = __c_flt "0.75";

c_proto int C2L_HIDDEN BrotliIsMostlyUTF8(const uint8_t * data, const size_t pos, const size_t mask, const size_t length, const double min_fraction);

c_pp "static inline void BrotliWriteBits(size_t, uint64_t, size_t *restrict, uint8_t *restrict) __attribute__((always_inline));"
c_fn static inline void BrotliWriteBits(size_t n_bits, uint64_t bits, size_t * restrict pos, uint8_t * restrict array) {
  ;
  ;
  ;
  {
    uint8_t * p = &array[*pos >> 3];
    uint64_t v = (uint64_t)(*p);
    v |= bits << (*pos & 7);
    BrotliUnalignedWrite64(p, v);
    *pos += n_bits;
  }
}

c_pp "static inline void BrotliWriteBitsPrepareStorage(size_t, uint8_t *) __attribute__((always_inline));"
c_fn static inline void BrotliWriteBitsPrepareStorage(size_t pos, uint8_t * array) {
  ;
  ;
  array[pos >> 3] = 0;
}

c_fn static size_t InputBlockSize(BrotliEncoderStateInternal * s) {
  return (size_t)1 << s->params.lgblock;
}

c_fn static uint64_t UnprocessedInputSize(BrotliEncoderStateInternal * s) {
  return s->input_pos_ - s->last_processed_pos_;
}

c_fn static size_t RemainingInputBlockSize(BrotliEncoderStateInternal * s) {
  const uint64_t delta = UnprocessedInputSize(s);
  size_t block_size = InputBlockSize(s);
  if (delta >= block_size)
    return 0;
  return block_size - (size_t)delta;
}

c_fn int BrotliEncoderSetParameter(BrotliEncoderStateInternal * state, BrotliEncoderParameter p, uint32_t value) {
  if (state->is_initialized_)
    return 0;
  switch (p) {
  case BROTLI_PARAM_MODE:
    state->params.mode = (BrotliEncoderMode)value;
  return 1;
  case BROTLI_PARAM_QUALITY:
    state->params.quality = (int)value;
  return 1;
  case BROTLI_PARAM_LGWIN:
    state->params.lgwin = (int)value;
  return 1;
  case BROTLI_PARAM_LGBLOCK:
    state->params.lgblock = (int)value;
  return 1;
  case BROTLI_PARAM_DISABLE_LITERAL_CONTEXT_MODELING:
    if ((value != 0) && (value != 1))
      return 0;
  state->params.disable_literal_context_modeling = (!!(!!value) ? 1 : 0);
  return 1;
  case BROTLI_PARAM_SIZE_HINT:
    state->params.size_hint = value;
  return 1;
  case BROTLI_PARAM_LARGE_WINDOW:
    state->params.large_window = (!!(!!value) ? 1 : 0);
  return 1;
  case BROTLI_PARAM_NPOSTFIX:
    state->params.dist.distance_postfix_bits = value;
  return 1;
  case BROTLI_PARAM_NDIRECT:
    state->params.dist.num_direct_distance_codes = value;
  return 1;
  case BROTLI_PARAM_STREAM_OFFSET:
    if (value > (1U << 30))
      return 0;
  state->params.stream_offset = value;
  return 1;
  case BROTLI_PARAM_BASE64_MODE:
    state->params.base64_mode = (int)(value & 1);
  return 1;
  case BROTLI_PARAM_MAX_BASE64_REGIONS:
    state->params.max_base64_regions = value;
  return 1;
  case BROTLI_PARAM_MIN_BASE64_REGION_LEN:
    state->params.min_base64_region_len = value;
  return 1;
  case BROTLI_PARAM_SIMD_HASHER:
    if (value > 2)
      return 0;
  state->params.simd_hasher = (BrotliEncoderSimdHasher)value;
  return 1;
  case BROTLI_PARAM_HASHER_OPT:
    if ((value != 0) && (value != 1))
      return 0;
  state->params.hasher_opt = (!!(value) ? 1 : 0);
  return 1;
  default:
    return 0;
  }
}

c_fn static uint32_t WrapPosition(uint64_t position) {
  uint32_t result = (uint32_t)position;
  uint64_t gb = position >> 30;
  if (gb > 2) {
    result = (result & ((1U << 30) - 1)) | ((uint32_t)((gb - 1) & 1) + 1) << 30;
  }
  return result;
}

c_fn static uint8_t * GetBrotliStorage(BrotliEncoderStateInternal * s, size_t size) {
  MemoryManager * m = &s->memory_manager_;
  if (s->storage_size_ < size) {
    {
      BrotliFree((m), (s->storage_));
      s->storage_ = ((void *)0);
    }
    ;
    s->storage_ = ((size) > 0 ? ((uint8_t *)BrotliAllocate((m), (size) * (sizeof(uint8_t)))) : ((void *)0));
    if ((!!0) || (!!0))
      return ((void *)0);
    s->storage_size_ = size;
  }
  return s->storage_;
}

c_fn static size_t HashTableSize(size_t max_table_size, size_t input_size) {
  size_t htsize = 256;
  while (htsize < max_table_size && htsize < input_size) {
    htsize <<= 1;
  }
  return htsize;
}

c_fn static int * GetHashTable(BrotliEncoderStateInternal * s, int quality, size_t input_size, size_t * table_size) {
  MemoryManager * m = &s->memory_manager_;
  const size_t max_table_size = MaxHashTableSize(quality);
  size_t htsize = HashTableSize(max_table_size, input_size);
  int * table;
  ;
  if (quality == 0) {
    if ((htsize & 699050) == 0) {
      htsize <<= 1;
    }
  }
  if (htsize <= (sizeof((s->small_table_))) / (sizeof((s->small_table_[0])))) {
    table = s->small_table_;
  } else {
    if (htsize > s->large_table_size_) {
      s->large_table_size_ = htsize;
      {
        BrotliFree((m), (s->large_table_));
        s->large_table_ = ((void *)0);
      }
      ;
      s->large_table_ = ((htsize) > 0 ? ((int *)BrotliAllocate((m), (htsize) * (sizeof(int)))) : ((void *)0));
      if ((!!0) || (!!0))
        return 0;
    }
    table = s->large_table_;
  }
  *table_size = htsize;
  memset(table, 0, htsize * (sizeof((*table))));
  return table;
}

c_fn static void EncodeWindowBits(int lgwin, int large_window, uint16_t * last_bytes, uint8_t * last_bytes_bits) {
  if (large_window) {
    *last_bytes = (uint16_t)(((lgwin & 63) << 8) | 17);
    *last_bytes_bits = 14;
  } else {
    if (lgwin == 16) {
      *last_bytes = 0;
      *last_bytes_bits = 1;
    } else
      if (lgwin == 17) {
        *last_bytes = 1;
        *last_bytes_bits = 7;
      } else
        if (lgwin > 17) {
          *last_bytes = (uint16_t)(((lgwin - 17) << 1) | 1);
          *last_bytes_bits = 4;
        } else {
          *last_bytes = (uint16_t)(((lgwin - 8) << 4) | 1);
          *last_bytes_bits = 7;
        }
  }
}

c_fn static void InitCommandPrefixCodes(BrotliOnePassArena * s) {
  static const uint8_t kDefaultCommandDepths[128] = {
    0, 4, 4, 5, 6, 6, 7, 7,
    7, 7, 7, 8, 8, 8, 8, 8,
    0, 0, 0, 4, 4, 4, 4, 4,
    5, 5, 6, 6, 6, 6, 7, 7,
    7, 7, 10, 10, 10, 10, 10, 10,
    0, 4, 4, 5, 5, 5, 6, 6,
    7, 8, 8, 9, 10, 10, 10, 10,
    10, 10, 10, 10, 10, 10, 10, 10,
    5, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    6, 6, 6, 6, 6, 6, 5, 5,
    5, 5, 5, 5, 4, 4, 4, 4,
    4, 4, 4, 5, 5, 5, 5, 5,
    5, 6, 6, 7, 7, 7, 8, 10,
    12, 12, 12, 12, 12, 12, 12, 12,
    12, 12, 12, 12
  };
  static const uint16_t kDefaultCommandBits[128] = {
    0, 0, 8, 9, 3, 35, 7, 71,
    39, 103, 23, 47, 175, 111, 239, 31,
    0, 0, 0, 4, 12, 2, 10, 6,
    13, 29, 11, 43, 27, 59, 87, 55,
    15, 79, 319, 831, 191, 703, 447, 959,
    0, 14, 1, 25, 5, 21, 19, 51,
    119, 159, 95, 223, 479, 991, 63, 575,
    127, 639, 383, 895, 255, 767, 511, 1023,
    14, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    27, 59, 7, 39, 23, 55, 30, 1,
    17, 9, 25, 5, 0, 8, 4, 12,
    2, 10, 6, 21, 13, 29, 3, 19,
    11, 15, 47, 31, 95, 63, 127, 255,
    767, 2815, 1791, 3839, 511, 2559, 1535, 3583,
    1023, 3071, 2047, 4095
  };
  static const uint8_t kDefaultCommandCode[57] = {
    255, 119, 213, 191, 231, 222, 234, 158,
    81, 93, 222, 198, 112, 87, 188, 88,
    88, 88, 216, 216, 88, 213, 203, 140,
    234, 224, 195, 135, 31, 131, 193, 96,
    28, 103, 178, 170, 6, 131, 193, 96,
    48, 24, 204, 161, 206, 136, 84, 148,
    70, 225, 176, 208, 78, 178, 247, 4,
    0
  };
  static const size_t kDefaultCommandCodeNumBits = 448;
  memcpy(s->cmd_depth, kDefaultCommandDepths, (sizeof((kDefaultCommandDepths))));
  ;
  memcpy(s->cmd_bits, kDefaultCommandBits, (sizeof((kDefaultCommandBits))));
  ;
  memcpy(s->cmd_code, kDefaultCommandCode, (sizeof((kDefaultCommandCode))));
  ;
  s->cmd_code_numbits = kDefaultCommandCodeNumBits;
}

c_fn static double EstimateEntropy(const uint32_t * population, size_t size) {
  size_t total = 0;
  double result = 0;
  size_t i;
  for (i = 0; i < size; ++i) {
    uint32_t p = population[i];
    total += p;
    result += (double)p * FastLog2(p);
  }
  result = (double)total * FastLog2(total) - result;
  return result;
}

c_fn static void ChooseContextMap(int quality, uint32_t * bigram_histo, size_t * num_literal_contexts, const uint32_t * * literal_context_map) {
  static const uint32_t kStaticContextMapContinuation[64] = {
    1, 1, 2, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  };
  static const uint32_t kStaticContextMapSimpleUTF8[64] = {
    0, 0, 1, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0
  };
  uint32_t monogram_histo[3] = { 0 };
  uint32_t two_prefix_histo[6] = { 0 };
  size_t total;
  size_t i;
  double entropy[4];
  for (i = 0; i < 9; ++i) {
    monogram_histo[i % 3] += bigram_histo[i];
    two_prefix_histo[i % 6] += bigram_histo[i];
  }
  entropy[1] = EstimateEntropy(monogram_histo, 3);
  entropy[2] = (EstimateEntropy(two_prefix_histo, 3) + EstimateEntropy(two_prefix_histo + 3, 3));
  entropy[3] = 0;
  for (i = 0; i < 3; ++i) {
    entropy[3] += EstimateEntropy(bigram_histo + 3 * i, 3);
  }
  total = monogram_histo[0] + monogram_histo[1] + monogram_histo[2];
  ;
  entropy[0] = __c_flt "1.0" / (double)total;
  entropy[1] *= entropy[0];
  entropy[2] *= entropy[0];
  entropy[3] *= entropy[0];
  if (quality < 7) {
    entropy[3] = entropy[1] * 10;
  }
  if (entropy[1] - entropy[2] < __c_flt "0.20000000000000001" && entropy[1] - entropy[3] < __c_flt "0.20000000000000001") {
    *num_literal_contexts = 1;
  } else
    if (entropy[2] - entropy[3] < __c_flt "0.02") {
      *num_literal_contexts = 2;
      *literal_context_map = kStaticContextMapSimpleUTF8;
    } else {
      *num_literal_contexts = 3;
      *literal_context_map = kStaticContextMapContinuation;
    }
}

c_fn static int ShouldUseComplexStaticContextMap(const uint8_t * input, size_t start_pos, size_t length, size_t mask, int quality, size_t size_hint, size_t * num_literal_contexts, const uint32_t * * literal_context_map, uint32_t * arena) {
  static const uint32_t kStaticContextMapComplexUTF8[64] = {
    11, 11, 12, 12, 0, 0, 0, 0,
    1, 1, 9, 9, 2, 2, 2, 2,
    1, 1, 1, 1, 8, 3, 3, 3,
    1, 1, 1, 1, 2, 2, 2, 2,
    8, 4, 4, 4, 8, 7, 4, 4,
    8, 0, 0, 0, 3, 3, 3, 3,
    5, 5, 10, 5, 5, 5, 10, 5,
    6, 6, 6, 6, 6, 6, 6, 6
  };
  (void)(quality);
  if (size_hint < (1 << 20)) {
    return 0;
  } else {
    const size_t end_pos = start_pos + length;
    uint32_t *const restrict combined_histo = arena;
    uint32_t *const restrict context_histo = arena + 32;
    uint32_t total = 0;
    double entropy[3];
    size_t i;
    ContextLut utf8_lut = (&_kBrotliContextLookupTable[(CONTEXT_UTF8) << 9]);
    memset(arena, 0, (sizeof((arena[0]))) * 32 * (13 + 1));
    for (; start_pos + 64 <= end_pos; start_pos += 4096) {
      const size_t stride_end_pos = start_pos + 64;
      uint8_t prev2 = input[start_pos & mask];
      uint8_t prev1 = input[(start_pos + 1) & mask];
      size_t pos;
      for (pos = start_pos + 2; pos < stride_end_pos; ++pos) {
        const uint8_t literal = input[pos & mask];
        const uint8_t context = (uint8_t)kStaticContextMapComplexUTF8[((utf8_lut)[prev1] | ((utf8_lut) + 256)[prev2])];
        ++total;
        ++combined_histo[literal >> 3];
        ++context_histo[(context << 5) + (literal >> 3)];
        prev2 = prev1;
        prev1 = literal;
      }
    }
    entropy[1] = EstimateEntropy(combined_histo, 32);
    entropy[2] = 0;
    for (i = 0; i < 13; ++i) {
      entropy[2] += EstimateEntropy(context_histo + (i << 5), 32);
    }
    entropy[0] = __c_flt "1.0" / (double)total;
    entropy[1] *= entropy[0];
    entropy[2] *= entropy[0];
    if (entropy[2] > __c_flt "3.0" || entropy[1] - entropy[2] < __c_flt "0.20000000000000001") {
      return 0;
    } else {
      *num_literal_contexts = 13;
      *literal_context_map = kStaticContextMapComplexUTF8;
      return 1;
    }
  }
}

c_fn static void DecideOverLiteralContextModeling(const uint8_t * input, size_t start_pos, size_t length, size_t mask, int quality, size_t size_hint, size_t * num_literal_contexts, const uint32_t * * literal_context_map, uint32_t * arena) {
  if (quality < 5 || length < 64) {
    return;
  } else
    if (ShouldUseComplexStaticContextMap(input, start_pos, length, mask, quality, size_hint, num_literal_contexts, literal_context_map, arena)) {
    } else {
      const size_t end_pos = start_pos + length;
      uint32_t *const restrict bigram_prefix_histo = arena;
      memset(bigram_prefix_histo, 0, (sizeof((arena[0]))) * 9);
      for (; start_pos + 64 <= end_pos; start_pos += 4096) {
        static const int lut[4] = { 0, 0, 1, 2 };
        const size_t stride_end_pos = start_pos + 64;
        int prev = lut[input[start_pos & mask] >> 6] * 3;
        size_t pos;
        for (pos = start_pos + 1; pos < stride_end_pos; ++pos) {
          const uint8_t literal = input[pos & mask];
          ++bigram_prefix_histo[prev + lut[literal >> 6]];
          prev = lut[literal >> 6] * 3;
        }
      }
      ChooseContextMap(quality, &bigram_prefix_histo[0], num_literal_contexts, literal_context_map);
    }
}

c_fn static int ShouldCompress(const uint8_t * data, const size_t mask, const uint64_t last_flush_pos, const size_t bytes, const size_t num_literals, const size_t num_commands) {
  if (bytes <= 2)
    return 0;
  if (num_commands < (bytes >> 8) + 2) {
    if ((double)num_literals > __c_flt "0.98999999999999999" * (double)bytes) {
      uint32_t literal_histo[256] = { 0 };
      static const uint32_t kSampleRate = 13;
      static const double kInvSampleRate = __c_flt "1.0" / __c_flt "13.0";
      static const double kMinEntropy = __c_flt "7.9199999999999999";
      const double bit_cost_threshold = (double)bytes * kMinEntropy * kInvSampleRate;
      size_t t = (bytes + kSampleRate - 1) / kSampleRate;
      uint32_t pos = (uint32_t)last_flush_pos;
      size_t i;
      for (i = 0; i < t; i++) {
        ++literal_histo[data[pos & mask]];
        pos += kSampleRate;
      }
      if (BrotliBitsEntropy(literal_histo, 256) > bit_cost_threshold) {
        return 0;
      }
    }
  }
  return 1;
}

c_fn static ContextType ChooseContextMode(const BrotliEncoderParams * params, const uint8_t * data, const size_t pos, const size_t mask, const size_t length) {
  if (params->quality >= 10 && !BrotliIsMostlyUTF8(data, pos, mask, length, kMinUTF8Ratio)) {
    return CONTEXT_SIGNED;
  }
  return CONTEXT_UTF8;
}

c_fn static void WriteMetaBlockInternal(MemoryManager * m, const uint8_t * data, const size_t mask, const uint64_t last_flush_pos, const size_t bytes, const int is_last, const Base64Region * base64_regions, size_t num_base64_regions, ContextType literal_context_mode, const BrotliEncoderParams * params, const uint8_t prev_byte, const uint8_t prev_byte2, const size_t num_literals, const size_t num_commands, Command * commands, const int * saved_dist_cache, int * dist_cache, size_t * storage_ix, uint8_t * storage) {
  const uint32_t wrapped_last_flush_pos = WrapPosition(last_flush_pos);
  uint16_t last_bytes;
  uint8_t last_bytes_bits;
  ContextLut literal_context_lut = (&_kBrotliContextLookupTable[(literal_context_mode) << 9]);
  BrotliEncoderParams block_params = *params;
  if (bytes == 0) {
    BrotliWriteBits(2, 3, storage_ix, storage);
    *storage_ix = (*storage_ix + 7U) & ~7U;
    return;
  }
  if (!ShouldCompress(data, mask, last_flush_pos, bytes, num_literals, num_commands)) {
    memcpy(dist_cache, saved_dist_cache, 4 * (sizeof((dist_cache[0]))));
    BrotliStoreUncompressedMetaBlock(is_last, data, wrapped_last_flush_pos, mask, bytes, storage_ix, storage);
    return;
  }
  ;
  last_bytes = (uint16_t)((storage[1] << 8) | storage[0]);
  last_bytes_bits = (uint8_t)(*storage_ix);
  if (params->quality <= 2) {
    BrotliStoreMetaBlockFast(m, data, wrapped_last_flush_pos, bytes, mask, is_last, params, commands, num_commands, storage_ix, storage);
    if ((!!0))
      return;
  } else
    if (params->quality < 4) {
      BrotliStoreMetaBlockTrivial(m, data, wrapped_last_flush_pos, bytes, mask, is_last, params, commands, num_commands, storage_ix, storage);
      if ((!!0))
        return;
    } else {
      MetaBlockSplit mb;
      InitMetaBlockSplit(&mb);
      if (params->quality < 10) {
        size_t num_literal_contexts = 1;
        const uint32_t * literal_context_map = ((void *)0);
        if (!params->disable_literal_context_modeling) {
          uint32_t * arena = ((32 * (13 + 1)) > 0 ? ((uint32_t *)BrotliAllocate((m), (32 * (13 + 1)) * (sizeof(uint32_t)))) : ((void *)0));
          if ((!!0) || (!!0))
            return;
          DecideOverLiteralContextModeling(data, wrapped_last_flush_pos, bytes, mask, params->quality, params->size_hint, &num_literal_contexts, &literal_context_map, arena);
          {
            BrotliFree((m), (arena));
            arena = ((void *)0);
          }
          ;
        }
        BrotliBuildMetaBlockGreedy(m, data, wrapped_last_flush_pos, mask, base64_regions, num_base64_regions, prev_byte, prev_byte2, literal_context_lut, num_literal_contexts, literal_context_map, commands, num_commands, &mb);
        if ((!!0))
          return;
      } else {
        BrotliBuildMetaBlock(m, data, wrapped_last_flush_pos, mask, base64_regions, num_base64_regions, &block_params, prev_byte, prev_byte2, commands, num_commands, literal_context_mode, &mb);
        if ((!!0))
          return;
      }
      if (params->quality >= 4) {
        BrotliOptimizeHistograms(block_params.dist.alphabet_size_limit, &mb);
      }
      BrotliStoreMetaBlock(m, data, wrapped_last_flush_pos, bytes, mask, prev_byte, prev_byte2, is_last, &block_params, literal_context_mode, commands, num_commands, &mb, storage_ix, storage);
      if ((!!0))
        return;
      DestroyMetaBlockSplit(m, &mb);
    }
  if (bytes + 4 < (*storage_ix >> 3)) {
    memcpy(dist_cache, saved_dist_cache, 4 * (sizeof((dist_cache[0]))));
    storage[0] = (uint8_t)last_bytes;
    storage[1] = (uint8_t)(last_bytes >> 8);
    *storage_ix = last_bytes_bits;
    BrotliStoreUncompressedMetaBlock(is_last, data, wrapped_last_flush_pos, mask, bytes, storage_ix, storage);
  }
}

c_fn static void ChooseDistanceParams(BrotliEncoderParams * params) {
  uint32_t distance_postfix_bits = 0;
  uint32_t num_direct_distance_codes = 0;
  if (params->quality >= 4) {
    uint32_t ndirect_msb;
    if (params->mode == BROTLI_MODE_FONT) {
      distance_postfix_bits = 1;
      num_direct_distance_codes = 12;
    } else {
      distance_postfix_bits = params->dist.distance_postfix_bits;
      num_direct_distance_codes = params->dist.num_direct_distance_codes;
    }
    if (distance_postfix_bits > 3 || num_direct_distance_codes > 120) {
      distance_postfix_bits = 0;
      num_direct_distance_codes = 0;
    } else {
      ndirect_msb = (num_direct_distance_codes >> distance_postfix_bits) & 15;
      if ((ndirect_msb << distance_postfix_bits) != num_direct_distance_codes) {
        distance_postfix_bits = 0;
        num_direct_distance_codes = 0;
      }
    }
  }
  BrotliInitDistanceParams(&params->dist, distance_postfix_bits, num_direct_distance_codes, params->large_window);
}

c_fn static int EnsureInitialized(BrotliEncoderStateInternal * s) {
  MemoryManager * m = &s->memory_manager_;
  if ((!!0))
    return 0;
  if (s->is_initialized_)
    return 1;
  s->last_bytes_bits_ = 0;
  s->last_bytes_ = 0;
  s->flint_ = BROTLI_FLINT_DONE;
  s->remaining_metadata_bytes_ = (~((uint32_t)0));
  SanitizeParams(&s->params);
  s->params.lgblock = ComputeLgBlock(&s->params);
  ChooseDistanceParams(&s->params);
  if (s->params.stream_offset != 0) {
    s->flint_ = BROTLI_FLINT_NEEDS_2_BYTES;
    s->dist_cache_[0] = -16;
    s->dist_cache_[1] = -16;
    s->dist_cache_[2] = -16;
    s->dist_cache_[3] = -16;
    memcpy(s->saved_dist_cache_, s->dist_cache_, (sizeof((s->saved_dist_cache_))));
  }
  RingBufferSetup(&s->params, &s->ringbuffer_);
  {
    int lgwin = s->params.lgwin;
    if (s->params.quality == 0 || s->params.quality == 1) {
      lgwin = (brotli_max_int((lgwin), (18)));
    }
    if (s->params.stream_offset == 0) {
      EncodeWindowBits(lgwin, s->params.large_window, &s->last_bytes_, &s->last_bytes_bits_);
    } else {
      s->params.stream_offset = (brotli_min_size_t((s->params.stream_offset), ((((size_t)1 << (lgwin)) - 16))));
    }
  }
  if (s->params.quality == 0) {
    s->one_pass_arena_ = ((1) > 0 ? ((BrotliOnePassArena *)BrotliAllocate((m), (1) * (sizeof(BrotliOnePassArena)))) : ((void *)0));
    if ((!!0))
      return 0;
    InitCommandPrefixCodes(s->one_pass_arena_);
  } else
    if (s->params.quality == 1) {
      s->two_pass_arena_ = ((1) > 0 ? ((BrotliTwoPassArena *)BrotliAllocate((m), (1) * (sizeof(BrotliTwoPassArena)))) : ((void *)0));
      if ((!!0))
        return 0;
    }
  s->is_initialized_ = 1;
  return 1;
}

c_fn static void BrotliEncoderInitParams(BrotliEncoderParams * params) {
  params->mode = BROTLI_MODE_GENERIC;
  params->large_window = 0;
  params->quality = 11;
  params->lgwin = 22;
  params->lgblock = 0;
  params->stream_offset = 0;
  params->size_hint = 0;
  params->disable_literal_context_modeling = 0;
  BrotliInitSharedEncoderDictionary(&params->dictionary);
  params->base64_mode = (int)BROTLI_BASE64_MODE_DISABLED;
  params->max_base64_regions = 16;
  params->min_base64_region_len = 2048;
  params->simd_hasher = BROTLI_SIMD_HASHER_DEFAULT;
  params->hasher_opt = 0;
  params->dist.distance_postfix_bits = 0;
  params->dist.num_direct_distance_codes = 0;
  params->dist.alphabet_size_max = (16 + (0) + ((24U) << ((0) + 1)));
  params->dist.alphabet_size_limit = params->dist.alphabet_size_max;
  params->dist.max_distance = 67108860;
}

c_fn static void BrotliEncoderCleanupParams(MemoryManager * m, BrotliEncoderParams * params) {
  BrotliCleanupSharedEncoderDictionary(m, &params->dictionary);
}

c_fn static void BrotliEncoderInitState(BrotliEncoderStateInternal * s) {
  (void)(s);
  ;
  BrotliEncoderInitParams(&s->params);
  s->input_pos_ = 0;
  s->num_commands_ = 0;
  s->num_literals_ = 0;
  s->last_insert_len_ = 0;
  s->last_flush_pos_ = 0;
  s->last_processed_pos_ = 0;
  s->prev_byte_ = 0;
  s->prev_byte2_ = 0;
  s->storage_size_ = 0;
  s->storage_ = 0;
  HasherInit(&s->hasher_);
  s->large_table_ = ((void *)0);
  s->large_table_size_ = 0;
  s->one_pass_arena_ = ((void *)0);
  s->two_pass_arena_ = ((void *)0);
  s->command_buf_ = ((void *)0);
  s->literal_buf_ = ((void *)0);
  s->total_in_ = 0;
  s->next_out_ = ((void *)0);
  s->available_out_ = 0;
  s->total_out_ = 0;
  s->stream_state_ = BROTLI_STREAM_PROCESSING;
  s->is_last_block_emitted_ = 0;
  s->is_initialized_ = 0;
  RingBufferInit(&s->ringbuffer_);
  s->commands_ = 0;
  s->cmd_alloc_size_ = 0;
  s->dist_cache_[0] = 4;
  s->dist_cache_[1] = 11;
  s->dist_cache_[2] = 15;
  s->dist_cache_[3] = 16;
  memcpy(s->saved_dist_cache_, s->dist_cache_, (sizeof((s->saved_dist_cache_))));
  s->hasher_.common.num_base64_regions = 0;
}

c_fn BrotliEncoderState * BrotliEncoderCreateInstance(brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque) {
  BrotliEncoderStateInternal * state;
  int healthy = BrotliEncoderEnsureStaticInit();
  if (!healthy) {
    return 0;
  }
  state = (BrotliEncoderStateInternal *)BrotliBootstrapAlloc((sizeof(BrotliEncoderStateInternal)), alloc_func, free_func, opaque);
  if (state == ((void *)0)) {
    return 0;
  }
  BrotliInitMemoryManager(&state->memory_manager_, alloc_func, free_func, opaque);
  BrotliEncoderInitState(state);
  return state;
}

c_fn static void BrotliEncoderCleanupState(BrotliEncoderStateInternal * s) {
  MemoryManager * m = &s->memory_manager_;
  (void)(s);
  ;
  if ((!!0)) {
    BrotliWipeOutMemoryManager(m);
    return;
  }
  {
    BrotliFree((m), (s->storage_));
    s->storage_ = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (s->commands_));
    s->commands_ = ((void *)0);
  }
  ;
  RingBufferFree(m, &s->ringbuffer_);
  DestroyHasher(m, &s->hasher_);
  {
    BrotliFree((m), (s->large_table_));
    s->large_table_ = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (s->one_pass_arena_));
    s->one_pass_arena_ = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (s->two_pass_arena_));
    s->two_pass_arena_ = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (s->command_buf_));
    s->command_buf_ = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (s->literal_buf_));
    s->literal_buf_ = ((void *)0);
  }
  ;
  BrotliEncoderCleanupParams(m, &s->params);
}

c_fn void BrotliEncoderDestroyInstance(BrotliEncoderStateInternal * state) {
  if (!state) {
    return;
  } else {
    BrotliEncoderCleanupState(state);
    BrotliBootstrapFree(state, &state->memory_manager_);
  }
}

c_fn static void CopyInputToRingBuffer(BrotliEncoderStateInternal * s, const size_t input_size, const uint8_t * input_buffer) {
  RingBuffer * ringbuffer_ = &s->ringbuffer_;
  MemoryManager * m = &s->memory_manager_;
  RingBufferWrite(m, input_buffer, input_size, ringbuffer_);
  if ((!!0))
    return;
  s->input_pos_ += input_size;
  if (ringbuffer_->pos_ <= ringbuffer_->mask_) {
    memset(ringbuffer_->buffer_ + ringbuffer_->pos_, 0, 7);
  }
}

c_fn static int UpdateLastProcessedPos(BrotliEncoderStateInternal * s) {
  uint32_t wrapped_last_processed_pos = WrapPosition(s->last_processed_pos_);
  uint32_t wrapped_input_pos = WrapPosition(s->input_pos_);
  s->last_processed_pos_ = s->input_pos_;
  return (!!(wrapped_input_pos < wrapped_last_processed_pos) ? 1 : 0);
}

c_fn static void ExtendLastCommand(BrotliEncoderStateInternal * s, uint32_t * bytes, uint32_t * wrapped_last_processed_pos) {
  Command * last_command = &s->commands_[s->num_commands_ - 1];
  const uint8_t * data = s->ringbuffer_.buffer_;
  const uint32_t mask = s->ringbuffer_.mask_;
  uint64_t max_backward_distance = (((uint64_t)1) << s->params.lgwin) - 16;
  uint64_t last_copy_len = last_command->copy_len_ & 33554431;
  uint64_t last_processed_pos = s->last_processed_pos_ - last_copy_len;
  uint64_t max_distance = last_processed_pos < max_backward_distance ? last_processed_pos : max_backward_distance;
  uint64_t cmd_dist = (uint64_t)s->dist_cache_[0];
  uint32_t distance_code = CommandRestoreDistanceCode(last_command, &s->params.dist);
  const CompoundDictionary * dict = &s->params.dictionary.compound;
  size_t compound_dictionary_size = dict->total_size;
  if (distance_code < 16 || distance_code - (16 - 1) == cmd_dist) {
    if (cmd_dist <= max_distance) {
      while (*bytes != 0 && data[*wrapped_last_processed_pos & mask] == data[(*wrapped_last_processed_pos - cmd_dist) & mask]) {
        last_command->copy_len_++;
        (*bytes).-;
        (*wrapped_last_processed_pos)++;
      }
    } else {
      if ((cmd_dist - max_distance - 1) < compound_dictionary_size && last_copy_len < cmd_dist - max_distance) {
        size_t address = compound_dictionary_size - (size_t)(cmd_dist - max_distance) + (size_t)last_copy_len;
        size_t br_index = 0;
        size_t br_offset;
        const uint8_t * chunk;
        size_t chunk_length;
        while (address >= dict->chunk_offsets[br_index + 1])
          br_index++;
        br_offset = address - dict->chunk_offsets[br_index];
        chunk = dict->chunk_source[br_index];
        chunk_length = dict->chunk_offsets[br_index + 1] - dict->chunk_offsets[br_index];
        while (*bytes != 0 && data[*wrapped_last_processed_pos & mask] == chunk[br_offset]) {
          last_command->copy_len_++;
          (*bytes).-;
          (*wrapped_last_processed_pos)++;
          if (++br_offset == chunk_length) {
            br_index++;
            br_offset = 0;
            if (br_index != dict->num_chunks) {
              chunk = dict->chunk_source[br_index];
              chunk_length = dict->chunk_offsets[br_index + 1] - dict->chunk_offsets[br_index];
            } else {
              break;
            }
          }
        }
      }
    }
    GetLengthCode(last_command->insert_len_, (size_t)((int)(last_command->copy_len_ & 33554431) + (int)(last_command->copy_len_ >> 25)), (!!((last_command->dist_prefix_ & 1023) == 0) ? 1 : 0), &last_command->cmd_prefix_);
  }
}

c_fn static int EncodeData(BrotliEncoderStateInternal * s, const int is_last, const int force_flush, size_t * out_size, uint8_t * * output) {
  const uint64_t delta = UnprocessedInputSize(s);
  uint32_t bytes = (uint32_t)delta;
  uint32_t wrapped_last_processed_pos = WrapPosition(s->last_processed_pos_);
  uint8_t * data;
  uint32_t mask;
  MemoryManager * m = &s->memory_manager_;
  ContextType literal_context_mode;
  ContextLut literal_context_lut;
  int fast_compress = s->params.quality == 0 || s->params.quality == 1;
  data = s->ringbuffer_.buffer_;
  mask = s->ringbuffer_.mask_;
  if (delta == 0) {
    if (!data) {
      if (is_last) {
        ;
        s->last_bytes_ |= (uint16_t)(3U << s->last_bytes_bits_);
        s->last_bytes_bits_ = (uint8_t)(s->last_bytes_bits_ + 2U);
        s->tiny_buf_.u8[0] = (uint8_t)s->last_bytes_;
        s->tiny_buf_.u8[1] = (uint8_t)(s->last_bytes_ >> 8);
        *output = s->tiny_buf_.u8;
        *out_size = (s->last_bytes_bits_ + 7U) >> 3U;
        return 1;
      } else {
        *out_size = 0;
        return 1;
      }
    } else {
      if (!is_last && (!force_flush || fast_compress)) {
        *out_size = 0;
        return 1;
      }
    }
  }
  ;
  if (s->params.quality > s->params.dictionary.max_quality)
    return 0;
  if (s->is_last_block_emitted_)
    return 0;
  if (is_last)
    s->is_last_block_emitted_ = 1;
  if (delta > InputBlockSize(s)) {
    return 0;
  }
  if (s->params.quality == 1 && !s->command_buf_) {
    s->command_buf_ = ((kCompressFragmentTwoPassBlockSize) > 0 ? ((uint32_t *)BrotliAllocate((m), (kCompressFragmentTwoPassBlockSize) * (sizeof(uint32_t)))) : ((void *)0));
    s->literal_buf_ = ((kCompressFragmentTwoPassBlockSize) > 0 ? ((uint8_t *)BrotliAllocate((m), (kCompressFragmentTwoPassBlockSize) * (sizeof(uint8_t)))) : ((void *)0));
    if ((!!0) || (!!0) || (!!0)) {
      return 0;
    }
  }
  if (fast_compress) {
    uint8_t * storage;
    size_t storage_ix = s->last_bytes_bits_;
    size_t table_size;
    int * table;
    storage = GetBrotliStorage(s, 2 * bytes + 503);
    if ((!!0))
      return 0;
    storage[0] = (uint8_t)s->last_bytes_;
    storage[1] = (uint8_t)(s->last_bytes_ >> 8);
    table = GetHashTable(s, s->params.quality, bytes, &table_size);
    if ((!!0))
      return 0;
    if (s->params.quality == 0) {
      BrotliCompressFragmentFast(s->one_pass_arena_, &data[wrapped_last_processed_pos & mask], bytes, is_last, table, table_size, &storage_ix, storage);
      if ((!!0))
        return 0;
    } else {
      BrotliCompressFragmentTwoPass(s->two_pass_arena_, &data[wrapped_last_processed_pos & mask], bytes, is_last, s->command_buf_, s->literal_buf_, table, table_size, &storage_ix, storage);
      if ((!!0))
        return 0;
    }
    s->last_bytes_ = (uint16_t)(storage[storage_ix >> 3]);
    s->last_bytes_bits_ = storage_ix & 7U;
    UpdateLastProcessedPos(s);
    *output = &storage[0];
    *out_size = storage_ix >> 3;
    return 1;
  }
  {
    size_t newsize = s->num_commands_ + bytes / 2 + 1;
    if (newsize > s->cmd_alloc_size_) {
      Command * new_commands;
      newsize += (bytes / 4) + 16;
      s->cmd_alloc_size_ = newsize;
      new_commands = ((newsize) > 0 ? ((Command *)BrotliAllocate((m), (newsize) * (sizeof(Command)))) : ((void *)0));
      if ((!!0) || (!!0))
        return 0;
      if (s->commands_) {
        memcpy(new_commands, s->commands_, (sizeof(Command)) * s->num_commands_);
        {
          BrotliFree((m), (s->commands_));
          s->commands_ = ((void *)0);
        }
        ;
      }
      s->commands_ = new_commands;
    }
  }
  InitOrStitchToPreviousBlock(m, &s->hasher_, data, mask, &s->params, wrapped_last_processed_pos, bytes, is_last);
  literal_context_mode = ChooseContextMode(&s->params, data, WrapPosition(s->last_flush_pos_), mask, (size_t)(s->input_pos_ - s->last_flush_pos_));
  literal_context_lut = (&_kBrotliContextLookupTable[(literal_context_mode) << 9]);
  if ((!!0))
    return 0;
  if (s->num_commands_ && s->last_insert_len_ == 0) {
    ExtendLastCommand(s, &bytes, &wrapped_last_processed_pos);
  }
  if (s->params.quality == 10) {
    ;
    BrotliCreateZopfliBackwardReferences(m, bytes, wrapped_last_processed_pos, data, mask, literal_context_lut, &s->params, &s->hasher_, s->dist_cache_, &s->last_insert_len_, &s->commands_[s->num_commands_], &s->num_commands_, &s->num_literals_);
    if ((!!0))
      return 0;
  } else
    if (s->params.quality == 11) {
      ;
      BrotliCreateHqZopfliBackwardReferences(m, bytes, wrapped_last_processed_pos, data, mask, literal_context_lut, &s->params, &s->hasher_, s->dist_cache_, &s->last_insert_len_, &s->commands_[s->num_commands_], &s->num_commands_, &s->num_literals_);
      if ((!!0))
        return 0;
    } else {
      BrotliCreateBackwardReferences(bytes, wrapped_last_processed_pos, data, mask, literal_context_lut, &s->params, &s->hasher_, s->dist_cache_, &s->last_insert_len_, &s->commands_[s->num_commands_], &s->num_commands_, &s->num_literals_);
    }
  {
    const size_t max_length = MaxMetablockSize(&s->params);
    const size_t max_literals = max_length / 8;
    const size_t max_commands = max_length / 8;
    const size_t processed_bytes = (size_t)(s->input_pos_ - s->last_flush_pos_);
    const int next_input_fits_metablock = (!!(processed_bytes + InputBlockSize(s) <= max_length) ? 1 : 0);
    const int should_flush = (!!(s->params.quality < 4 && s->num_literals_ + s->num_commands_ >= 12287) ? 1 : 0);
    if (!is_last && !force_flush && !should_flush && next_input_fits_metablock && s->num_literals_ < max_literals && s->num_commands_ < max_commands) {
      if (UpdateLastProcessedPos(s)) {
        HasherReset(&s->hasher_);
      }
      *out_size = 0;
      return 1;
    }
  }
  if (s->last_insert_len_ > 0) {
    InitInsertCommand(&s->commands_[s->num_commands_++], s->last_insert_len_);
    s->num_literals_ += s->last_insert_len_;
    s->last_insert_len_ = 0;
  }
  if (!is_last && s->input_pos_ == s->last_flush_pos_) {
    *out_size = 0;
    return 1;
  }
  ;
  ;
  ;
  {
    const uint32_t metablock_size = (uint32_t)(s->input_pos_ - s->last_flush_pos_);
    uint8_t * storage = GetBrotliStorage(s, 2 * metablock_size + 503);
    size_t storage_ix = s->last_bytes_bits_;
    if ((!!0))
      return 0;
    storage[0] = (uint8_t)s->last_bytes_;
    storage[1] = (uint8_t)(s->last_bytes_ >> 8);
    WriteMetaBlockInternal(m, data, mask, s->last_flush_pos_, metablock_size, is_last, s->hasher_.common.base64_regions, s->hasher_.common.num_base64_regions, literal_context_mode, &s->params, s->prev_byte_, s->prev_byte2_, s->num_literals_, s->num_commands_, s->commands_, s->saved_dist_cache_, s->dist_cache_, &storage_ix, storage);
    if ((!!0))
      return 0;
    s->hasher_.common.num_base64_regions = 0;
    s->last_bytes_ = (uint16_t)(storage[storage_ix >> 3]);
    s->last_bytes_bits_ = storage_ix & 7U;
    s->last_flush_pos_ = s->input_pos_;
    if (UpdateLastProcessedPos(s)) {
      HasherReset(&s->hasher_);
    }
    if (s->last_flush_pos_ > 0) {
      s->prev_byte_ = data[((uint32_t)s->last_flush_pos_ - 1) & mask];
    }
    if (s->last_flush_pos_ > 1) {
      s->prev_byte2_ = data[(uint32_t)(s->last_flush_pos_ - 2) & mask];
    }
    s->num_commands_ = 0;
    s->num_literals_ = 0;
    memcpy(s->saved_dist_cache_, s->dist_cache_, (sizeof((s->saved_dist_cache_))));
    *output = &storage[0];
    *out_size = storage_ix >> 3;
    return 1;
  }
}

c_fn static size_t WriteMetadataHeader(BrotliEncoderStateInternal * s, const size_t block_size, uint8_t * header) {
  size_t storage_ix;
  storage_ix = s->last_bytes_bits_;
  header[0] = (uint8_t)s->last_bytes_;
  header[1] = (uint8_t)(s->last_bytes_ >> 8);
  s->last_bytes_ = 0;
  s->last_bytes_bits_ = 0;
  BrotliWriteBits(1, 0, &storage_ix, header);
  BrotliWriteBits(2, 3, &storage_ix, header);
  BrotliWriteBits(1, 0, &storage_ix, header);
  if (block_size == 0) {
    BrotliWriteBits(2, 0, &storage_ix, header);
  } else {
    uint32_t nbits = (block_size == 1) ? 1 : (Log2FloorNonZero((uint32_t)block_size - 1) + 1);
    uint32_t nbytes = (nbits + 7) / 8;
    BrotliWriteBits(2, nbytes, &storage_ix, header);
    BrotliWriteBits(8 * nbytes, block_size - 1, &storage_ix, header);
  }
  return (storage_ix + 7U) >> 3;
}

c_fn size_t BrotliEncoderMaxCompressedSize(size_t input_size) {
  size_t num_large_blocks = input_size >> 14;
  size_t overhead = 2 + (4 * num_large_blocks) + 3 + 1;
  size_t result = input_size + overhead;
  if (input_size == 0)
    return 2;
  return (result < input_size) ? 0 : result;
}

c_fn static size_t MakeUncompressedStream(const uint8_t * input, size_t input_size, uint8_t * output) {
  size_t size = input_size;
  size_t result = 0;
  size_t offset = 0;
  if (input_size == 0) {
    output[0] = 6;
    return 1;
  }
  output[result++] = 33;
  output[result++] = 3;
  while (size > 0) {
    uint32_t nibbles = 0;
    uint32_t chunk_size;
    uint32_t bits;
    chunk_size = (size > (1U << 24)) ? (1U << 24) : (uint32_t)size;
    if (chunk_size > (1U << 16))
      nibbles = (chunk_size > (1U << 20)) ? 2 : 1;
    bits = (nibbles << 1) | ((chunk_size - 1) << 3) | (1U << (19 + 4 * nibbles));
    output[result++] = (uint8_t)bits;
    output[result++] = (uint8_t)(bits >> 8);
    output[result++] = (uint8_t)(bits >> 16);
    if (nibbles == 2)
      output[result++] = (uint8_t)(bits >> 24);
    memcpy(&output[result], &input[offset], chunk_size);
    result += chunk_size;
    offset += chunk_size;
    size -= chunk_size;
  }
  output[result++] = 3;
  return result;
}

c_fn int BrotliEncoderCompress(int quality, int lgwin, BrotliEncoderMode mode, size_t input_size, const uint8_t * input_buffer, size_t * encoded_size, uint8_t * encoded_buffer) {
  BrotliEncoderStateInternal * s;
  size_t out_size = *encoded_size;
  const uint8_t * input_start = input_buffer;
  uint8_t * output_start = encoded_buffer;
  size_t max_out_size = BrotliEncoderMaxCompressedSize(input_size);
  if (out_size == 0) {
    return 0;
  }
  if (input_size == 0) {
    *encoded_size = 1;
    *encoded_buffer = 6;
    return 1;
  }
  s = BrotliEncoderCreateInstance(0, 0, 0);
  if (!s) {
    return 0;
  } else {
    size_t available_in = input_size;
    const uint8_t * next_in = input_buffer;
    size_t available_out = *encoded_size;
    uint8_t * next_out = encoded_buffer;
    size_t total_out = 0;
    int result = 0;
    BrotliEncoderSetParameter(s, BROTLI_PARAM_QUALITY, (uint32_t)quality);
    BrotliEncoderSetParameter(s, BROTLI_PARAM_LGWIN, (uint32_t)lgwin);
    BrotliEncoderSetParameter(s, BROTLI_PARAM_MODE, (uint32_t)mode);
    BrotliEncoderSetParameter(s, BROTLI_PARAM_SIZE_HINT, (uint32_t)input_size);
    if (lgwin > 24) {
      BrotliEncoderSetParameter(s, BROTLI_PARAM_LARGE_WINDOW, 1);
    }
    result = BrotliEncoderCompressStream(s, BROTLI_OPERATION_FINISH, &available_in, &next_in, &available_out, &next_out, &total_out);
    if (!BrotliEncoderIsFinished(s))
      result = 0;
    *encoded_size = total_out;
    BrotliEncoderDestroyInstance(s);
    if (!result || (max_out_size && *encoded_size > max_out_size)) {
      goto fallback;
    }
    return 1;
  }
  fallback:
  *encoded_size = 0;
  if (!max_out_size)
    return 0;
  if (out_size >= max_out_size) {
    *encoded_size = MakeUncompressedStream(input_start, input_size, output_start);
    return 1;
  }
  return 0;
}

c_fn static void InjectBytePaddingBlock(BrotliEncoderStateInternal * s) {
  uint32_t seal = s->last_bytes_;
  size_t seal_bits = s->last_bytes_bits_;
  uint8_t * destination;
  s->last_bytes_ = 0;
  s->last_bytes_bits_ = 0;
  seal |= 6U << seal_bits;
  seal_bits += 6;
  if (s->next_out_) {
    destination = s->next_out_ + s->available_out_;
  } else {
    destination = s->tiny_buf_.u8;
    s->next_out_ = destination;
  }
  destination[0] = (uint8_t)seal;
  if (seal_bits > 8)
    destination[1] = (uint8_t)(seal >> 8);
  if (seal_bits > 16)
    destination[2] = (uint8_t)(seal >> 16);
  s->available_out_ += (seal_bits + 7) >> 3;
}

c_fn static void SetTotalOut(BrotliEncoderStateInternal * s, size_t * total_out) {
  if (total_out) {
    size_t result = (size_t)-1;
    if (s->total_out_ < result) {
      result = (size_t)s->total_out_;
    }
    *total_out = result;
  }
}

c_fn static int InjectFlushOrPushOutput(BrotliEncoderStateInternal * s, size_t * available_out, uint8_t * * next_out, size_t * total_out) {
  if (s->stream_state_ == BROTLI_STREAM_FLUSH_REQUESTED && s->last_bytes_bits_ != 0) {
    InjectBytePaddingBlock(s);
    return 1;
  }
  if (s->available_out_ != 0 && *available_out != 0) {
    size_t copy_output_size = (brotli_min_size_t((s->available_out_), (*available_out)));
    memcpy(*next_out, s->next_out_, copy_output_size);
    *next_out += copy_output_size;
    *available_out -= copy_output_size;
    s->next_out_ += copy_output_size;
    s->available_out_ -= copy_output_size;
    s->total_out_ += copy_output_size;
    SetTotalOut(s, total_out);
    return 1;
  }
  return 0;
}

c_fn static void CheckFlushComplete(BrotliEncoderStateInternal * s) {
  if (s->stream_state_ == BROTLI_STREAM_FLUSH_REQUESTED && s->available_out_ == 0) {
    s->stream_state_ = BROTLI_STREAM_PROCESSING;
    s->next_out_ = 0;
  }
}

c_fn static int BrotliEncoderCompressStreamFast(BrotliEncoderStateInternal * s, BrotliEncoderOperation op, size_t * available_in, const uint8_t * * next_in, size_t * available_out, uint8_t * * next_out, size_t * total_out) {
  const size_t block_size_limit = (size_t)1 << s->params.lgwin;
  const size_t buf_size = (brotli_min_size_t((kCompressFragmentTwoPassBlockSize), ((brotli_min_size_t((*available_in), (block_size_limit))))));
  uint32_t * tmp_command_buf = ((void *)0);
  uint32_t * command_buf = ((void *)0);
  uint8_t * tmp_literal_buf = ((void *)0);
  uint8_t * literal_buf = ((void *)0);
  MemoryManager * m = &s->memory_manager_;
  if (s->params.quality != 0 && s->params.quality != 1) {
    return 0;
  }
  if (s->params.quality == 1) {
    if (!s->command_buf_ && buf_size == kCompressFragmentTwoPassBlockSize) {
      s->command_buf_ = ((kCompressFragmentTwoPassBlockSize) > 0 ? ((uint32_t *)BrotliAllocate((m), (kCompressFragmentTwoPassBlockSize) * (sizeof(uint32_t)))) : ((void *)0));
      s->literal_buf_ = ((kCompressFragmentTwoPassBlockSize) > 0 ? ((uint8_t *)BrotliAllocate((m), (kCompressFragmentTwoPassBlockSize) * (sizeof(uint8_t)))) : ((void *)0));
      if ((!!0) || (!!0) || (!!0)) {
        return 0;
      }
    }
    if (s->command_buf_) {
      command_buf = s->command_buf_;
      literal_buf = s->literal_buf_;
    } else {
      tmp_command_buf = ((buf_size) > 0 ? ((uint32_t *)BrotliAllocate((m), (buf_size) * (sizeof(uint32_t)))) : ((void *)0));
      tmp_literal_buf = ((buf_size) > 0 ? ((uint8_t *)BrotliAllocate((m), (buf_size) * (sizeof(uint8_t)))) : ((void *)0));
      if ((!!0) || (!!0) || (!!0)) {
        return 0;
      }
      command_buf = tmp_command_buf;
      literal_buf = tmp_literal_buf;
    }
  }
  while (1) {
    if (InjectFlushOrPushOutput(s, available_out, next_out, total_out)) {
      continue;
    }
    if (s->available_out_ == 0 && s->stream_state_ == BROTLI_STREAM_PROCESSING && (*available_in != 0 || op != BROTLI_OPERATION_PROCESS)) {
      size_t block_size = (brotli_min_size_t((block_size_limit), (*available_in)));
      int is_last = (*available_in == block_size) && (op == BROTLI_OPERATION_FINISH);
      int force_flush = (*available_in == block_size) && (op == BROTLI_OPERATION_FLUSH);
      size_t max_out_size = 2 * block_size + 503;
      int inplace = 1;
      uint8_t * storage = ((void *)0);
      size_t storage_ix = s->last_bytes_bits_;
      size_t table_size;
      int * table;
      if (force_flush && block_size == 0) {
        s->stream_state_ = BROTLI_STREAM_FLUSH_REQUESTED;
        continue;
      }
      if (max_out_size <= *available_out) {
        storage = *next_out;
      } else {
        inplace = 0;
        storage = GetBrotliStorage(s, max_out_size);
        if ((!!0))
          return 0;
      }
      storage[0] = (uint8_t)s->last_bytes_;
      storage[1] = (uint8_t)(s->last_bytes_ >> 8);
      table = GetHashTable(s, s->params.quality, block_size, &table_size);
      if ((!!0))
        return 0;
      if (s->params.quality == 0) {
        BrotliCompressFragmentFast(s->one_pass_arena_, *next_in, block_size, is_last, table, table_size, &storage_ix, storage);
        if ((!!0))
          return 0;
      } else {
        BrotliCompressFragmentTwoPass(s->two_pass_arena_, *next_in, block_size, is_last, command_buf, literal_buf, table, table_size, &storage_ix, storage);
        if ((!!0))
          return 0;
      }
      if (block_size != 0) {
        *next_in += block_size;
        *available_in -= block_size;
        s->total_in_ += block_size;
      }
      if (inplace) {
        size_t out_bytes = storage_ix >> 3;
        ;
        ;
        *next_out += out_bytes;
        *available_out -= out_bytes;
        s->total_out_ += out_bytes;
        SetTotalOut(s, total_out);
      } else {
        size_t out_bytes = storage_ix >> 3;
        s->next_out_ = storage;
        s->available_out_ = out_bytes;
      }
      s->last_bytes_ = (uint16_t)(storage[storage_ix >> 3]);
      s->last_bytes_bits_ = storage_ix & 7U;
      if (force_flush)
        s->stream_state_ = BROTLI_STREAM_FLUSH_REQUESTED;
      if (is_last)
        s->stream_state_ = BROTLI_STREAM_FINISHED;
      continue;
    }
    break;
  }
  {
    BrotliFree((m), (tmp_command_buf));
    tmp_command_buf = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (tmp_literal_buf));
    tmp_literal_buf = ((void *)0);
  }
  ;
  CheckFlushComplete(s);
  return 1;
}

c_fn static int ProcessMetadata(BrotliEncoderStateInternal * s, size_t * available_in, const uint8_t * * next_in, size_t * available_out, uint8_t * * next_out, size_t * total_out) {
  if (*available_in > (1U << 24))
    return 0;
  if (s->stream_state_ == BROTLI_STREAM_PROCESSING) {
    s->remaining_metadata_bytes_ = (uint32_t)*available_in;
    s->stream_state_ = BROTLI_STREAM_METADATA_HEAD;
  }
  if (s->stream_state_ != BROTLI_STREAM_METADATA_HEAD && s->stream_state_ != BROTLI_STREAM_METADATA_BODY) {
    return 0;
  }
  while (1) {
    if (InjectFlushOrPushOutput(s, available_out, next_out, total_out)) {
      continue;
    }
    if (s->available_out_ != 0)
      break;
    if (s->input_pos_ != s->last_flush_pos_) {
      int result = EncodeData(s, 0, 1, &s->available_out_, &s->next_out_);
      if (!result)
        return 0;
      continue;
    }
    if (s->stream_state_ == BROTLI_STREAM_METADATA_HEAD) {
      s->next_out_ = s->tiny_buf_.u8;
      s->available_out_ = WriteMetadataHeader(s, s->remaining_metadata_bytes_, s->next_out_);
      s->stream_state_ = BROTLI_STREAM_METADATA_BODY;
      continue;
    } else {
      if (s->remaining_metadata_bytes_ == 0) {
        s->remaining_metadata_bytes_ = (~((uint32_t)0));
        s->stream_state_ = BROTLI_STREAM_PROCESSING;
        break;
      }
      if (*available_out) {
        uint32_t copy = (uint32_t)(brotli_min_size_t((s->remaining_metadata_bytes_), (*available_out)));
        memcpy(*next_out, *next_in, copy);
        *next_in += copy;
        *available_in -= copy;
        s->total_in_ += copy;
        s->remaining_metadata_bytes_ -= copy;
        *next_out += copy;
        *available_out -= copy;
      } else {
        uint32_t copy = (brotli_min_uint32_t((s->remaining_metadata_bytes_), (16)));
        s->next_out_ = s->tiny_buf_.u8;
        memcpy(s->next_out_, *next_in, copy);
        *next_in += copy;
        *available_in -= copy;
        s->total_in_ += copy;
        s->remaining_metadata_bytes_ -= copy;
        s->available_out_ = copy;
      }
      continue;
    }
  }
  return 1;
}

c_fn static void UpdateSizeHint(BrotliEncoderStateInternal * s, size_t available_in) {
  if (s->params.size_hint == 0) {
    uint64_t delta = UnprocessedInputSize(s);
    uint64_t tail = available_in;
    uint32_t limit = 1U << 30;
    uint32_t total;
    if ((delta >= limit) || (tail >= limit) || ((delta + tail) >= limit)) {
      total = limit;
    } else {
      total = (uint32_t)(delta + tail);
    }
    s->params.size_hint = total;
  }
}

c_fn int BrotliEncoderCompressStream(BrotliEncoderStateInternal * s, BrotliEncoderOperation op, size_t * available_in, const uint8_t * * next_in, size_t * available_out, uint8_t * * next_out, size_t * total_out) {
  if (!EnsureInitialized(s))
    return 0;
  if (s->remaining_metadata_bytes_ != (~((uint32_t)0))) {
    if (*available_in != s->remaining_metadata_bytes_)
      return 0;
    if (op != BROTLI_OPERATION_EMIT_METADATA)
      return 0;
  }
  if (op == BROTLI_OPERATION_EMIT_METADATA) {
    UpdateSizeHint(s, 0);
    return ProcessMetadata(s, available_in, next_in, available_out, next_out, total_out);
  }
  if (s->stream_state_ == BROTLI_STREAM_METADATA_HEAD || s->stream_state_ == BROTLI_STREAM_METADATA_BODY) {
    return 0;
  }
  if (s->stream_state_ != BROTLI_STREAM_PROCESSING && *available_in != 0) {
    return 0;
  }
  if (s->params.quality == 0 || s->params.quality == 1) {
    return BrotliEncoderCompressStreamFast(s, op, available_in, next_in, available_out, next_out, total_out);
  }
  while (1) {
    size_t remaining_block_size = RemainingInputBlockSize(s);
    if (s->flint_ >= 0 && remaining_block_size > (size_t)s->flint_) {
      remaining_block_size = (size_t)s->flint_;
    }
    if (remaining_block_size != 0 && *available_in != 0) {
      size_t copy_input_size = (brotli_min_size_t((remaining_block_size), (*available_in)));
      CopyInputToRingBuffer(s, copy_input_size, *next_in);
      *next_in += copy_input_size;
      *available_in -= copy_input_size;
      s->total_in_ += copy_input_size;
      if (s->flint_ > 0)
        s->flint_ = (int8_t)(s->flint_ - (int)copy_input_size);
      continue;
    }
    if (InjectFlushOrPushOutput(s, available_out, next_out, total_out)) {
      if (s->flint_ == BROTLI_FLINT_WAITING_FOR_FLUSHING) {
        CheckFlushComplete(s);
        if (s->stream_state_ == BROTLI_STREAM_PROCESSING) {
          s->flint_ = BROTLI_FLINT_DONE;
        }
      }
      continue;
    }
    if (s->available_out_ == 0 && s->stream_state_ == BROTLI_STREAM_PROCESSING) {
      if (remaining_block_size == 0 || op != BROTLI_OPERATION_PROCESS) {
        int is_last = (!!((*available_in == 0) && op == BROTLI_OPERATION_FINISH) ? 1 : 0);
        int force_flush = (!!((*available_in == 0) && op == BROTLI_OPERATION_FLUSH) ? 1 : 0);
        int result;
        if (!is_last && s->flint_ == 0) {
          s->flint_ = BROTLI_FLINT_WAITING_FOR_FLUSHING;
          force_flush = 1;
        }
        UpdateSizeHint(s, *available_in);
        result = EncodeData(s, is_last, force_flush, &s->available_out_, &s->next_out_);
        if (!result)
          return 0;
        if (force_flush)
          s->stream_state_ = BROTLI_STREAM_FLUSH_REQUESTED;
        if (is_last)
          s->stream_state_ = BROTLI_STREAM_FINISHED;
        continue;
      }
    }
    break;
  }
  CheckFlushComplete(s);
  return 1;
}

c_fn int BrotliEncoderIsFinished(BrotliEncoderStateInternal * s) {
  return (!!(s->stream_state_ == BROTLI_STREAM_FINISHED && !BrotliEncoderHasMoreOutput(s)) ? 1 : 0);
}

c_fn int BrotliEncoderHasMoreOutput(BrotliEncoderStateInternal * s) {
  return (!!(s->available_out_ != 0) ? 1 : 0);
}

c_fn const uint8_t * BrotliEncoderTakeOutput(BrotliEncoderStateInternal * s, size_t * size) {
  size_t consumed_size = s->available_out_;
  uint8_t * result = s->next_out_;
  if (*size) {
    consumed_size = (brotli_min_size_t((*size), (s->available_out_)));
  }
  if (consumed_size) {
    s->next_out_ += consumed_size;
    s->available_out_ -= consumed_size;
    s->total_out_ += consumed_size;
    CheckFlushComplete(s);
    *size = consumed_size;
  } else {
    *size = 0;
    result = 0;
  }
  return result;
}

c_fn uint32_t BrotliEncoderVersion(void) {
  return ((1 << 24) | (2 << 12) | 0);
}

c_fn BrotliEncoderPreparedDictionary * BrotliEncoderPrepareDictionary(BrotliSharedDictionaryType type, size_t size, const uint8_t * data, int quality, brotli_alloc_func alloc_func, brotli_free_func free_func, void * opaque) {
  ManagedDictionary * managed_dictionary = ((void *)0);
  int type_is_known = 0;
  type_is_known |= (type == BROTLI_SHARED_DICTIONARY_RAW);
  if (!type_is_known) {
    return ((void *)0);
  }
  managed_dictionary = BrotliCreateManagedDictionary(alloc_func, free_func, opaque);
  if (managed_dictionary == ((void *)0)) {
    return ((void *)0);
  }
  if (type == BROTLI_SHARED_DICTIONARY_RAW) {
    managed_dictionary->dictionary = (uint32_t *)CreatePreparedDictionary(&managed_dictionary->memory_manager_, data, size);
  }
  (void)quality;
  if (managed_dictionary->dictionary == ((void *)0)) {
    BrotliDestroyManagedDictionary(managed_dictionary);
    return ((void *)0);
  }
  return (BrotliEncoderPreparedDictionary *)managed_dictionary;
}

c_pp "void BrotliEncoderDestroyPreparedDictionary(BrotliEncoderPreparedDictionary *) __attribute__((cold));"
c_fn void BrotliEncoderDestroyPreparedDictionary(BrotliEncoderPreparedDictionary * dictionary) {
  ManagedDictionary * dict = (ManagedDictionary *)dictionary;
  if (!dictionary)
    return;
  if (dict->magic != kManagedDictionaryMagic) {
    return;
  }
  if (dict->dictionary == ((void *)0)) {
  } else
    if (*dict->dictionary == kLeanPreparedDictionaryMagic) {
      DestroyPreparedDictionary(&dict->memory_manager_, (PreparedDictionary *)dict->dictionary);
    } else
      if (*dict->dictionary == kSharedDictionaryMagic) {
        BrotliCleanupSharedEncoderDictionary(&dict->memory_manager_, (SharedEncoderDictionary *)dict->dictionary);
        BrotliFree(&dict->memory_manager_, dict->dictionary);
      } else {
      }
  dict->dictionary = ((void *)0);
  BrotliDestroyManagedDictionary(dict);
}

c_pp "int BrotliEncoderAttachPreparedDictionary(BrotliEncoderStateInternal *, const BrotliEncoderPreparedDictionary *) __attribute__((cold));"
c_fn int BrotliEncoderAttachPreparedDictionary(BrotliEncoderStateInternal * state, const BrotliEncoderPreparedDictionary * dictionary) {
  const BrotliEncoderPreparedDictionary * dict = dictionary;
  uint32_t magic;
  SharedEncoderDictionary * current = ((void *)0);
  if (!state || !dict) {
    return 0;
  }
  magic = *((const uint32_t *)dict);
  if (magic == kManagedDictionaryMagic) {
    ManagedDictionary * managed_dictionary = (ManagedDictionary *)dict;
    magic = *managed_dictionary->dictionary;
    dict = (BrotliEncoderPreparedDictionary *)managed_dictionary->dictionary;
  }
  current = &state->params.dictionary;
  if (magic == kPreparedDictionaryMagic || magic == kLeanPreparedDictionaryMagic) {
    const PreparedDictionary * prepared = (const PreparedDictionary *)dict;
    if (!AttachPreparedDictionary(&current->compound, prepared)) {
      return 0;
    }
  } else
    if (magic == kSharedDictionaryMagic) {
      const SharedEncoderDictionary * attached = (const SharedEncoderDictionary *)dict;
      int was_default = !current->contextual.context_based && current->contextual.num_dictionaries == 1 && current->contextual.dict[0]->hash_table_words == kStaticDictionaryHashWords && current->contextual.dict[0]->hash_table_lengths == kStaticDictionaryHashLengths;
      int new_default = !attached->contextual.context_based && attached->contextual.num_dictionaries == 1 && attached->contextual.dict[0]->hash_table_words == kStaticDictionaryHashWords && attached->contextual.dict[0]->hash_table_lengths == kStaticDictionaryHashLengths;
      size_t i;
      if (state->is_initialized_)
        return 0;
      current->max_quality = (brotli_min_int((current->max_quality), (attached->max_quality)));
      for (i = 0; i < attached->compound.num_chunks; i++) {
        if (!AttachPreparedDictionary(&current->compound, attached->compound.chunks[i])) {
          return 0;
        }
      }
      if (!new_default) {
        if (!was_default)
          return 0;
        current->contextual = attached->contextual;
        current->contextual.num_instances_ = 0;
      }
    } else {
      return 0;
    }
  return 1;
}

c_pp "size_t BrotliEncoderEstimatePeakMemoryUsage(int, int, size_t) __attribute__((cold));"
c_fn size_t C2L_HIDDEN BrotliEncoderEstimatePeakMemoryUsage(int quality, int lgwin, size_t input_size) {
  BrotliEncoderParams params;
  size_t memory_manager_slots = 0;
  size_t memory_manager_size = memory_manager_slots * (sizeof(void *));
  BrotliEncoderInitParams(&params);
  params.quality = quality;
  params.lgwin = lgwin;
  params.size_hint = input_size;
  params.large_window = lgwin > 24;
  SanitizeParams(&params);
  params.lgblock = ComputeLgBlock(&params);
  ChooseHasher(&params, &params.hasher);
  if (params.quality == 0 || params.quality == 1) {
    size_t state_size = (sizeof(BrotliEncoderStateInternal));
    size_t block_size = (brotli_min_size_t((input_size), (((size_t)1UL << params.lgwin))));
    size_t hash_table_size = HashTableSize(MaxHashTableSize(params.quality), block_size);
    size_t hash_size = (hash_table_size < (1U << 10)) ? 0 : (sizeof(int)) * hash_table_size;
    size_t cmdbuf_size = params.quality == 1 ? 5 * (brotli_min_size_t((block_size), (1UL << 17))) : 0;
    if (params.quality == 0) {
      state_size += (sizeof(BrotliOnePassArena));
    } else {
      state_size += (sizeof(BrotliTwoPassArena));
    }
    return hash_size + cmdbuf_size + state_size;
  } else {
    size_t short_ringbuffer_size = (size_t)1 << params.lgblock;
    int ringbuffer_bits = ComputeRbBits(&params);
    size_t ringbuffer_size = input_size < short_ringbuffer_size ? input_size : ((size_t)1U << ringbuffer_bits) + short_ringbuffer_size;
    size_t hash_size[4] = { 0 };
    size_t metablock_size = (brotli_min_size_t((input_size), (MaxMetablockSize(&params))));
    size_t inputblock_size = (brotli_min_size_t((input_size), ((size_t)1 << params.lgblock)));
    size_t cmdbuf_size = metablock_size * 2 + inputblock_size * 6;
    size_t outbuf_size = metablock_size * 2 + 503;
    size_t histogram_size = 0;
    HasherSize(&params, 1, input_size, hash_size);
    if (params.quality < 4) {
      cmdbuf_size = (brotli_min_size_t((cmdbuf_size), (12287 * (sizeof(Command)) + inputblock_size * 12)));
    }
    if (params.quality >= 10) {
      histogram_size = 200 << 20;
    } else
      if (params.quality >= 4) {
        size_t literal_histograms = (brotli_min_size_t((metablock_size / 6144), (256)));
        size_t command_histograms = (brotli_min_size_t((metablock_size / 6144), (256)));
        size_t distance_histograms = (brotli_min_size_t((metablock_size / 6144), (256)));
        histogram_size = literal_histograms * (sizeof(HistogramLiteral)) + command_histograms * (sizeof(HistogramCommand)) + distance_histograms * (sizeof(HistogramDistance));
      }
    return (memory_manager_size + ringbuffer_size + hash_size[0] + hash_size[1] + hash_size[2] + hash_size[3] + cmdbuf_size + outbuf_size + histogram_size);
  }
}

c_pp "size_t BrotliEncoderGetPreparedDictionarySize(const BrotliEncoderPreparedDictionary *) __attribute__((cold));"
c_fn size_t C2L_HIDDEN BrotliEncoderGetPreparedDictionarySize(const BrotliEncoderPreparedDictionary * prepared_dictionary) {
  const BrotliEncoderPreparedDictionary * prepared = prepared_dictionary;
  uint32_t magic;
  size_t overhead = 0;
  if (!prepared) {
    return 0;
  }
  magic = *((const uint32_t *)prepared);
  if (magic == kManagedDictionaryMagic) {
    const ManagedDictionary * managed = (const ManagedDictionary *)prepared;
    overhead = (sizeof(ManagedDictionary));
    magic = *managed->dictionary;
    prepared = (const BrotliEncoderPreparedDictionary *)managed->dictionary;
  }
  if (magic == kPreparedDictionaryMagic) {
    const PreparedDictionary * dictionary = (const PreparedDictionary *)prepared;
    return (sizeof(PreparedDictionary)) + dictionary->source_size + ((sizeof(uint32_t)) << dictionary->slot_bits) + ((sizeof(uint16_t)) << dictionary->bucket_bits) + ((sizeof(uint32_t)) * dictionary->num_items) + overhead;
  } else
    if (magic == kLeanPreparedDictionaryMagic) {
      const PreparedDictionary * dictionary = (const PreparedDictionary *)prepared;
      return (sizeof(PreparedDictionary)) + (sizeof(uint8_t *)) + ((sizeof(uint32_t)) << dictionary->slot_bits) + ((sizeof(uint16_t)) << dictionary->bucket_bits) + ((sizeof(uint32_t)) * dictionary->num_items) + overhead;
    } else
      if (magic == kSharedDictionaryMagic) {
        const SharedEncoderDictionary * dictionary = (const SharedEncoderDictionary *)prepared;
        const CompoundDictionary * compound = &dictionary->compound;
        const ContextualEncoderDictionary * contextual = &dictionary->contextual;
        size_t result = (sizeof((*dictionary)));
        size_t i;
        size_t num_instances;
        const BrotliEncoderDictionary * instances;
        for (i = 0; i < compound->num_prepared_instances_; i++) {
          size_t size = BrotliEncoderGetPreparedDictionarySize((const BrotliEncoderPreparedDictionary *)compound->prepared_instances_[i]);
          if (!size)
            return 0;
          result += size;
        }
        if (contextual->context_based) {
          num_instances = contextual->num_instances_;
          instances = contextual->instances_;
          result += (sizeof((*instances))) * num_instances;
        } else {
          num_instances = 1;
          instances = &contextual->instance_;
        }
        for (i = 0; i < num_instances; i++) {
          const BrotliEncoderDictionary * dict = &instances[i];
          result += dict->trie.pool_capacity * (sizeof(BrotliTrieNode));
          if (dict->hash_table_data_words_) {
            result += (sizeof((kStaticDictionaryHashWords)));
          }
          if (dict->hash_table_data_lengths_) {
            result += (sizeof((kStaticDictionaryHashLengths)));
          }
          if (dict->buckets_data_) {
            result += (sizeof((*dict->buckets_data_))) * dict->buckets_alloc_size_;
          }
          if (dict->dict_words_data_) {
            result += (sizeof((*dict->dict_words))) * dict->dict_words_alloc_size_;
          }
          if (dict->words_instance_) {
            result += (sizeof((*dict->words_instance_)));
          }
        }
        return result + overhead;
      }
  return 0;
}

c_tu_end sourceTU

end Brotli.Encode
