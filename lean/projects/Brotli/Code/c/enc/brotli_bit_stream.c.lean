import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.BrotliBitStream

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/enc/brotli_bit_stream.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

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

c_enum ContextType { CONTEXT_LSB6 = 0, CONTEXT_MSB6 = 1, CONTEXT_UTF8 = 2, CONTEXT_SIGNED = 3 };

c_typedef enum ContextType ContextType;

c_global extern const uint8_t _kBrotliContextLookupTable[2048];

c_typedef const uint8_t * ContextLut;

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

c_enum BrotliEncoderMode { BROTLI_MODE_GENERIC = 0, BROTLI_MODE_TEXT = 1, BROTLI_MODE_FONT = 2 };

c_typedef enum BrotliEncoderMode BrotliEncoderMode;

c_enum BrotliEncoderSimdHasher { BROTLI_SIMD_HASHER_DEFAULT = 0, BROTLI_SIMD_HASHER_ENABLE = 1, BROTLI_SIMD_HASHER_DISABLE = 2 };

c_typedef enum BrotliEncoderSimdHasher BrotliEncoderSimdHasher;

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

c_proto void * C2L_HIDDEN BrotliAllocate(MemoryManager * m, size_t n);

c_proto void C2L_HIDDEN BrotliFree(MemoryManager * m, void * p);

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

c_proto int C2L_HIDDEN BrotliSetDepth(int p, HuffmanTree * pool, uint8_t * depth, int max_depth);

c_proto void C2L_HIDDEN BrotliCreateHuffmanTree(const uint32_t * data, const size_t length, const int tree_limit, HuffmanTree * tree, uint8_t * depth);

c_proto void C2L_HIDDEN BrotliWriteHuffmanTree(const uint8_t * depth, size_t length, size_t * tree_size, uint8_t * tree, uint8_t * extra_bits_data);

c_proto void C2L_HIDDEN BrotliConvertBitDepthsToSymbols(const uint8_t * depth, size_t len, uint16_t * bits);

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

c_proto void C2L_HIDDEN BrotliStoreHuffmanTree(const uint8_t * depths, size_t num, HuffmanTree * tree, size_t * storage_ix, uint8_t * storage);

c_proto void C2L_HIDDEN BrotliBuildAndStoreHuffmanTreeFast(HuffmanTree * tree, const uint32_t * histogram, const size_t histogram_total, const size_t max_bits, uint8_t * depth, uint16_t * bits, size_t * storage_ix, uint8_t * storage);

c_proto void C2L_HIDDEN BrotliStoreMetaBlock(MemoryManager * m, const uint8_t * input, size_t start_pos, size_t length, size_t mask, uint8_t prev_byte, uint8_t prev_byte2, int is_last, const BrotliEncoderParams * params, ContextType literal_context_mode, const Command * commands, size_t n_commands, const MetaBlockSplit * mb, size_t * storage_ix, uint8_t * storage);

c_proto void C2L_HIDDEN BrotliStoreMetaBlockTrivial(MemoryManager * m, const uint8_t * input, size_t start_pos, size_t length, size_t mask, int is_last, const BrotliEncoderParams * params, const Command * commands, size_t n_commands, size_t * storage_ix, uint8_t * storage);

c_proto void C2L_HIDDEN BrotliStoreMetaBlockFast(MemoryManager * m, const uint8_t * input, size_t start_pos, size_t length, size_t mask, int is_last, const BrotliEncoderParams * params, const Command * commands, size_t n_commands, size_t * storage_ix, uint8_t * storage);

c_proto void C2L_HIDDEN BrotliStoreUncompressedMetaBlock(int is_final_block, const uint8_t * input, size_t position, size_t mask, size_t len, size_t * storage_ix, uint8_t * storage);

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

c_global static const uint8_t kCodeLengthDepth[18] = {
  4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 5, 5, 0,
  4, 4
};

c_global static const uint8_t kStaticCommandCodeDepth[704] = {
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11,
  11, 11, 11, 11, 11, 11, 11, 11
};

c_global static const uint8_t kStaticDistanceCodeDepth[64] = {
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6
};

c_global static const uint32_t kCodeLengthBits[18] = {
  0, 8, 4, 12, 2, 10, 6, 14,
  1, 9, 5, 13, 3, 15, 31, 0,
  11, 7
};

c_pp "static inline void StoreStaticCodeLengthCode(size_t *, uint8_t *) __attribute__((always_inline));"
c_fn static inline void StoreStaticCodeLengthCode(size_t * storage_ix, uint8_t * storage) {
  BrotliWriteBits(40, ((((uint64_t)(255U)) << 32) | 1431655764U), storage_ix, storage);
}

c_global static const uint64_t kZeroRepsBits[704] = {
  0, 0, 0, 7, 23, 39, 55, 71,
  87, 103, 119, 1904, 2951, 4999, 7047, 9095,
  11143, 13191, 15239, 919, 2967, 5015, 7063, 9111,
  11159, 13207, 15255, 935, 2983, 5031, 7079, 9127,
  11175, 13223, 15271, 951, 2999, 5047, 7095, 9143,
  11191, 13239, 15287, 967, 3015, 5063, 7111, 9159,
  11207, 13255, 15303, 983, 3031, 5079, 7127, 9175,
  11223, 13271, 15319, 999, 3047, 5095, 7143, 9191,
  11239, 13287, 15335, 1015, 3063, 5111, 7159, 9207,
  11255, 13303, 15351, 115591, 377735, 639879, 902023, 1164167,
  1426311, 1688455, 1950599, 117639, 379783, 641927, 904071, 1166215,
  1428359, 1690503, 1952647, 119687, 381831, 643975, 906119, 1168263,
  1430407, 1692551, 1954695, 121735, 383879, 646023, 908167, 1170311,
  1432455, 1694599, 1956743, 123783, 385927, 648071, 910215, 1172359,
  1434503, 1696647, 1958791, 125831, 387975, 650119, 912263, 1174407,
  1436551, 1698695, 1960839, 127879, 390023, 652167, 914311, 1176455,
  1438599, 1700743, 1962887, 129927, 392071, 654215, 916359, 1178503,
  1440647, 1702791, 1964935, 115607, 377751, 639895, 902039, 1164183,
  1426327, 1688471, 1950615, 117655, 379799, 641943, 904087, 1166231,
  1428375, 1690519, 1952663, 119703, 381847, 643991, 906135, 1168279,
  1430423, 1692567, 1954711, 121751, 383895, 646039, 908183, 1170327,
  1432471, 1694615, 1956759, 123799, 385943, 648087, 910231, 1172375,
  1434519, 1696663, 1958807, 125847, 387991, 650135, 912279, 1174423,
  1436567, 1698711, 1960855, 127895, 390039, 652183, 914327, 1176471,
  1438615, 1700759, 1962903, 129943, 392087, 654231, 916375, 1178519,
  1440663, 1702807, 1964951, 115623, 377767, 639911, 902055, 1164199,
  1426343, 1688487, 1950631, 117671, 379815, 641959, 904103, 1166247,
  1428391, 1690535, 1952679, 119719, 381863, 644007, 906151, 1168295,
  1430439, 1692583, 1954727, 121767, 383911, 646055, 908199, 1170343,
  1432487, 1694631, 1956775, 123815, 385959, 648103, 910247, 1172391,
  1434535, 1696679, 1958823, 125863, 388007, 650151, 912295, 1174439,
  1436583, 1698727, 1960871, 127911, 390055, 652199, 914343, 1176487,
  1438631, 1700775, 1962919, 129959, 392103, 654247, 916391, 1178535,
  1440679, 1702823, 1964967, 115639, 377783, 639927, 902071, 1164215,
  1426359, 1688503, 1950647, 117687, 379831, 641975, 904119, 1166263,
  1428407, 1690551, 1952695, 119735, 381879, 644023, 906167, 1168311,
  1430455, 1692599, 1954743, 121783, 383927, 646071, 908215, 1170359,
  1432503, 1694647, 1956791, 123831, 385975, 648119, 910263, 1172407,
  1434551, 1696695, 1958839, 125879, 388023, 650167, 912311, 1174455,
  1436599, 1698743, 1960887, 127927, 390071, 652215, 914359, 1176503,
  1438647, 1700791, 1962935, 129975, 392119, 654263, 916407, 1178551,
  1440695, 1702839, 1964983, 115655, 377799, 639943, 902087, 1164231,
  1426375, 1688519, 1950663, 117703, 379847, 641991, 904135, 1166279,
  1428423, 1690567, 1952711, 119751, 381895, 644039, 906183, 1168327,
  1430471, 1692615, 1954759, 121799, 383943, 646087, 908231, 1170375,
  1432519, 1694663, 1956807, 123847, 385991, 648135, 910279, 1172423,
  1434567, 1696711, 1958855, 125895, 388039, 650183, 912327, 1174471,
  1436615, 1698759, 1960903, 127943, 390087, 652231, 914375, 1176519,
  1438663, 1700807, 1962951, 129991, 392135, 654279, 916423, 1178567,
  1440711, 1702855, 1964999, 115671, 377815, 639959, 902103, 1164247,
  1426391, 1688535, 1950679, 117719, 379863, 642007, 904151, 1166295,
  1428439, 1690583, 1952727, 119767, 381911, 644055, 906199, 1168343,
  1430487, 1692631, 1954775, 121815, 383959, 646103, 908247, 1170391,
  1432535, 1694679, 1956823, 123863, 386007, 648151, 910295, 1172439,
  1434583, 1696727, 1958871, 125911, 388055, 650199, 912343, 1174487,
  1436631, 1698775, 1960919, 127959, 390103, 652247, 914391, 1176535,
  1438679, 1700823, 1962967, 130007, 392151, 654295, 916439, 1178583,
  1440727, 1702871, 1965015, 115687, 377831, 639975, 902119, 1164263,
  1426407, 1688551, 1950695, 117735, 379879, 642023, 904167, 1166311,
  1428455, 1690599, 1952743, 119783, 381927, 644071, 906215, 1168359,
  1430503, 1692647, 1954791, 121831, 383975, 646119, 908263, 1170407,
  1432551, 1694695, 1956839, 123879, 386023, 648167, 910311, 1172455,
  1434599, 1696743, 1958887, 125927, 388071, 650215, 912359, 1174503,
  1436647, 1698791, 1960935, 127975, 390119, 652263, 914407, 1176551,
  1438695, 1700839, 1962983, 130023, 392167, 654311, 916455, 1178599,
  1440743, 1702887, 1965031, 115703, 377847, 639991, 902135, 1164279,
  1426423, 1688567, 1950711, 117751, 379895, 642039, 904183, 1166327,
  1428471, 1690615, 1952759, 119799, 381943, 644087, 906231, 1168375,
  1430519, 1692663, 1954807, 121847, 383991, 646135, 908279, 1170423,
  1432567, 1694711, 1956855, 123895, 386039, 648183, 910327, 1172471,
  1434615, 1696759, 1958903, 125943, 388087, 650231, 912375, 1174519,
  1436663, 1698807, 1960951, 127991, 390135, 652279, 914423, 1176567,
  1438711, 1700855, 1962999, 130039, 392183, 654327, 916471, 1178615,
  1440759, 1702903, 1965047, 14795655, 48350087, 81904519, 115458951, 149013383,
  182567815, 216122247, 249676679, 15057799, 48612231, 82166663, 115721095, 149275527,
  182829959, 216384391, 249938823, 15319943, 48874375, 82428807, 115983239, 149537671,
  183092103, 216646535, 250200967, 15582087, 49136519, 82690951, 116245383, 149799815,
  183354247, 216908679, 250463111, 15844231, 49398663, 82953095, 116507527, 150061959,
  183616391, 217170823, 250725255, 16106375, 49660807, 83215239, 116769671, 150324103,
  183878535, 217432967, 250987399, 16368519, 49922951, 83477383, 117031815, 150586247,
  184140679, 217695111, 251249543, 16630663, 50185095, 83739527, 117293959, 150848391,
  184402823, 217957255, 251511687, 14797703, 48352135, 81906567, 115460999, 149015431,
  182569863, 216124295, 249678727, 15059847, 48614279, 82168711, 115723143, 149277575,
  182832007, 216386439, 249940871, 15321991, 48876423, 82430855, 115985287, 149539719,
  183094151, 216648583, 250203015, 15584135, 49138567, 82692999, 116247431, 149801863,
  183356295, 216910727, 250465159, 15846279, 49400711, 82955143, 116509575, 150064007,
  183618439, 217172871, 250727303, 16108423, 49662855, 83217287, 116771719, 150326151,
  183880583, 217435015, 250989447, 16370567, 49924999, 83479431, 117033863, 150588295
};

c_global static const uint32_t kZeroRepsDepth[704] = {
  0, 4, 8, 7, 7, 7, 7, 7,
  7, 7, 7, 11, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 21, 21, 21, 21, 21,
  21, 21, 21, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28,
  28, 28, 28, 28, 28, 28, 28, 28
};

c_global static const uint64_t kNonZeroRepsBits[704] = {
  11, 27, 43, 59, 715, 1739, 2763, 3787,
  731, 1755, 2779, 3803, 747, 1771, 2795, 3819,
  763, 1787, 2811, 3835, 45771, 111307, 176843, 242379,
  46795, 112331, 177867, 243403, 47819, 113355, 178891, 244427,
  48843, 114379, 179915, 245451, 45787, 111323, 176859, 242395,
  46811, 112347, 177883, 243419, 47835, 113371, 178907, 244443,
  48859, 114395, 179931, 245467, 45803, 111339, 176875, 242411,
  46827, 112363, 177899, 243435, 47851, 113387, 178923, 244459,
  48875, 114411, 179947, 245483, 45819, 111355, 176891, 242427,
  46843, 112379, 177915, 243451, 47867, 113403, 178939, 244475,
  48891, 114427, 179963, 245499, 2929355, 7123659, 11317963, 15512267,
  2994891, 7189195, 11383499, 15577803, 3060427, 7254731, 11449035, 15643339,
  3125963, 7320267, 11514571, 15708875, 2930379, 7124683, 11318987, 15513291,
  2995915, 7190219, 11384523, 15578827, 3061451, 7255755, 11450059, 15644363,
  3126987, 7321291, 11515595, 15709899, 2931403, 7125707, 11320011, 15514315,
  2996939, 7191243, 11385547, 15579851, 3062475, 7256779, 11451083, 15645387,
  3128011, 7322315, 11516619, 15710923, 2932427, 7126731, 11321035, 15515339,
  2997963, 7192267, 11386571, 15580875, 3063499, 7257803, 11452107, 15646411,
  3129035, 7323339, 11517643, 15711947, 2929371, 7123675, 11317979, 15512283,
  2994907, 7189211, 11383515, 15577819, 3060443, 7254747, 11449051, 15643355,
  3125979, 7320283, 11514587, 15708891, 2930395, 7124699, 11319003, 15513307,
  2995931, 7190235, 11384539, 15578843, 3061467, 7255771, 11450075, 15644379,
  3127003, 7321307, 11515611, 15709915, 2931419, 7125723, 11320027, 15514331,
  2996955, 7191259, 11385563, 15579867, 3062491, 7256795, 11451099, 15645403,
  3128027, 7322331, 11516635, 15710939, 2932443, 7126747, 11321051, 15515355,
  2997979, 7192283, 11386587, 15580891, 3063515, 7257819, 11452123, 15646427,
  3129051, 7323355, 11517659, 15711963, 2929387, 7123691, 11317995, 15512299,
  2994923, 7189227, 11383531, 15577835, 3060459, 7254763, 11449067, 15643371,
  3125995, 7320299, 11514603, 15708907, 2930411, 7124715, 11319019, 15513323,
  2995947, 7190251, 11384555, 15578859, 3061483, 7255787, 11450091, 15644395,
  3127019, 7321323, 11515627, 15709931, 2931435, 7125739, 11320043, 15514347,
  2996971, 7191275, 11385579, 15579883, 3062507, 7256811, 11451115, 15645419,
  3128043, 7322347, 11516651, 15710955, 2932459, 7126763, 11321067, 15515371,
  2997995, 7192299, 11386603, 15580907, 3063531, 7257835, 11452139, 15646443,
  3129067, 7323371, 11517675, 15711979, 2929403, 7123707, 11318011, 15512315,
  2994939, 7189243, 11383547, 15577851, 3060475, 7254779, 11449083, 15643387,
  3126011, 7320315, 11514619, 15708923, 2930427, 7124731, 11319035, 15513339,
  2995963, 7190267, 11384571, 15578875, 3061499, 7255803, 11450107, 15644411,
  3127035, 7321339, 11515643, 15709947, 2931451, 7125755, 11320059, 15514363,
  2996987, 7191291, 11385595, 15579899, 3062523, 7256827, 11451131, 15645435,
  3128059, 7322363, 11516667, 15710971, 2932475, 7126779, 11321083, 15515387,
  2998011, 7192315, 11386619, 15580923, 3063547, 7257851, 11452155, 15646459,
  3129083, 7323387, 11517691, 15711995, 187478731, 455914187, 724349643, 992785099,
  191673035, 460108491, 728543947, 996979403, 195867339, 464302795, 732738251, 1001173707,
  200061643, 468497099, 736932555, 1005368011, 187544267, 455979723, 724415179, 992850635,
  191738571, 460174027, 728609483, 997044939, 195932875, 464368331, 732803787, 1001239243,
  200127179, 468562635, 736998091, 1005433547, 187609803, 456045259, 724480715, 992916171,
  191804107, 460239563, 728675019, 997110475, 195998411, 464433867, 732869323, 1001304779,
  200192715, 468628171, 737063627, 1005499083, 187675339, 456110795, 724546251, 992981707,
  191869643, 460305099, 728740555, 997176011, 196063947, 464499403, 732934859, 1001370315,
  200258251, 468693707, 737129163, 1005564619, 187479755, 455915211, 724350667, 992786123,
  191674059, 460109515, 728544971, 996980427, 195868363, 464303819, 732739275, 1001174731,
  200062667, 468498123, 736933579, 1005369035, 187545291, 455980747, 724416203, 992851659,
  191739595, 460175051, 728610507, 997045963, 195933899, 464369355, 732804811, 1001240267,
  200128203, 468563659, 736999115, 1005434571, 187610827, 456046283, 724481739, 992917195,
  191805131, 460240587, 728676043, 997111499, 195999435, 464434891, 732870347, 1001305803,
  200193739, 468629195, 737064651, 1005500107, 187676363, 456111819, 724547275, 992982731,
  191870667, 460306123, 728741579, 997177035, 196064971, 464500427, 732935883, 1001371339,
  200259275, 468694731, 737130187, 1005565643, 187480779, 455916235, 724351691, 992787147,
  191675083, 460110539, 728545995, 996981451, 195869387, 464304843, 732740299, 1001175755,
  200063691, 468499147, 736934603, 1005370059, 187546315, 455981771, 724417227, 992852683,
  191740619, 460176075, 728611531, 997046987, 195934923, 464370379, 732805835, 1001241291,
  200129227, 468564683, 737000139, 1005435595, 187611851, 456047307, 724482763, 992918219,
  191806155, 460241611, 728677067, 997112523, 196000459, 464435915, 732871371, 1001306827,
  200194763, 468630219, 737065675, 1005501131, 187677387, 456112843, 724548299, 992983755,
  191871691, 460307147, 728742603, 997178059, 196065995, 464501451, 732936907, 1001372363,
  200260299, 468695755, 737131211, 1005566667, 187481803, 455917259, 724352715, 992788171,
  191676107, 460111563, 728547019, 996982475, 195870411, 464305867, 732741323, 1001176779,
  200064715, 468500171, 736935627, 1005371083, 187547339, 455982795, 724418251, 992853707,
  191741643, 460177099, 728612555, 997048011, 195935947, 464371403, 732806859, 1001242315,
  200130251, 468565707, 737001163, 1005436619, 187612875, 456048331, 724483787, 992919243,
  191807179, 460242635, 728678091, 997113547, 196001483, 464436939, 732872395, 1001307851,
  200195787, 468631243, 737066699, 1005502155, 187678411, 456113867, 724549323, 992984779,
  191872715, 460308171, 728743627, 997179083, 196067019, 464502475, 732937931, 1001373387,
  200261323, 468696779, 737132235, 1005567691, 187478747, 455914203, 724349659, 992785115,
  191673051, 460108507, 728543963, 996979419, 195867355, 464302811, 732738267, 1001173723,
  200061659, 468497115, 736932571, 1005368027, 187544283, 455979739, 724415195, 992850651,
  191738587, 460174043, 728609499, 997044955, 195932891, 464368347, 732803803, 1001239259,
  200127195, 468562651, 736998107, 1005433563, 187609819, 456045275, 724480731, 992916187,
  191804123, 460239579, 728675035, 997110491, 195998427, 464433883, 732869339, 1001304795,
  200192731, 468628187, 737063643, 1005499099, 187675355, 456110811, 724546267, 992981723,
  191869659, 460305115, 728740571, 997176027, 196063963, 464499419, 732934875, 1001370331,
  200258267, 468693723, 737129179, 1005564635, 187479771, 455915227, 724350683, 992786139,
  191674075, 460109531, 728544987, 996980443, 195868379, 464303835, 732739291, 1001174747,
  200062683, 468498139, 736933595, 1005369051, 187545307, 455980763, 724416219, 992851675,
  191739611, 460175067, 728610523, 997045979, 195933915, 464369371, 732804827, 1001240283,
  200128219, 468563675, 736999131, 1005434587, 187610843, 456046299, 724481755, 992917211,
  191805147, 460240603, 728676059, 997111515, 195999451, 464434907, 732870363, 1001305819
};

c_global static const uint32_t kNonZeroRepsDepth[704] = {
  6, 6, 6, 6, 12, 12, 12, 12,
  12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 12, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 18, 18, 18, 18,
  18, 18, 18, 18, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 24,
  24, 24, 24, 24, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 30
};

c_global static const uint16_t kStaticCommandCodeBits[704] = {
  0, 256, 128, 384, 64, 320, 192, 448,
  32, 288, 160, 416, 96, 352, 224, 480,
  16, 272, 144, 400, 80, 336, 208, 464,
  48, 304, 176, 432, 112, 368, 240, 496,
  8, 264, 136, 392, 72, 328, 200, 456,
  40, 296, 168, 424, 104, 360, 232, 488,
  24, 280, 152, 408, 88, 344, 216, 472,
  56, 312, 184, 440, 120, 376, 248, 504,
  4, 260, 132, 388, 68, 324, 196, 452,
  36, 292, 164, 420, 100, 356, 228, 484,
  20, 276, 148, 404, 84, 340, 212, 468,
  52, 308, 180, 436, 116, 372, 244, 500,
  12, 268, 140, 396, 76, 332, 204, 460,
  44, 300, 172, 428, 108, 364, 236, 492,
  28, 284, 156, 412, 92, 348, 220, 476,
  60, 316, 188, 444, 124, 380, 252, 508,
  2, 258, 130, 386, 66, 322, 194, 450,
  34, 290, 162, 418, 98, 354, 226, 482,
  18, 274, 146, 402, 82, 338, 210, 466,
  50, 306, 178, 434, 114, 370, 242, 498,
  10, 266, 138, 394, 74, 330, 202, 458,
  42, 298, 170, 426, 106, 362, 234, 490,
  26, 282, 154, 410, 90, 346, 218, 474,
  58, 314, 186, 442, 122, 378, 250, 506,
  6, 262, 134, 390, 70, 326, 198, 454,
  38, 294, 166, 422, 102, 358, 230, 486,
  22, 278, 150, 406, 86, 342, 214, 470,
  54, 310, 182, 438, 118, 374, 246, 502,
  14, 270, 142, 398, 78, 334, 206, 462,
  46, 302, 174, 430, 110, 366, 238, 494,
  30, 286, 158, 414, 94, 350, 222, 478,
  62, 318, 190, 446, 126, 382, 254, 510,
  1, 257, 129, 385, 65, 321, 193, 449,
  33, 289, 161, 417, 97, 353, 225, 481,
  17, 273, 145, 401, 81, 337, 209, 465,
  49, 305, 177, 433, 113, 369, 241, 497,
  9, 265, 137, 393, 73, 329, 201, 457,
  41, 297, 169, 425, 105, 361, 233, 489,
  25, 281, 153, 409, 89, 345, 217, 473,
  57, 313, 185, 441, 121, 377, 249, 505,
  5, 261, 133, 389, 69, 325, 197, 453,
  37, 293, 165, 421, 101, 357, 229, 485,
  21, 277, 149, 405, 85, 341, 213, 469,
  53, 309, 181, 437, 117, 373, 245, 501,
  13, 269, 141, 397, 77, 333, 205, 461,
  45, 301, 173, 429, 109, 365, 237, 493,
  29, 285, 157, 413, 93, 349, 221, 477,
  61, 317, 189, 445, 125, 381, 253, 509,
  3, 259, 131, 387, 67, 323, 195, 451,
  35, 291, 163, 419, 99, 355, 227, 483,
  19, 275, 147, 403, 83, 339, 211, 467,
  51, 307, 179, 435, 115, 371, 243, 499,
  11, 267, 139, 395, 75, 331, 203, 459,
  43, 299, 171, 427, 107, 363, 235, 491,
  27, 283, 155, 411, 91, 347, 219, 475,
  59, 315, 187, 443, 123, 379, 251, 507,
  7, 1031, 519, 1543, 263, 1287, 775, 1799,
  135, 1159, 647, 1671, 391, 1415, 903, 1927,
  71, 1095, 583, 1607, 327, 1351, 839, 1863,
  199, 1223, 711, 1735, 455, 1479, 967, 1991,
  39, 1063, 551, 1575, 295, 1319, 807, 1831,
  167, 1191, 679, 1703, 423, 1447, 935, 1959,
  103, 1127, 615, 1639, 359, 1383, 871, 1895,
  231, 1255, 743, 1767, 487, 1511, 999, 2023,
  23, 1047, 535, 1559, 279, 1303, 791, 1815,
  151, 1175, 663, 1687, 407, 1431, 919, 1943,
  87, 1111, 599, 1623, 343, 1367, 855, 1879,
  215, 1239, 727, 1751, 471, 1495, 983, 2007,
  55, 1079, 567, 1591, 311, 1335, 823, 1847,
  183, 1207, 695, 1719, 439, 1463, 951, 1975,
  119, 1143, 631, 1655, 375, 1399, 887, 1911,
  247, 1271, 759, 1783, 503, 1527, 1015, 2039,
  15, 1039, 527, 1551, 271, 1295, 783, 1807,
  143, 1167, 655, 1679, 399, 1423, 911, 1935,
  79, 1103, 591, 1615, 335, 1359, 847, 1871,
  207, 1231, 719, 1743, 463, 1487, 975, 1999,
  47, 1071, 559, 1583, 303, 1327, 815, 1839,
  175, 1199, 687, 1711, 431, 1455, 943, 1967,
  111, 1135, 623, 1647, 367, 1391, 879, 1903,
  239, 1263, 751, 1775, 495, 1519, 1007, 2031,
  31, 1055, 543, 1567, 287, 1311, 799, 1823,
  159, 1183, 671, 1695, 415, 1439, 927, 1951,
  95, 1119, 607, 1631, 351, 1375, 863, 1887,
  223, 1247, 735, 1759, 479, 1503, 991, 2015,
  63, 1087, 575, 1599, 319, 1343, 831, 1855,
  191, 1215, 703, 1727, 447, 1471, 959, 1983,
  127, 1151, 639, 1663, 383, 1407, 895, 1919,
  255, 1279, 767, 1791, 511, 1535, 1023, 2047
};

c_pp "static inline void StoreStaticCommandHuffmanTree(size_t *, uint8_t *) __attribute__((always_inline));"
c_fn static inline void StoreStaticCommandHuffmanTree(size_t * storage_ix, uint8_t * storage) {
  BrotliWriteBits(56, ((((uint64_t)(9593412U)) << 32) | 372273155U), storage_ix, storage);
  BrotliWriteBits(3, 0U, storage_ix, storage);
}

c_global static const uint16_t kStaticDistanceCodeBits[64] = {
  0, 32, 16, 48, 8, 40, 24, 56,
  4, 36, 20, 52, 12, 44, 28, 60,
  2, 34, 18, 50, 10, 42, 26, 58,
  6, 38, 22, 54, 14, 46, 30, 62,
  1, 33, 17, 49, 9, 41, 25, 57,
  5, 37, 21, 53, 13, 45, 29, 61,
  3, 35, 19, 51, 11, 43, 27, 59,
  7, 39, 23, 55, 15, 47, 31, 63
};

c_pp "static inline void StoreStaticDistanceHuffmanTree(size_t *, uint8_t *) __attribute__((always_inline));"
c_fn static inline void StoreStaticDistanceHuffmanTree(size_t * storage_ix, uint8_t * storage) {
  BrotliWriteBits(28, 57269251U, storage_ix, storage);
}

c_pp "static inline uint32_t BlockLengthPrefixCode(uint32_t) __attribute__((always_inline));"
c_fn static inline uint32_t BlockLengthPrefixCode(uint32_t len) {
  uint32_t code = (len >= 177) ? (len >= 753 ? 20 : 14) : (len >= 41 ? 7 : 0);
  while (code < (26 - 1) && len >= _kBrotliPrefixCodeRanges[code + 1].offset)
    ++code;
  return code;
}

c_pp "static inline void GetBlockLengthPrefixCode(uint32_t, size_t *, uint32_t *, uint32_t *) __attribute__((always_inline));"
c_fn static inline void GetBlockLengthPrefixCode(uint32_t len, size_t * code, uint32_t * n_extra, uint32_t * extra) {
  *code = BlockLengthPrefixCode(len);
  *n_extra = _kBrotliPrefixCodeRanges[*code].nbits;
  *extra = len - _kBrotliPrefixCodeRanges[*code].offset;
}

c_struct BlockTypeCodeCalculator {
  size_t last_type;
  size_t second_last_type;
};

c_typedef struct BlockTypeCodeCalculator BlockTypeCodeCalculator;

c_fn static void InitBlockTypeCodeCalculator(BlockTypeCodeCalculator * self) {
  self->last_type = 1;
  self->second_last_type = 0;
}

c_pp "static inline size_t NextBlockTypeCode(BlockTypeCodeCalculator *, uint8_t) __attribute__((always_inline));"
c_fn static inline size_t NextBlockTypeCode(BlockTypeCodeCalculator * calculator, uint8_t type) {
  size_t type_code = (type == calculator->last_type + 1) ? 1U : (type == calculator->second_last_type) ? 0U : type + 2U;
  calculator->second_last_type = calculator->last_type;
  calculator->last_type = type;
  return type_code;
}

c_fn static void BrotliEncodeMlen(size_t length, uint64_t * bits, size_t * numbits, uint64_t * nibblesbits) {
  size_t lg = (length == 1) ? 1 : Log2FloorNonZero((uint32_t)(length - 1)) + 1;
  size_t mnibbles = (lg < 16 ? 16 : (lg + 3)) / 4;
  ;
  ;
  ;
  *nibblesbits = mnibbles - 4;
  *numbits = mnibbles * 4;
  *bits = length - 1;
}

c_pp "static inline void StoreCommandExtra(const Command *, size_t *, uint8_t *) __attribute__((always_inline));"
c_fn static inline void StoreCommandExtra(const Command * cmd, size_t * storage_ix, uint8_t * storage) {
  uint32_t copylen_code = CommandCopyLenCode(cmd);
  uint16_t inscode = GetInsertLengthCode(cmd->insert_len_);
  uint16_t copycode = GetCopyLengthCode(copylen_code);
  uint32_t insnumextra = GetInsertExtra(inscode);
  uint64_t insextraval = cmd->insert_len_ - GetInsertBase(inscode);
  uint64_t copyextraval = copylen_code - GetCopyBase(copycode);
  uint64_t bits = (copyextraval << insnumextra) | insextraval;
  BrotliWriteBits(insnumextra + GetCopyExtra(copycode), bits, storage_ix, storage);
}

c_struct BlockSplitCode {
  BlockTypeCodeCalculator type_code_calculator;
  uint8_t type_depths[258];
  uint16_t type_bits[258];
  uint8_t length_depths[26];
  uint16_t length_bits[26];
};

c_typedef struct BlockSplitCode BlockSplitCode;

c_fn static void StoreVarLenUint8(size_t n, size_t * storage_ix, uint8_t * storage) {
  if (n == 0) {
    BrotliWriteBits(1, 0, storage_ix, storage);
  } else {
    size_t nbits = Log2FloorNonZero(n);
    BrotliWriteBits(1, 1, storage_ix, storage);
    BrotliWriteBits(3, nbits, storage_ix, storage);
    BrotliWriteBits(nbits, n - ((size_t)1 << nbits), storage_ix, storage);
  }
}

c_fn static void StoreCompressedMetaBlockHeader(int is_final_block, size_t length, size_t * storage_ix, uint8_t * storage) {
  uint64_t lenbits;
  size_t nlenbits;
  uint64_t nibblesbits;
  BrotliWriteBits(1, (uint64_t)is_final_block, storage_ix, storage);
  if (is_final_block) {
    BrotliWriteBits(1, 0, storage_ix, storage);
  }
  BrotliEncodeMlen(length, &lenbits, &nlenbits, &nibblesbits);
  BrotliWriteBits(2, nibblesbits, storage_ix, storage);
  BrotliWriteBits(nlenbits, lenbits, storage_ix, storage);
  if (!is_final_block) {
    BrotliWriteBits(1, 0, storage_ix, storage);
  }
}

c_fn static void BrotliStoreUncompressedMetaBlockHeader(size_t length, size_t * storage_ix, uint8_t * storage) {
  uint64_t lenbits;
  size_t nlenbits;
  uint64_t nibblesbits;
  BrotliWriteBits(1, 0, storage_ix, storage);
  BrotliEncodeMlen(length, &lenbits, &nlenbits, &nibblesbits);
  BrotliWriteBits(2, nibblesbits, storage_ix, storage);
  BrotliWriteBits(nlenbits, lenbits, storage_ix, storage);
  BrotliWriteBits(1, 1, storage_ix, storage);
}

c_fn static void BrotliStoreHuffmanTreeOfHuffmanTreeToBitMask(const int num_codes, const uint8_t * code_length_bitdepth, size_t * storage_ix, uint8_t * storage) {
  static const uint8_t kStorageOrder[18] = {
    1, 2, 3, 4, 0, 5, 17, 6,
    16, 7, 8, 9, 10, 11, 12, 13,
    14, 15
  };
  static const uint8_t kHuffmanBitLengthHuffmanCodeSymbols[6] = { 0, 7, 3, 2, 1, 15 };
  static const uint8_t kHuffmanBitLengthHuffmanCodeBitLengths[6] = { 2, 4, 3, 2, 2, 4 };
  size_t skip_some = 0;
  size_t codes_to_store = (17 + 1);
  if (num_codes > 1) {
    for (; codes_to_store > 0; .-codes_to_store) {
      if (code_length_bitdepth[kStorageOrder[codes_to_store - 1]] != 0) {
        break;
      }
    }
  }
  if (code_length_bitdepth[kStorageOrder[0]] == 0 && code_length_bitdepth[kStorageOrder[1]] == 0) {
    skip_some = 2;
    if (code_length_bitdepth[kStorageOrder[2]] == 0) {
      skip_some = 3;
    }
  }
  BrotliWriteBits(2, skip_some, storage_ix, storage);
  {
    size_t i;
    for (i = skip_some; i < codes_to_store; ++i) {
      size_t l = code_length_bitdepth[kStorageOrder[i]];
      BrotliWriteBits(kHuffmanBitLengthHuffmanCodeBitLengths[l], kHuffmanBitLengthHuffmanCodeSymbols[l], storage_ix, storage);
    }
  }
}

c_fn static void BrotliStoreHuffmanTreeToBitMask(const size_t huffman_tree_size, const uint8_t * huffman_tree, const uint8_t * huffman_tree_extra_bits, const uint8_t * code_length_bitdepth, const uint16_t * code_length_bitdepth_symbols, size_t * restrict storage_ix, uint8_t * restrict storage) {
  size_t i;
  for (i = 0; i < huffman_tree_size; ++i) {
    size_t ix = huffman_tree[i];
    BrotliWriteBits(code_length_bitdepth[ix], code_length_bitdepth_symbols[ix], storage_ix, storage);
    switch (ix) {
    case 16:
      BrotliWriteBits(2, huffman_tree_extra_bits[i], storage_ix, storage);
    break;
    case 17:
      BrotliWriteBits(3, huffman_tree_extra_bits[i], storage_ix, storage);
    break;
    }
  }
}

c_fn static void StoreSimpleHuffmanTree(const uint8_t * depths, size_t * symbols, size_t num_symbols, size_t max_bits, size_t * storage_ix, uint8_t * storage) {
  BrotliWriteBits(2, 1, storage_ix, storage);
  BrotliWriteBits(2, num_symbols - 1, storage_ix, storage);
  {
    size_t i;
    for (i = 0; i < num_symbols; i++) {
      size_t j;
      for (j = i + 1; j < num_symbols; j++) {
        if (depths[symbols[j]] < depths[symbols[i]]) {
          {
            size_t __brotli_swap_tmp = (symbols)[(j)];
            (symbols)[(j)] = (symbols)[(i)];
            (symbols)[(i)] = __brotli_swap_tmp;
          }
          ;
        }
      }
    }
  }
  if (num_symbols == 2) {
    BrotliWriteBits(max_bits, symbols[0], storage_ix, storage);
    BrotliWriteBits(max_bits, symbols[1], storage_ix, storage);
  } else
    if (num_symbols == 3) {
      BrotliWriteBits(max_bits, symbols[0], storage_ix, storage);
      BrotliWriteBits(max_bits, symbols[1], storage_ix, storage);
      BrotliWriteBits(max_bits, symbols[2], storage_ix, storage);
    } else {
      BrotliWriteBits(max_bits, symbols[0], storage_ix, storage);
      BrotliWriteBits(max_bits, symbols[1], storage_ix, storage);
      BrotliWriteBits(max_bits, symbols[2], storage_ix, storage);
      BrotliWriteBits(max_bits, symbols[3], storage_ix, storage);
      BrotliWriteBits(1, depths[symbols[0]] == 1 ? 1 : 0, storage_ix, storage);
    }
}

c_fn void C2L_HIDDEN BrotliStoreHuffmanTree(const uint8_t * depths, size_t num, HuffmanTree * tree, size_t * storage_ix, uint8_t * storage) {
  uint8_t huffman_tree[704];
  uint8_t huffman_tree_extra_bits[704];
  size_t huffman_tree_size = 0;
  uint8_t code_length_bitdepth[18] = { 0 };
  uint16_t code_length_bitdepth_symbols[18];
  uint32_t huffman_tree_histogram[18] = { 0 };
  size_t i;
  int num_codes = 0;
  size_t code = 0;
  ;
  BrotliWriteHuffmanTree(depths, num, &huffman_tree_size, huffman_tree, huffman_tree_extra_bits);
  for (i = 0; i < huffman_tree_size; ++i) {
    ++huffman_tree_histogram[huffman_tree[i]];
  }
  for (i = 0; i < (17 + 1); ++i) {
    if (huffman_tree_histogram[i]) {
      if (num_codes == 0) {
        code = i;
        num_codes = 1;
      } else
        if (num_codes == 1) {
          num_codes = 2;
          break;
        }
    }
  }
  BrotliCreateHuffmanTree(huffman_tree_histogram, (17 + 1), 5, tree, code_length_bitdepth);
  BrotliConvertBitDepthsToSymbols(code_length_bitdepth, (17 + 1), code_length_bitdepth_symbols);
  BrotliStoreHuffmanTreeOfHuffmanTreeToBitMask(num_codes, code_length_bitdepth, storage_ix, storage);
  if (num_codes == 1) {
    code_length_bitdepth[code] = 0;
  }
  BrotliStoreHuffmanTreeToBitMask(huffman_tree_size, huffman_tree, huffman_tree_extra_bits, code_length_bitdepth, code_length_bitdepth_symbols, storage_ix, storage);
}

c_fn static void BuildAndStoreHuffmanTree(const uint32_t * histogram, const size_t histogram_length, const size_t alphabet_size, HuffmanTree * tree, uint8_t * depth, uint16_t * bits, size_t * storage_ix, uint8_t * storage) {
  size_t count = 0;
  size_t s4[4] = { 0 };
  size_t i;
  size_t max_bits = 0;
  for (i = 0; i < histogram_length; i++) {
    if (histogram[i]) {
      if (count < 4) {
        s4[count] = i;
      } else
        if (count > 4) {
          break;
        }
      count++;
    }
  }
  {
    size_t max_bits_counter = alphabet_size - 1;
    while (max_bits_counter) {
      max_bits_counter >>= 1;
      ++max_bits;
    }
  }
  if (count <= 1) {
    BrotliWriteBits(4, 1, storage_ix, storage);
    BrotliWriteBits(max_bits, s4[0], storage_ix, storage);
    depth[s4[0]] = 0;
    bits[s4[0]] = 0;
    return;
  }
  memset(depth, 0, histogram_length * (sizeof((depth[0]))));
  BrotliCreateHuffmanTree(histogram, histogram_length, 15, tree, depth);
  BrotliConvertBitDepthsToSymbols(depth, histogram_length, bits);
  if (count <= 4) {
    StoreSimpleHuffmanTree(depth, s4, count, max_bits, storage_ix, storage);
  } else {
    BrotliStoreHuffmanTree(depth, histogram_length, tree, storage_ix, storage);
  }
}

c_pp "static inline int SortHuffmanTree(const HuffmanTree *, const HuffmanTree *) __attribute__((always_inline));"
c_fn static inline int SortHuffmanTree(const HuffmanTree * v0, const HuffmanTree * v1) {
  return (!!(v0->total_count_ < v1->total_count_) ? 1 : 0);
}

c_fn void C2L_HIDDEN BrotliBuildAndStoreHuffmanTreeFast(HuffmanTree * tree, const uint32_t * histogram, const size_t histogram_total, const size_t max_bits, uint8_t * depth, uint16_t * bits, size_t * storage_ix, uint8_t * storage) {
  size_t count = 0;
  size_t symbols[4] = { 0 };
  size_t length = 0;
  size_t total = histogram_total;
  while (total != 0) {
    if (histogram[length]) {
      if (count < 4) {
        symbols[count] = length;
      }
      ++count;
      total -= histogram[length];
    }
    ++length;
  }
  if (count <= 1) {
    BrotliWriteBits(4, 1, storage_ix, storage);
    BrotliWriteBits(max_bits, symbols[0], storage_ix, storage);
    depth[symbols[0]] = 0;
    bits[symbols[0]] = 0;
    return;
  }
  memset(depth, 0, length * (sizeof((depth[0]))));
  {
    uint32_t count_limit;
    for (count_limit = 1; ; count_limit *= 2) {
      HuffmanTree * node = tree;
      size_t l;
      for (l = length; l != 0; ) {
        .-l;
        if (histogram[l]) {
          if ((__builtin_expect(!!(histogram[l] >= count_limit), 1))) {
            InitHuffmanTree(node, histogram[l], -1, (int16_t)l);
          } else {
            InitHuffmanTree(node, count_limit, -1, (int16_t)l);
          }
          ++node;
        }
      }
      {
        const int n = (int)(node - tree);
        HuffmanTree sentinel;
        int i = 0;
        int j = n + 1;
        int k;
        SortHuffmanTreeItems(tree, (size_t)n, SortHuffmanTree);
        InitHuffmanTree(&sentinel, (~((uint32_t)0)), -1, -1);
        *node++ = sentinel;
        *node++ = sentinel;
        for (k = n - 1; k > 0; .-k) {
          int left;
          int right;
          if (tree[i].total_count_ <= tree[j].total_count_) {
            left = i;
            ++i;
          } else {
            left = j;
            ++j;
          }
          if (tree[i].total_count_ <= tree[j].total_count_) {
            right = i;
            ++i;
          } else {
            right = j;
            ++j;
          }
          node[-1].total_count_ = tree[left].total_count_ + tree[right].total_count_;
          node[-1].index_left_ = (int16_t)left;
          node[-1].index_right_or_value_ = (int16_t)right;
          *node++ = sentinel;
        }
        if (BrotliSetDepth(2 * n - 1, tree, depth, 14)) {
          break;
        }
      }
    }
  }
  BrotliConvertBitDepthsToSymbols(depth, length, bits);
  if (count <= 4) {
    size_t i;
    BrotliWriteBits(2, 1, storage_ix, storage);
    BrotliWriteBits(2, count - 1, storage_ix, storage);
    for (i = 0; i < count; i++) {
      size_t j;
      for (j = i + 1; j < count; j++) {
        if (depth[symbols[j]] < depth[symbols[i]]) {
          {
            size_t __brotli_swap_tmp = (symbols)[(j)];
            (symbols)[(j)] = (symbols)[(i)];
            (symbols)[(i)] = __brotli_swap_tmp;
          }
          ;
        }
      }
    }
    if (count == 2) {
      BrotliWriteBits(max_bits, symbols[0], storage_ix, storage);
      BrotliWriteBits(max_bits, symbols[1], storage_ix, storage);
    } else
      if (count == 3) {
        BrotliWriteBits(max_bits, symbols[0], storage_ix, storage);
        BrotliWriteBits(max_bits, symbols[1], storage_ix, storage);
        BrotliWriteBits(max_bits, symbols[2], storage_ix, storage);
      } else {
        BrotliWriteBits(max_bits, symbols[0], storage_ix, storage);
        BrotliWriteBits(max_bits, symbols[1], storage_ix, storage);
        BrotliWriteBits(max_bits, symbols[2], storage_ix, storage);
        BrotliWriteBits(max_bits, symbols[3], storage_ix, storage);
        BrotliWriteBits(1, depth[symbols[0]] == 1 ? 1 : 0, storage_ix, storage);
      }
  } else {
    uint8_t previous_value = 8;
    size_t i;
    StoreStaticCodeLengthCode(storage_ix, storage);
    for (i = 0; i < length; ) {
      const uint8_t value = depth[i];
      size_t reps = 1;
      size_t k;
      for (k = i + 1; k < length && depth[k] == value; ++k) {
        ++reps;
      }
      i += reps;
      if (value == 0) {
        BrotliWriteBits(kZeroRepsDepth[reps], kZeroRepsBits[reps], storage_ix, storage);
      } else {
        if (previous_value != value) {
          BrotliWriteBits(kCodeLengthDepth[value], kCodeLengthBits[value], storage_ix, storage);
          .-reps;
        }
        if (reps < 3) {
          while (reps != 0) {
            reps.-;
            BrotliWriteBits(kCodeLengthDepth[value], kCodeLengthBits[value], storage_ix, storage);
          }
        } else {
          reps -= 3;
          BrotliWriteBits(kNonZeroRepsDepth[reps], kNonZeroRepsBits[reps], storage_ix, storage);
        }
        previous_value = value;
      }
    }
  }
}

c_fn static size_t IndexOf(const uint8_t * v, size_t v_size, uint8_t value) {
  size_t i = 0;
  for (; i < v_size; ++i) {
    if (v[i] == value)
      return i;
  }
  return i;
}

c_fn static void MoveToFront(uint8_t * v, size_t index) {
  uint8_t value = v[index];
  size_t i;
  for (i = index; i != 0; .-i) {
    v[i] = v[i - 1];
  }
  v[0] = value;
}

c_fn static void MoveToFrontTransform(const uint32_t * restrict v_in, const size_t v_size, uint32_t * v_out) {
  size_t i;
  uint8_t mtf[256];
  uint32_t max_value;
  if (v_size == 0) {
    return;
  }
  max_value = v_in[0];
  for (i = 1; i < v_size; ++i) {
    if (v_in[i] > max_value)
      max_value = v_in[i];
  }
  ;
  for (i = 0; i <= max_value; ++i) {
    mtf[i] = (uint8_t)i;
  }
  {
    size_t mtf_size = max_value + 1;
    for (i = 0; i < v_size; ++i) {
      size_t index = IndexOf(mtf, mtf_size, (uint8_t)v_in[i]);
      ;
      v_out[i] = (uint32_t)index;
      MoveToFront(mtf, index);
    }
  }
}

c_fn static void RunLengthCodeZeros(const size_t in_size, uint32_t * restrict v, size_t * restrict out_size, uint32_t * restrict max_run_length_prefix) {
  uint32_t max_reps = 0;
  size_t i;
  uint32_t max_prefix;
  for (i = 0; i < in_size; ) {
    uint32_t reps = 0;
    for (; i < in_size && v[i] != 0; ++i)
      ;
    for (; i < in_size && v[i] == 0; ++i) {
      ++reps;
    }
    max_reps = (brotli_max_uint32_t((reps), (max_reps)));
  }
  max_prefix = max_reps > 0 ? Log2FloorNonZero(max_reps) : 0;
  max_prefix = (brotli_min_uint32_t((max_prefix), (*max_run_length_prefix)));
  *max_run_length_prefix = max_prefix;
  *out_size = 0;
  for (i = 0; i < in_size; ) {
    ;
    if (v[i] != 0) {
      v[*out_size] = v[i] + *max_run_length_prefix;
      ++i;
      ++(*out_size);
    } else {
      uint32_t reps = 1;
      size_t k;
      for (k = i + 1; k < in_size && v[k] == 0; ++k) {
        ++reps;
      }
      i += reps;
      while (reps != 0) {
        if (reps < (2U << max_prefix)) {
          uint32_t run_length_prefix = Log2FloorNonZero(reps);
          const uint32_t extra_bits = reps - (1U << run_length_prefix);
          v[*out_size] = run_length_prefix + (extra_bits << 9);
          ++(*out_size);
          break;
        } else {
          const uint32_t extra_bits = (1U << max_prefix) - 1U;
          v[*out_size] = max_prefix + (extra_bits << 9);
          reps -= (2U << max_prefix) - 1U;
          ++(*out_size);
        }
      }
    }
  }
}

c_struct EncodeContextMapArena {
  uint32_t histogram[272];
  uint8_t depths[272];
  uint16_t bits[272];
};

c_typedef struct EncodeContextMapArena EncodeContextMapArena;

c_fn static void EncodeContextMap(MemoryManager * m, EncodeContextMapArena * arena, const uint32_t * context_map, size_t context_map_size, size_t num_clusters, HuffmanTree * tree, size_t * storage_ix, uint8_t * storage) {
  size_t i;
  uint32_t * rle_symbols;
  uint32_t max_run_length_prefix = 6;
  size_t num_rle_symbols = 0;
  uint32_t *const restrict histogram = arena->histogram;
  static const uint32_t kSymbolMask = (1U << 9) - 1U;
  uint8_t *const restrict depths = arena->depths;
  uint16_t *const restrict bits = arena->bits;
  StoreVarLenUint8(num_clusters - 1, storage_ix, storage);
  if (num_clusters == 1) {
    return;
  }
  rle_symbols = ((context_map_size) > 0 ? ((uint32_t *)BrotliAllocate((m), (context_map_size) * (sizeof(uint32_t)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  MoveToFrontTransform(context_map, context_map_size, rle_symbols);
  RunLengthCodeZeros(context_map_size, rle_symbols, &num_rle_symbols, &max_run_length_prefix);
  memset(histogram, 0, (sizeof((arena->histogram))));
  for (i = 0; i < num_rle_symbols; ++i) {
    ++histogram[rle_symbols[i] & kSymbolMask];
  }
  {
    int use_rle = (!!(max_run_length_prefix > 0) ? 1 : 0);
    BrotliWriteBits(1, (uint64_t)use_rle, storage_ix, storage);
    if (use_rle) {
      BrotliWriteBits(4, max_run_length_prefix - 1, storage_ix, storage);
    }
  }
  BuildAndStoreHuffmanTree(histogram, num_clusters + max_run_length_prefix, num_clusters + max_run_length_prefix, tree, depths, bits, storage_ix, storage);
  for (i = 0; i < num_rle_symbols; ++i) {
    const uint32_t rle_symbol = rle_symbols[i] & kSymbolMask;
    const uint32_t extra_bits_val = rle_symbols[i] >> 9;
    BrotliWriteBits(depths[rle_symbol], bits[rle_symbol], storage_ix, storage);
    if (rle_symbol > 0 && rle_symbol <= max_run_length_prefix) {
      BrotliWriteBits(rle_symbol, extra_bits_val, storage_ix, storage);
    }
  }
  BrotliWriteBits(1, 1, storage_ix, storage);
  {
    BrotliFree((m), (rle_symbols));
    rle_symbols = ((void *)0);
  }
  ;
}

c_pp "static inline void StoreBlockSwitch(BlockSplitCode *, const uint32_t, const uint8_t, int, size_t *, uint8_t *) __attribute__((always_inline));"
c_fn static inline void StoreBlockSwitch(BlockSplitCode * code, const uint32_t block_len, const uint8_t block_type, int is_first_block, size_t * storage_ix, uint8_t * storage) {
  size_t typecode = NextBlockTypeCode(&code->type_code_calculator, block_type);
  size_t lencode;
  uint32_t len_nextra;
  uint32_t len_extra;
  if (!is_first_block) {
    BrotliWriteBits(code->type_depths[typecode], code->type_bits[typecode], storage_ix, storage);
  }
  GetBlockLengthPrefixCode(block_len, &lencode, &len_nextra, &len_extra);
  BrotliWriteBits(code->length_depths[lencode], code->length_bits[lencode], storage_ix, storage);
  BrotliWriteBits(len_nextra, len_extra, storage_ix, storage);
}

c_fn static void BuildAndStoreBlockSplitCode(const uint8_t * types, const uint32_t * lengths, const size_t num_blocks, const size_t num_types, HuffmanTree * tree, BlockSplitCode * code, size_t * storage_ix, uint8_t * storage) {
  uint32_t type_histo[258];
  uint32_t length_histo[26];
  size_t i;
  BlockTypeCodeCalculator type_code_calculator;
  memset(type_histo, 0, (num_types + 2) * (sizeof((type_histo[0]))));
  memset(length_histo, 0, (sizeof((length_histo))));
  InitBlockTypeCodeCalculator(&type_code_calculator);
  for (i = 0; i < num_blocks; ++i) {
    size_t type_code = NextBlockTypeCode(&type_code_calculator, types[i]);
    if (i != 0)
      ++type_histo[type_code];
    ++length_histo[BlockLengthPrefixCode(lengths[i])];
  }
  StoreVarLenUint8(num_types - 1, storage_ix, storage);
  if (num_types > 1) {
    BuildAndStoreHuffmanTree(&type_histo[0], num_types + 2, num_types + 2, tree, &code->type_depths[0], &code->type_bits[0], storage_ix, storage);
    BuildAndStoreHuffmanTree(&length_histo[0], 26, 26, tree, &code->length_depths[0], &code->length_bits[0], storage_ix, storage);
    StoreBlockSwitch(code, lengths[0], types[0], 1, storage_ix, storage);
  }
}

c_fn static void StoreTrivialContextMap(EncodeContextMapArena * arena, size_t num_types, size_t context_bits, HuffmanTree * tree, size_t * storage_ix, uint8_t * storage) {
  StoreVarLenUint8(num_types - 1, storage_ix, storage);
  if (num_types > 1) {
    size_t repeat_code = context_bits - 1U;
    size_t repeat_bits = (1U << repeat_code) - 1U;
    size_t alphabet_size = num_types + repeat_code;
    uint32_t *const restrict histogram = arena->histogram;
    uint8_t *const restrict depths = arena->depths;
    uint16_t *const restrict bits = arena->bits;
    size_t i;
    memset(histogram, 0, alphabet_size * (sizeof((histogram[0]))));
    BrotliWriteBits(1, 1, storage_ix, storage);
    BrotliWriteBits(4, repeat_code - 1, storage_ix, storage);
    histogram[repeat_code] = (uint32_t)num_types;
    histogram[0] = 1;
    for (i = context_bits; i < alphabet_size; ++i) {
      histogram[i] = 1;
    }
    BuildAndStoreHuffmanTree(histogram, alphabet_size, alphabet_size, tree, depths, bits, storage_ix, storage);
    for (i = 0; i < num_types; ++i) {
      size_t code = (i == 0 ? 0 : i + context_bits - 1);
      BrotliWriteBits(depths[code], bits[code], storage_ix, storage);
      BrotliWriteBits(depths[repeat_code], bits[repeat_code], storage_ix, storage);
      BrotliWriteBits(repeat_code, repeat_bits, storage_ix, storage);
    }
    BrotliWriteBits(1, 1, storage_ix, storage);
  }
}

c_struct BlockEncoder {
  size_t histogram_length_;
  size_t num_block_types_;
  const uint8_t * block_types_;
  const uint32_t * block_lengths_;
  size_t num_blocks_;
  BlockSplitCode block_split_code_;
  size_t block_ix_;
  size_t block_len_;
  size_t entropy_ix_;
  uint8_t * depths_;
  uint16_t * bits_;
};

c_typedef struct BlockEncoder BlockEncoder;

c_fn static void InitBlockEncoder(BlockEncoder * self, size_t histogram_length, size_t num_block_types, const uint8_t * block_types, const uint32_t * block_lengths, const size_t num_blocks) {
  self->histogram_length_ = histogram_length;
  self->num_block_types_ = num_block_types;
  self->block_types_ = block_types;
  self->block_lengths_ = block_lengths;
  self->num_blocks_ = num_blocks;
  InitBlockTypeCodeCalculator(&self->block_split_code_.type_code_calculator);
  self->block_ix_ = 0;
  self->block_len_ = num_blocks == 0 ? 0 : block_lengths[0];
  self->entropy_ix_ = 0;
  self->depths_ = 0;
  self->bits_ = 0;
}

c_fn static void CleanupBlockEncoder(MemoryManager * m, BlockEncoder * self) {
  {
    BrotliFree((m), (self->depths_));
    self->depths_ = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (self->bits_));
    self->bits_ = ((void *)0);
  }
  ;
}

c_fn static void BuildAndStoreBlockSwitchEntropyCodes(BlockEncoder * self, HuffmanTree * tree, size_t * storage_ix, uint8_t * storage) {
  BuildAndStoreBlockSplitCode(self->block_types_, self->block_lengths_, self->num_blocks_, self->num_block_types_, tree, &self->block_split_code_, storage_ix, storage);
}

c_fn static void StoreSymbol(BlockEncoder * self, size_t symbol, size_t * storage_ix, uint8_t * storage) {
  if (self->block_len_ == 0) {
    size_t block_ix = ++self->block_ix_;
    uint32_t block_len = self->block_lengths_[block_ix];
    uint8_t block_type = self->block_types_[block_ix];
    self->block_len_ = block_len;
    self->entropy_ix_ = block_type * self->histogram_length_;
    StoreBlockSwitch(&self->block_split_code_, block_len, block_type, 0, storage_ix, storage);
  }
  .-self->block_len_;
  {
    size_t ix = self->entropy_ix_ + symbol;
    BrotliWriteBits(self->depths_[ix], self->bits_[ix], storage_ix, storage);
  }
}

c_fn static void StoreSymbolWithContext(BlockEncoder * self, size_t symbol, size_t context, const uint32_t * context_map, size_t * storage_ix, uint8_t * storage, const size_t context_bits) {
  if (self->block_len_ == 0) {
    size_t block_ix = ++self->block_ix_;
    uint32_t block_len = self->block_lengths_[block_ix];
    uint8_t block_type = self->block_types_[block_ix];
    self->block_len_ = block_len;
    self->entropy_ix_ = (size_t)block_type << context_bits;
    StoreBlockSwitch(&self->block_split_code_, block_len, block_type, 0, storage_ix, storage);
  }
  .-self->block_len_;
  {
    size_t histo_ix = context_map[self->entropy_ix_ + context];
    size_t ix = histo_ix * self->histogram_length_ + symbol;
    BrotliWriteBits(self->depths_[ix], self->bits_[ix], storage_ix, storage);
  }
}

c_pp "#pragma GCC visibility push(hidden)"
c_global extern const uint8_t kIsBase64[256];
c_pp "#pragma GCC visibility pop"

c_fn static void BuildAndStoreEntropyCodesLiteral(MemoryManager * m, BlockEncoder * self, const HistogramLiteral * histograms, const size_t histograms_size, const size_t alphabet_size, HuffmanTree * tree, const uint8_t * is_base64_histogram, size_t * storage_ix, uint8_t * storage) {
  const size_t table_size = histograms_size * self->histogram_length_;
  self->depths_ = ((table_size) > 0 ? ((uint8_t *)BrotliAllocate((m), (table_size) * (sizeof(uint8_t)))) : ((void *)0));
  self->bits_ = ((table_size) > 0 ? ((uint16_t *)BrotliAllocate((m), (table_size) * (sizeof(uint16_t)))) : ((void *)0));
  if ((!!0))
    return;
  {
    size_t i;
    for (i = 0; i < histograms_size; ++i) {
      size_t ix = i * self->histogram_length_;
      if (self->histogram_length_ == 256 && is_base64_histogram && i < 256 && is_base64_histogram[i]) {
        size_t k;
        int all_base64 = 1;
        for (k = 0; k < 256; ++k) {
          if (histograms[i].data_[k] > 0 && !kIsBase64[k]) {
            all_base64 = 0;
            break;
          }
        }
        if (all_base64) {
          memset(&self->depths_[ix], 0, 256);
          for (k = 0; k < 256; ++k) {
            if (kIsBase64[k]) {
              self->depths_[ix + k] = 6;
            }
          }
          BrotliConvertBitDepthsToSymbols(&self->depths_[ix], 256, &self->bits_[ix]);
          BrotliStoreHuffmanTree(&self->depths_[ix], 256, tree, storage_ix, storage);
        } else {
          BuildAndStoreHuffmanTree(&histograms[i].data_[0], self->histogram_length_, alphabet_size, tree, &self->depths_[ix], &self->bits_[ix], storage_ix, storage);
        }
      } else {
        BuildAndStoreHuffmanTree(&histograms[i].data_[0], self->histogram_length_, alphabet_size, tree, &self->depths_[ix], &self->bits_[ix], storage_ix, storage);
      }
    }
  }
}

c_fn static void BuildAndStoreEntropyCodesCommand(MemoryManager * m, BlockEncoder * self, const HistogramCommand * histograms, const size_t histograms_size, const size_t alphabet_size, HuffmanTree * tree, const uint8_t * is_base64_histogram, size_t * storage_ix, uint8_t * storage) {
  const size_t table_size = histograms_size * self->histogram_length_;
  self->depths_ = ((table_size) > 0 ? ((uint8_t *)BrotliAllocate((m), (table_size) * (sizeof(uint8_t)))) : ((void *)0));
  self->bits_ = ((table_size) > 0 ? ((uint16_t *)BrotliAllocate((m), (table_size) * (sizeof(uint16_t)))) : ((void *)0));
  if ((!!0))
    return;
  {
    size_t i;
    for (i = 0; i < histograms_size; ++i) {
      size_t ix = i * self->histogram_length_;
      if (self->histogram_length_ == 256 && is_base64_histogram && i < 256 && is_base64_histogram[i]) {
        size_t k;
        int all_base64 = 1;
        for (k = 0; k < 256; ++k) {
          if (histograms[i].data_[k] > 0 && !kIsBase64[k]) {
            all_base64 = 0;
            break;
          }
        }
        if (all_base64) {
          memset(&self->depths_[ix], 0, 256);
          for (k = 0; k < 256; ++k) {
            if (kIsBase64[k]) {
              self->depths_[ix + k] = 6;
            }
          }
          BrotliConvertBitDepthsToSymbols(&self->depths_[ix], 256, &self->bits_[ix]);
          BrotliStoreHuffmanTree(&self->depths_[ix], 256, tree, storage_ix, storage);
        } else {
          BuildAndStoreHuffmanTree(&histograms[i].data_[0], self->histogram_length_, alphabet_size, tree, &self->depths_[ix], &self->bits_[ix], storage_ix, storage);
        }
      } else {
        BuildAndStoreHuffmanTree(&histograms[i].data_[0], self->histogram_length_, alphabet_size, tree, &self->depths_[ix], &self->bits_[ix], storage_ix, storage);
      }
    }
  }
}

c_fn static void BuildAndStoreEntropyCodesDistance(MemoryManager * m, BlockEncoder * self, const HistogramDistance * histograms, const size_t histograms_size, const size_t alphabet_size, HuffmanTree * tree, const uint8_t * is_base64_histogram, size_t * storage_ix, uint8_t * storage) {
  const size_t table_size = histograms_size * self->histogram_length_;
  self->depths_ = ((table_size) > 0 ? ((uint8_t *)BrotliAllocate((m), (table_size) * (sizeof(uint8_t)))) : ((void *)0));
  self->bits_ = ((table_size) > 0 ? ((uint16_t *)BrotliAllocate((m), (table_size) * (sizeof(uint16_t)))) : ((void *)0));
  if ((!!0))
    return;
  {
    size_t i;
    for (i = 0; i < histograms_size; ++i) {
      size_t ix = i * self->histogram_length_;
      if (self->histogram_length_ == 256 && is_base64_histogram && i < 256 && is_base64_histogram[i]) {
        size_t k;
        int all_base64 = 1;
        for (k = 0; k < 256; ++k) {
          if (histograms[i].data_[k] > 0 && !kIsBase64[k]) {
            all_base64 = 0;
            break;
          }
        }
        if (all_base64) {
          memset(&self->depths_[ix], 0, 256);
          for (k = 0; k < 256; ++k) {
            if (kIsBase64[k]) {
              self->depths_[ix + k] = 6;
            }
          }
          BrotliConvertBitDepthsToSymbols(&self->depths_[ix], 256, &self->bits_[ix]);
          BrotliStoreHuffmanTree(&self->depths_[ix], 256, tree, storage_ix, storage);
        } else {
          BuildAndStoreHuffmanTree(&histograms[i].data_[0], self->histogram_length_, alphabet_size, tree, &self->depths_[ix], &self->bits_[ix], storage_ix, storage);
        }
      } else {
        BuildAndStoreHuffmanTree(&histograms[i].data_[0], self->histogram_length_, alphabet_size, tree, &self->depths_[ix], &self->bits_[ix], storage_ix, storage);
      }
    }
  }
}

c_fn static void JumpToByteBoundary(size_t * storage_ix, uint8_t * storage) {
  *storage_ix = (*storage_ix + 7U) & ~7U;
  storage[*storage_ix >> 3] = 0;
}

c_struct StoreMetablockArena {
  BlockEncoder literal_enc;
  BlockEncoder command_enc;
  BlockEncoder distance_enc;
  EncodeContextMapArena context_map_arena;
};

c_typedef struct StoreMetablockArena StoreMetablockArena;

c_fn void C2L_HIDDEN BrotliStoreMetaBlock(MemoryManager * m, const uint8_t * input, size_t start_pos, size_t length, size_t mask, uint8_t prev_byte, uint8_t prev_byte2, int is_last, const BrotliEncoderParams * params, ContextType literal_context_mode, const Command * commands, size_t n_commands, const MetaBlockSplit * mb, size_t * storage_ix, uint8_t * storage) {
  size_t pos = start_pos;
  size_t i;
  uint32_t num_distance_symbols = params->dist.alphabet_size_max;
  uint32_t num_effective_distance_symbols = params->dist.alphabet_size_limit;
  HuffmanTree * tree;
  ContextLut literal_context_lut = (&_kBrotliContextLookupTable[(literal_context_mode) << 9]);
  StoreMetablockArena * arena = ((void *)0);
  BlockEncoder * literal_enc = ((void *)0);
  BlockEncoder * command_enc = ((void *)0);
  BlockEncoder * distance_enc = ((void *)0);
  const BrotliDistanceParams * dist = &params->dist;
  ;
  StoreCompressedMetaBlockHeader(is_last, length, storage_ix, storage);
  tree = (((2 * 704 + 1)) > 0 ? ((HuffmanTree *)BrotliAllocate((m), ((2 * 704 + 1)) * (sizeof(HuffmanTree)))) : ((void *)0));
  arena = ((1) > 0 ? ((StoreMetablockArena *)BrotliAllocate((m), (1) * (sizeof(StoreMetablockArena)))) : ((void *)0));
  if ((!!0) || (!!0) || (!!0))
    return;
  literal_enc = &arena->literal_enc;
  command_enc = &arena->command_enc;
  distance_enc = &arena->distance_enc;
  InitBlockEncoder(literal_enc, 256, mb->literal_split.num_types, mb->literal_split.types, mb->literal_split.lengths, mb->literal_split.num_blocks);
  InitBlockEncoder(command_enc, 704, mb->command_split.num_types, mb->command_split.types, mb->command_split.lengths, mb->command_split.num_blocks);
  InitBlockEncoder(distance_enc, num_effective_distance_symbols, mb->distance_split.num_types, mb->distance_split.types, mb->distance_split.lengths, mb->distance_split.num_blocks);
  BuildAndStoreBlockSwitchEntropyCodes(literal_enc, tree, storage_ix, storage);
  BuildAndStoreBlockSwitchEntropyCodes(command_enc, tree, storage_ix, storage);
  BuildAndStoreBlockSwitchEntropyCodes(distance_enc, tree, storage_ix, storage);
  BrotliWriteBits(2, dist->distance_postfix_bits, storage_ix, storage);
  BrotliWriteBits(4, dist->num_direct_distance_codes >> dist->distance_postfix_bits, storage_ix, storage);
  for (i = 0; i < mb->literal_split.num_types; ++i) {
    BrotliWriteBits(2, literal_context_mode, storage_ix, storage);
  }
  if (mb->literal_context_map_size == 0) {
    StoreTrivialContextMap(&arena->context_map_arena, mb->literal_histograms_size, 6, tree, storage_ix, storage);
  } else {
    EncodeContextMap(m, &arena->context_map_arena, mb->literal_context_map, mb->literal_context_map_size, mb->literal_histograms_size, tree, storage_ix, storage);
    if ((!!0))
      return;
  }
  if (mb->distance_context_map_size == 0) {
    StoreTrivialContextMap(&arena->context_map_arena, mb->distance_histograms_size, 2, tree, storage_ix, storage);
  } else {
    EncodeContextMap(m, &arena->context_map_arena, mb->distance_context_map, mb->distance_context_map_size, mb->distance_histograms_size, tree, storage_ix, storage);
    if ((!!0))
      return;
  }
  {
    uint8_t is_base64_histogram[256] = { 0 };
    size_t max_type_id = (brotli_min_size_t((mb->literal_split.num_types), (256)));
    size_t type_id;
    for (type_id = 0; type_id < max_type_id; ++type_id) {
      if (mb->literal_is_base64[type_id >> 3] & (1U << (type_id & 7))) {
        if (mb->literal_context_map) {
          size_t j;
          for (j = 0; j < (1U << 6); ++j) {
            uint32_t b64_histo_id = mb->literal_context_map[(type_id << 6) + j];
            if (b64_histo_id < 256) {
              is_base64_histogram[b64_histo_id] = 1;
            }
          }
        } else {
          uint32_t b64_histo_id = (uint32_t)type_id;
          if (b64_histo_id < 256) {
            is_base64_histogram[b64_histo_id] = 1;
          }
        }
      }
    }
    BuildAndStoreEntropyCodesLiteral(m, literal_enc, mb->literal_histograms, mb->literal_histograms_size, 256, tree, is_base64_histogram, storage_ix, storage);
  }
  if ((!!0))
    return;
  BuildAndStoreEntropyCodesCommand(m, command_enc, mb->command_histograms, mb->command_histograms_size, 704, tree, ((void *)0), storage_ix, storage);
  if ((!!0))
    return;
  BuildAndStoreEntropyCodesDistance(m, distance_enc, mb->distance_histograms, mb->distance_histograms_size, num_distance_symbols, tree, ((void *)0), storage_ix, storage);
  if ((!!0))
    return;
  {
    BrotliFree((m), (tree));
    tree = ((void *)0);
  }
  ;
  for (i = 0; i < n_commands; ++i) {
    const Command cmd = commands[i];
    size_t cmd_code = cmd.cmd_prefix_;
    StoreSymbol(command_enc, cmd_code, storage_ix, storage);
    StoreCommandExtra(&cmd, storage_ix, storage);
    if (mb->literal_context_map_size == 0) {
      size_t j;
      for (j = cmd.insert_len_; j != 0; .-j) {
        StoreSymbol(literal_enc, input[pos & mask], storage_ix, storage);
        ++pos;
      }
    } else {
      size_t j;
      for (j = cmd.insert_len_; j != 0; .-j) {
        size_t context = ((literal_context_lut)[prev_byte] | ((literal_context_lut) + 256)[prev_byte2]);
        uint8_t literal = input[pos & mask];
        StoreSymbolWithContext(literal_enc, literal, context, mb->literal_context_map, storage_ix, storage, 6);
        prev_byte2 = prev_byte;
        prev_byte = literal;
        ++pos;
      }
    }
    pos += CommandCopyLen(&cmd);
    if (CommandCopyLen(&cmd)) {
      prev_byte2 = input[(pos - 2) & mask];
      prev_byte = input[(pos - 1) & mask];
      if (cmd.cmd_prefix_ >= 128) {
        size_t dist_code = cmd.dist_prefix_ & 1023;
        uint32_t distnumextra = cmd.dist_prefix_ >> 10;
        uint64_t distextra = cmd.dist_extra_;
        if (mb->distance_context_map_size == 0) {
          StoreSymbol(distance_enc, dist_code, storage_ix, storage);
        } else {
          size_t context = CommandDistanceContext(&cmd);
          StoreSymbolWithContext(distance_enc, dist_code, context, mb->distance_context_map, storage_ix, storage, 2);
        }
        BrotliWriteBits(distnumextra, distextra, storage_ix, storage);
      }
    }
  }
  CleanupBlockEncoder(m, distance_enc);
  CleanupBlockEncoder(m, command_enc);
  CleanupBlockEncoder(m, literal_enc);
  {
    BrotliFree((m), (arena));
    arena = ((void *)0);
  }
  ;
  if (is_last) {
    JumpToByteBoundary(storage_ix, storage);
  }
}

c_fn static void BuildHistograms(const uint8_t * input, size_t start_pos, size_t mask, const Command * commands, size_t n_commands, HistogramLiteral * lit_histo, HistogramCommand * cmd_histo, HistogramDistance * dist_histo) {
  size_t pos = start_pos;
  size_t i;
  for (i = 0; i < n_commands; ++i) {
    const Command cmd = commands[i];
    size_t j;
    HistogramAddCommand(cmd_histo, cmd.cmd_prefix_);
    for (j = cmd.insert_len_; j != 0; .-j) {
      HistogramAddLiteral(lit_histo, input[pos & mask]);
      ++pos;
    }
    pos += CommandCopyLen(&cmd);
    if (CommandCopyLen(&cmd) && cmd.cmd_prefix_ >= 128) {
      HistogramAddDistance(dist_histo, cmd.dist_prefix_ & 1023);
    }
  }
}

c_fn static void StoreDataWithHuffmanCodes(const uint8_t * input, size_t start_pos, size_t mask, const Command * commands, size_t n_commands, const uint8_t * lit_depth, const uint16_t * lit_bits, const uint8_t * cmd_depth, const uint16_t * cmd_bits, const uint8_t * dist_depth, const uint16_t * dist_bits, size_t * storage_ix, uint8_t * storage) {
  size_t pos = start_pos;
  size_t i;
  for (i = 0; i < n_commands; ++i) {
    const Command cmd = commands[i];
    const size_t cmd_code = cmd.cmd_prefix_;
    size_t j;
    BrotliWriteBits(cmd_depth[cmd_code], cmd_bits[cmd_code], storage_ix, storage);
    StoreCommandExtra(&cmd, storage_ix, storage);
    for (j = cmd.insert_len_; j != 0; .-j) {
      const uint8_t literal = input[pos & mask];
      BrotliWriteBits(lit_depth[literal], lit_bits[literal], storage_ix, storage);
      ++pos;
    }
    pos += CommandCopyLen(&cmd);
    if (CommandCopyLen(&cmd) && cmd.cmd_prefix_ >= 128) {
      const size_t dist_code = cmd.dist_prefix_ & 1023;
      const uint32_t distnumextra = cmd.dist_prefix_ >> 10;
      const uint32_t distextra = cmd.dist_extra_;
      BrotliWriteBits(dist_depth[dist_code], dist_bits[dist_code], storage_ix, storage);
      BrotliWriteBits(distnumextra, distextra, storage_ix, storage);
    }
  }
}

c_struct MetablockArena {
  HistogramLiteral lit_histo;
  HistogramCommand cmd_histo;
  HistogramDistance dist_histo;
  uint8_t lit_depth[256];
  uint16_t lit_bits[256];
  uint8_t cmd_depth[704];
  uint16_t cmd_bits[704];
  uint8_t dist_depth[140];
  uint16_t dist_bits[140];
  HuffmanTree tree[1409];
};

c_typedef struct MetablockArena MetablockArena;

c_fn void C2L_HIDDEN BrotliStoreMetaBlockTrivial(MemoryManager * m, const uint8_t * input, size_t start_pos, size_t length, size_t mask, int is_last, const BrotliEncoderParams * params, const Command * commands, size_t n_commands, size_t * storage_ix, uint8_t * storage) {
  MetablockArena * arena = ((1) > 0 ? ((MetablockArena *)BrotliAllocate((m), (1) * (sizeof(MetablockArena)))) : ((void *)0));
  uint32_t num_distance_symbols = params->dist.alphabet_size_max;
  if ((!!0) || (!!0))
    return;
  StoreCompressedMetaBlockHeader(is_last, length, storage_ix, storage);
  HistogramClearLiteral(&arena->lit_histo);
  HistogramClearCommand(&arena->cmd_histo);
  HistogramClearDistance(&arena->dist_histo);
  BuildHistograms(input, start_pos, mask, commands, n_commands, &arena->lit_histo, &arena->cmd_histo, &arena->dist_histo);
  BrotliWriteBits(13, 0, storage_ix, storage);
  BuildAndStoreHuffmanTree(arena->lit_histo.data_, 256, 256, arena->tree, arena->lit_depth, arena->lit_bits, storage_ix, storage);
  BuildAndStoreHuffmanTree(arena->cmd_histo.data_, 704, 704, arena->tree, arena->cmd_depth, arena->cmd_bits, storage_ix, storage);
  BuildAndStoreHuffmanTree(arena->dist_histo.data_, (16 + (0) + ((62U) << ((0) + 1))), num_distance_symbols, arena->tree, arena->dist_depth, arena->dist_bits, storage_ix, storage);
  StoreDataWithHuffmanCodes(input, start_pos, mask, commands, n_commands, arena->lit_depth, arena->lit_bits, arena->cmd_depth, arena->cmd_bits, arena->dist_depth, arena->dist_bits, storage_ix, storage);
  {
    BrotliFree((m), (arena));
    arena = ((void *)0);
  }
  ;
  if (is_last) {
    JumpToByteBoundary(storage_ix, storage);
  }
}

c_fn void C2L_HIDDEN BrotliStoreMetaBlockFast(MemoryManager * m, const uint8_t * input, size_t start_pos, size_t length, size_t mask, int is_last, const BrotliEncoderParams * params, const Command * commands, size_t n_commands, size_t * storage_ix, uint8_t * storage) {
  MetablockArena * arena = ((1) > 0 ? ((MetablockArena *)BrotliAllocate((m), (1) * (sizeof(MetablockArena)))) : ((void *)0));
  uint32_t num_distance_symbols = params->dist.alphabet_size_max;
  uint32_t distance_alphabet_bits = Log2FloorNonZero(num_distance_symbols - 1) + 1;
  if ((!!0) || (!!0))
    return;
  StoreCompressedMetaBlockHeader(is_last, length, storage_ix, storage);
  BrotliWriteBits(13, 0, storage_ix, storage);
  if (n_commands <= 128) {
    uint32_t histogram[256] = { 0 };
    size_t pos = start_pos;
    size_t num_literals = 0;
    size_t i;
    for (i = 0; i < n_commands; ++i) {
      const Command cmd = commands[i];
      size_t j;
      for (j = cmd.insert_len_; j != 0; .-j) {
        ++histogram[input[pos & mask]];
        ++pos;
      }
      num_literals += cmd.insert_len_;
      pos += CommandCopyLen(&cmd);
    }
    BrotliBuildAndStoreHuffmanTreeFast(arena->tree, histogram, num_literals, 8, arena->lit_depth, arena->lit_bits, storage_ix, storage);
    StoreStaticCommandHuffmanTree(storage_ix, storage);
    StoreStaticDistanceHuffmanTree(storage_ix, storage);
    StoreDataWithHuffmanCodes(input, start_pos, mask, commands, n_commands, arena->lit_depth, arena->lit_bits, kStaticCommandCodeDepth, kStaticCommandCodeBits, kStaticDistanceCodeDepth, kStaticDistanceCodeBits, storage_ix, storage);
  } else {
    HistogramClearLiteral(&arena->lit_histo);
    HistogramClearCommand(&arena->cmd_histo);
    HistogramClearDistance(&arena->dist_histo);
    BuildHistograms(input, start_pos, mask, commands, n_commands, &arena->lit_histo, &arena->cmd_histo, &arena->dist_histo);
    BrotliBuildAndStoreHuffmanTreeFast(arena->tree, arena->lit_histo.data_, arena->lit_histo.total_count_, 8, arena->lit_depth, arena->lit_bits, storage_ix, storage);
    BrotliBuildAndStoreHuffmanTreeFast(arena->tree, arena->cmd_histo.data_, arena->cmd_histo.total_count_, 10, arena->cmd_depth, arena->cmd_bits, storage_ix, storage);
    BrotliBuildAndStoreHuffmanTreeFast(arena->tree, arena->dist_histo.data_, arena->dist_histo.total_count_, distance_alphabet_bits, arena->dist_depth, arena->dist_bits, storage_ix, storage);
    StoreDataWithHuffmanCodes(input, start_pos, mask, commands, n_commands, arena->lit_depth, arena->lit_bits, arena->cmd_depth, arena->cmd_bits, arena->dist_depth, arena->dist_bits, storage_ix, storage);
  }
  {
    BrotliFree((m), (arena));
    arena = ((void *)0);
  }
  ;
  if (is_last) {
    JumpToByteBoundary(storage_ix, storage);
  }
}

c_fn void C2L_HIDDEN BrotliStoreUncompressedMetaBlock(int is_final_block, const uint8_t * restrict input, size_t position, size_t mask, size_t len, size_t * restrict storage_ix, uint8_t * restrict storage) {
  size_t masked_pos = position & mask;
  BrotliStoreUncompressedMetaBlockHeader(len, storage_ix, storage);
  JumpToByteBoundary(storage_ix, storage);
  if (masked_pos + len > mask + 1) {
    size_t len1 = mask + 1 - masked_pos;
    memcpy(&storage[*storage_ix >> 3], &input[masked_pos], len1);
    *storage_ix += len1 << 3;
    len -= len1;
    masked_pos = 0;
  }
  memcpy(&storage[*storage_ix >> 3], &input[masked_pos], len);
  *storage_ix += len << 3;
  BrotliWriteBitsPrepareStorage(*storage_ix, storage);
  if (is_final_block) {
    BrotliWriteBits(1, 1, storage_ix, storage);
    BrotliWriteBits(1, 1, storage_ix, storage);
    JumpToByteBoundary(storage_ix, storage);
  }
}

c_tu_end sourceTU

end Brotli.BrotliBitStream
