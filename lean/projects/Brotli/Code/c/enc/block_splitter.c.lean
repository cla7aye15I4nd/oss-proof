import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.BlockSplitter

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/enc/block_splitter.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_proto void C2L_HIDDEN BrotliSplitBlock(MemoryManager * m, const Command * cmds, const size_t num_commands, const uint8_t * data, const size_t offset, const size_t mask, const BrotliEncoderParams * params, BlockSplit * literal_split, BlockSplit * insert_and_copy_split, BlockSplit * dist_split);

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

c_proto double C2L_HIDDEN BrotliPopulationCostLiteral(const HistogramLiteral * histogram);

c_proto double C2L_HIDDEN BrotliPopulationCostCommand(const HistogramCommand * histogram);

c_proto double C2L_HIDDEN BrotliPopulationCostDistance(const HistogramDistance * histogram);

c_struct HistogramPair {
  uint32_t idx1;
  uint32_t idx2;
  double cost_combo;
  double cost_diff;
};

c_typedef struct HistogramPair HistogramPair;

c_proto size_t C2L_HIDDEN BrotliHistogramCombineLiteral(HistogramLiteral * out, HistogramLiteral * tmp, uint32_t * cluster_size, uint32_t * symbols, uint32_t * clusters, HistogramPair * pairs, size_t num_clusters, size_t symbols_size, size_t max_clusters, size_t max_num_pairs);

c_proto double C2L_HIDDEN BrotliHistogramBitCostDistanceLiteral(const HistogramLiteral * histogram, const HistogramLiteral * candidate, HistogramLiteral * tmp);

c_proto size_t C2L_HIDDEN BrotliHistogramCombineCommand(HistogramCommand * out, HistogramCommand * tmp, uint32_t * cluster_size, uint32_t * symbols, uint32_t * clusters, HistogramPair * pairs, size_t num_clusters, size_t symbols_size, size_t max_clusters, size_t max_num_pairs);

c_proto double C2L_HIDDEN BrotliHistogramBitCostDistanceCommand(const HistogramCommand * histogram, const HistogramCommand * candidate, HistogramCommand * tmp);

c_proto size_t C2L_HIDDEN BrotliHistogramCombineDistance(HistogramDistance * out, HistogramDistance * tmp, uint32_t * cluster_size, uint32_t * symbols, uint32_t * clusters, HistogramPair * pairs, size_t num_clusters, size_t symbols_size, size_t max_clusters, size_t max_num_pairs);

c_proto double C2L_HIDDEN BrotliHistogramBitCostDistanceDistance(const HistogramDistance * histogram, const HistogramDistance * candidate, HistogramDistance * tmp);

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

c_global static const size_t kMaxLiteralHistograms = 100;

c_global static const size_t kMaxCommandHistograms = 50;

c_global static const double kLiteralBlockSwitchCost = __c_flt "28.100000000000001";

c_global static const double kCommandBlockSwitchCost = __c_flt "13.5";

c_global static const double kDistanceBlockSwitchCost = __c_flt "14.6";

c_global static const size_t kLiteralStrideLength = 70;

c_global static const size_t kCommandStrideLength = 40;

c_global static const size_t kDistanceStrideLength = 40;

c_global static const size_t kSymbolsPerLiteralHistogram = 544;

c_global static const size_t kSymbolsPerCommandHistogram = 530;

c_global static const size_t kSymbolsPerDistanceHistogram = 544;

c_global static const size_t kMinLengthForBlockSplitting = 128;

c_global static const size_t kIterMulForRefining = 2;

c_global static const size_t kMinItersForRefining = 100;

c_fn static size_t CountLiterals(const Command * cmds, const size_t num_commands) {
  size_t total_length = 0;
  size_t i;
  for (i = 0; i < num_commands; ++i) {
    total_length += cmds[i].insert_len_;
  }
  return total_length;
}

c_fn static void CopyLiteralsToByteArray(const Command * cmds, const size_t num_commands, const uint8_t * data, const size_t offset, const size_t mask, uint8_t * literals) {
  size_t pos = 0;
  size_t from_pos = offset & mask;
  size_t i;
  for (i = 0; i < num_commands; ++i) {
    size_t insert_len = cmds[i].insert_len_;
    if (from_pos + insert_len > mask) {
      size_t head_size = mask + 1 - from_pos;
      memcpy(literals + pos, data + from_pos, head_size);
      from_pos = 0;
      pos += head_size;
      insert_len -= head_size;
    }
    if (insert_len > 0) {
      memcpy(literals + pos, data + from_pos, insert_len);
      pos += insert_len;
    }
    from_pos = (from_pos + insert_len + CommandCopyLen(&cmds[i])) & mask;
  }
}

c_pp "static inline uint32_t MyRand(uint32_t *) __attribute__((always_inline));"
c_fn static inline uint32_t MyRand(uint32_t * seed) {
  *seed *= 16807U;
  return *seed;
}

c_pp "static inline double BitCost(size_t) __attribute__((always_inline));"
c_fn static inline double BitCost(size_t count) {
  return count == 0 ? -__c_flt "2.0" : FastLog2(count);
}

c_fn static void InitialEntropyCodesLiteral(const uint8_t * data, size_t length, size_t stride, size_t num_histograms, HistogramLiteral * histograms) {
  uint32_t seed = 7;
  size_t block_length = length / num_histograms;
  size_t i;
  ClearHistogramsLiteral(histograms, num_histograms);
  for (i = 0; i < num_histograms; ++i) {
    size_t pos = length * i / num_histograms;
    if (i != 0) {
      pos += MyRand(&seed) % block_length;
    }
    if (pos + stride >= length) {
      pos = length - stride - 1;
    }
    HistogramAddVectorLiteral(&histograms[i], data + pos, stride);
  }
}

c_fn static void RandomSampleLiteral(uint32_t * seed, const uint8_t * data, size_t length, size_t stride, HistogramLiteral * sample) {
  size_t pos = 0;
  if (stride >= length) {
    stride = length;
  } else {
    pos = MyRand(seed) % (length - stride + 1);
  }
  HistogramAddVectorLiteral(sample, data + pos, stride);
}

c_fn static void RefineEntropyCodesLiteral(const uint8_t * data, size_t length, size_t stride, size_t num_histograms, HistogramLiteral * histograms, HistogramLiteral * tmp) {
  size_t iters = kIterMulForRefining * length / stride + kMinItersForRefining;
  uint32_t seed = 7;
  size_t iter;
  iters = ((iters + num_histograms - 1) / num_histograms) * num_histograms;
  for (iter = 0; iter < iters; ++iter) {
    HistogramClearLiteral(tmp);
    RandomSampleLiteral(&seed, data, length, stride, tmp);
    HistogramAddHistogramLiteral(&histograms[iter % num_histograms], tmp);
  }
}

c_fn static size_t FindBlocksLiteral(const uint8_t * data, const size_t length, const double block_switch_bitcost, const size_t num_histograms, const HistogramLiteral * histograms, double * insert_cost, double * cost, uint8_t * switch_signal, uint8_t * block_id) {
  const size_t alphabet_size = HistogramDataSizeLiteral();
  const size_t bitmap_len = (num_histograms + 7) >> 3;
  size_t num_blocks = 1;
  size_t byte_ix;
  size_t i;
  size_t j;
  ;
  if (num_histograms <= 1) {
    for (i = 0; i < length; ++i) {
      block_id[i] = 0;
    }
    return 1;
  }
  memset(insert_cost, 0, (sizeof((insert_cost[0]))) * alphabet_size * num_histograms);
  for (i = 0; i < num_histograms; ++i) {
    insert_cost[i] = FastLog2((uint32_t)histograms[i].total_count_);
  }
  for (i = alphabet_size; i != 0; ) {
    .-i;
    for (j = 0; j < num_histograms; ++j) {
      insert_cost[i * num_histograms + j] = insert_cost[j] - BitCost(histograms[j].data_[i]);
    }
  }
  memset(cost, 0, (sizeof((cost[0]))) * num_histograms);
  memset(switch_signal, 0, (sizeof((switch_signal[0]))) * length * bitmap_len);
  for (byte_ix = 0; byte_ix < length; ++byte_ix) {
    size_t ix = byte_ix * bitmap_len;
    size_t symbol = data[byte_ix];
    size_t insert_cost_ix = symbol * num_histograms;
    double min_cost = __c_flt "9.9999999999999997E+98";
    double block_switch_cost = block_switch_bitcost;
    static const size_t prologue_length = 2000;
    static const double multiplier = __c_flt "0.070000000000000007" / 2000;
    size_t k;
    for (k = 0; k < num_histograms; ++k) {
      cost[k] += insert_cost[insert_cost_ix + k];
      if (cost[k] < min_cost) {
        min_cost = cost[k];
        block_id[byte_ix] = (uint8_t)k;
      }
    }
    if (byte_ix < prologue_length) {
      block_switch_cost *= __c_flt "0.77000000000000001" + multiplier * (double)byte_ix;
    }
    for (k = 0; k < num_histograms; ++k) {
      cost[k] -= min_cost;
      if (cost[k] >= block_switch_cost) {
        const uint8_t mask = (uint8_t)(1U << (k & 7));
        cost[k] = block_switch_cost;
        ;
        switch_signal[ix + (k >> 3)] |= mask;
      }
    }
  }
  byte_ix = length - 1;
  {
    size_t ix = byte_ix * bitmap_len;
    uint8_t cur_id = block_id[byte_ix];
    while (byte_ix > 0) {
      const uint8_t mask = (uint8_t)(1U << (cur_id & 7));
      ;
      .-byte_ix;
      ix -= bitmap_len;
      if (switch_signal[ix + (cur_id >> 3)] & mask) {
        if (cur_id != block_id[byte_ix]) {
          cur_id = block_id[byte_ix];
          ++num_blocks;
        }
      }
      block_id[byte_ix] = cur_id;
    }
  }
  return num_blocks;
}

c_fn static size_t RemapBlockIdsLiteral(uint8_t * block_ids, const size_t length, uint16_t * new_id, const size_t num_histograms) {
  static const uint16_t kInvalidId = 256;
  uint16_t next_id = 0;
  size_t i;
  for (i = 0; i < num_histograms; ++i) {
    new_id[i] = kInvalidId;
  }
  for (i = 0; i < length; ++i) {
    ;
    if (new_id[block_ids[i]] == kInvalidId) {
      new_id[block_ids[i]] = next_id++;
    }
  }
  for (i = 0; i < length; ++i) {
    block_ids[i] = (uint8_t)new_id[block_ids[i]];
    ;
  }
  ;
  return next_id;
}

c_fn static void BuildBlockHistogramsLiteral(const uint8_t * data, const size_t length, const uint8_t * block_ids, const size_t num_histograms, HistogramLiteral * histograms) {
  size_t i;
  ClearHistogramsLiteral(histograms, num_histograms);
  for (i = 0; i < length; ++i) {
    HistogramAddLiteral(&histograms[block_ids[i]], data[i]);
  }
}

c_fn static void ClusterBlocksLiteral(MemoryManager * m, const uint8_t * data, const size_t length, const size_t num_blocks, uint8_t * block_ids, BlockSplit * split) {
  uint32_t * histogram_symbols = ((num_blocks) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_blocks) * (sizeof(uint32_t)))) : ((void *)0));
  uint32_t * u32 = ((num_blocks + 4 * 64) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_blocks + 4 * 64) * (sizeof(uint32_t)))) : ((void *)0));
  const size_t expected_num_clusters = 16 * (num_blocks + 64 - 1) / 64;
  size_t all_histograms_size = 0;
  size_t all_histograms_capacity = expected_num_clusters;
  HistogramLiteral * all_histograms = ((all_histograms_capacity) > 0 ? ((HistogramLiteral *)BrotliAllocate((m), (all_histograms_capacity) * (sizeof(HistogramLiteral)))) : ((void *)0));
  size_t cluster_size_size = 0;
  size_t cluster_size_capacity = expected_num_clusters;
  uint32_t * cluster_size = ((cluster_size_capacity) > 0 ? ((uint32_t *)BrotliAllocate((m), (cluster_size_capacity) * (sizeof(uint32_t)))) : ((void *)0));
  size_t num_clusters = 0;
  HistogramLiteral * histograms = (((brotli_min_size_t((num_blocks), (64)))) > 0 ? ((HistogramLiteral *)BrotliAllocate((m), ((brotli_min_size_t((num_blocks), (64)))) * (sizeof(HistogramLiteral)))) : ((void *)0));
  size_t max_num_pairs = 64 * 64 / 2;
  size_t pairs_capacity = max_num_pairs + 1;
  HistogramPair * pairs = ((pairs_capacity) > 0 ? ((HistogramPair *)BrotliAllocate((m), (pairs_capacity) * (sizeof(HistogramPair)))) : ((void *)0));
  size_t pos = 0;
  uint32_t * clusters;
  size_t num_final_clusters;
  static const uint32_t kInvalidIndex = (~((uint32_t)0));
  uint32_t * new_index;
  size_t i;
  uint32_t *const restrict sizes = u32 ? (u32 + 0 * 64) : ((void *)0);
  uint32_t *const restrict new_clusters = u32 ? (u32 + 1 * 64) : ((void *)0);
  uint32_t *const restrict symbols = u32 ? (u32 + 2 * 64) : ((void *)0);
  uint32_t *const restrict remap = u32 ? (u32 + 3 * 64) : ((void *)0);
  uint32_t *const restrict block_lengths = u32 ? (u32 + 4 * 64) : ((void *)0);
  HistogramLiteral * tmp = ((2) > 0 ? ((HistogramLiteral *)BrotliAllocate((m), (2) * (sizeof(HistogramLiteral)))) : ((void *)0));
  if ((!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0)) {
    return;
  }
  memset(u32, 0, (num_blocks + 4 * 64) * (sizeof(uint32_t)));
  {
    size_t block_idx = 0;
    for (i = 0; i < length; ++i) {
      ;
      ++block_lengths[block_idx];
      if (i + 1 == length || block_ids[i] != block_ids[i + 1]) {
        ++block_idx;
      }
    }
    ;
  }
  for (i = 0; i < num_blocks; i += 64) {
    const size_t num_to_combine = (brotli_min_size_t((num_blocks - i), (64)));
    size_t num_new_clusters;
    size_t j;
    for (j = 0; j < num_to_combine; ++j) {
      size_t k;
      size_t block_length = block_lengths[i + j];
      HistogramClearLiteral(&histograms[j]);
      for (k = 0; k < block_length; ++k) {
        HistogramAddLiteral(&histograms[j], data[pos++]);
      }
      histograms[j].bit_cost_ = BrotliPopulationCostLiteral(&histograms[j]);
      new_clusters[j] = (uint32_t)j;
      symbols[j] = (uint32_t)j;
      sizes[j] = 1;
    }
    num_new_clusters = BrotliHistogramCombineLiteral(histograms, tmp, sizes, symbols, new_clusters, pairs, num_to_combine, num_to_combine, 64, max_num_pairs);
    {
      if (all_histograms_capacity < (all_histograms_size + num_new_clusters)) {
        size_t _new_size = (all_histograms_capacity == 0) ? (all_histograms_size + num_new_clusters) : all_histograms_capacity;
        HistogramLiteral * new_array;
        while (_new_size < (all_histograms_size + num_new_clusters))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((HistogramLiteral *)BrotliAllocate(((m)), (_new_size) * (sizeof(HistogramLiteral)))) : ((void *)0));
        if (!(!!0) && !(!!0) && all_histograms_capacity != 0)
          memcpy(new_array, all_histograms, all_histograms_capacity * (sizeof(HistogramLiteral)));
        {
          BrotliFree(((m)), (all_histograms));
          all_histograms = ((void *)0);
        }
        ;
        all_histograms = new_array;
        all_histograms_capacity = _new_size;
      }
    }
    ;
    {
      if (cluster_size_capacity < (cluster_size_size + num_new_clusters)) {
        size_t _new_size = (cluster_size_capacity == 0) ? (cluster_size_size + num_new_clusters) : cluster_size_capacity;
        uint32_t * new_array;
        while (_new_size < (cluster_size_size + num_new_clusters))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((uint32_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint32_t)))) : ((void *)0));
        if (!(!!0) && !(!!0) && cluster_size_capacity != 0)
          memcpy(new_array, cluster_size, cluster_size_capacity * (sizeof(uint32_t)));
        {
          BrotliFree(((m)), (cluster_size));
          cluster_size = ((void *)0);
        }
        ;
        cluster_size = new_array;
        cluster_size_capacity = _new_size;
      }
    }
    ;
    if ((!!0))
      return;
    for (j = 0; j < num_new_clusters; ++j) {
      all_histograms[all_histograms_size++] = histograms[new_clusters[j]];
      cluster_size[cluster_size_size++] = sizes[new_clusters[j]];
      remap[new_clusters[j]] = (uint32_t)j;
    }
    for (j = 0; j < num_to_combine; ++j) {
      histogram_symbols[i + j] = (uint32_t)num_clusters + remap[symbols[j]];
    }
    num_clusters += num_new_clusters;
    ;
    ;
  }
  {
    BrotliFree((m), (histograms));
    histograms = ((void *)0);
  }
  ;
  max_num_pairs = (brotli_min_size_t((64 * num_clusters), ((num_clusters / 2) * num_clusters)));
  if (pairs_capacity < max_num_pairs + 1) {
    {
      BrotliFree((m), (pairs));
      pairs = ((void *)0);
    }
    ;
    pairs = ((max_num_pairs + 1) > 0 ? ((HistogramPair *)BrotliAllocate((m), (max_num_pairs + 1) * (sizeof(HistogramPair)))) : ((void *)0));
    if ((!!0) || (!!0))
      return;
  }
  clusters = ((num_clusters) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_clusters) * (sizeof(uint32_t)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  for (i = 0; i < num_clusters; ++i) {
    clusters[i] = (uint32_t)i;
  }
  num_final_clusters = BrotliHistogramCombineLiteral(all_histograms, tmp, cluster_size, histogram_symbols, clusters, pairs, num_clusters, num_blocks, 256, max_num_pairs);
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
  new_index = ((num_clusters) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_clusters) * (sizeof(uint32_t)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  for (i = 0; i < num_clusters; ++i)
    new_index[i] = kInvalidIndex;
  pos = 0;
  {
    uint32_t next_index = 0;
    for (i = 0; i < num_blocks; ++i) {
      size_t j;
      uint32_t best_out;
      double best_bits;
      HistogramClearLiteral(tmp);
      for (j = 0; j < block_lengths[i]; ++j) {
        HistogramAddLiteral(tmp, data[pos++]);
      }
      best_out = (i == 0) ? histogram_symbols[0] : histogram_symbols[i - 1];
      best_bits = BrotliHistogramBitCostDistanceLiteral(tmp, &all_histograms[best_out], tmp + 1);
      for (j = 0; j < num_final_clusters; ++j) {
        const double cur_bits = BrotliHistogramBitCostDistanceLiteral(tmp, &all_histograms[clusters[j]], tmp + 1);
        if (cur_bits < best_bits) {
          best_bits = cur_bits;
          best_out = clusters[j];
        }
      }
      histogram_symbols[i] = best_out;
      if (new_index[best_out] == kInvalidIndex) {
        new_index[best_out] = next_index++;
      }
    }
  }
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
  {
    BrotliFree((m), (all_histograms));
    all_histograms = ((void *)0);
  }
  ;
  {
    if (split->types_alloc_size < (num_blocks)) {
      size_t _new_size = (split->types_alloc_size == 0) ? (num_blocks) : split->types_alloc_size;
      uint8_t * new_array;
      while (_new_size < (num_blocks))
        _new_size *= 2;
      new_array = ((_new_size) > 0 ? ((uint8_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint8_t)))) : ((void *)0));
      if (!(!!0) && !(!!0) && split->types_alloc_size != 0)
        memcpy(new_array, split->types, split->types_alloc_size * (sizeof(uint8_t)));
      {
        BrotliFree(((m)), (split->types));
        split->types = ((void *)0);
      }
      ;
      split->types = new_array;
      split->types_alloc_size = _new_size;
    }
  }
  ;
  {
    if (split->lengths_alloc_size < (num_blocks)) {
      size_t _new_size = (split->lengths_alloc_size == 0) ? (num_blocks) : split->lengths_alloc_size;
      uint32_t * new_array;
      while (_new_size < (num_blocks))
        _new_size *= 2;
      new_array = ((_new_size) > 0 ? ((uint32_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint32_t)))) : ((void *)0));
      if (!(!!0) && !(!!0) && split->lengths_alloc_size != 0)
        memcpy(new_array, split->lengths, split->lengths_alloc_size * (sizeof(uint32_t)));
      {
        BrotliFree(((m)), (split->lengths));
        split->lengths = ((void *)0);
      }
      ;
      split->lengths = new_array;
      split->lengths_alloc_size = _new_size;
    }
  }
  ;
  if ((!!0))
    return;
  {
    uint32_t cur_length = 0;
    size_t block_idx = 0;
    uint8_t max_type = 0;
    for (i = 0; i < num_blocks; ++i) {
      cur_length += block_lengths[i];
      if (i + 1 == num_blocks || histogram_symbols[i] != histogram_symbols[i + 1]) {
        const uint8_t id = (uint8_t)new_index[histogram_symbols[i]];
        split->types[block_idx] = id;
        split->lengths[block_idx] = cur_length;
        max_type = (brotli_max_uint8_t((max_type), (id)));
        cur_length = 0;
        ++block_idx;
      }
    }
    split->num_blocks = block_idx;
    split->num_types = (size_t)max_type + 1;
  }
  {
    BrotliFree((m), (new_index));
    new_index = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (u32));
    u32 = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (histogram_symbols));
    histogram_symbols = ((void *)0);
  }
  ;
}

c_fn static void SplitByteVectorLiteral(MemoryManager * m, const uint8_t * data, const size_t length, const size_t symbols_per_histogram, const size_t max_histograms, const size_t sampling_stride_length, const double block_switch_cost, const BrotliEncoderParams * params, BlockSplit * split) {
  const size_t data_size = HistogramDataSizeLiteral();
  HistogramLiteral * histograms;
  HistogramLiteral * tmp;
  size_t num_histograms = length / symbols_per_histogram + 1;
  if (num_histograms > max_histograms) {
    num_histograms = max_histograms;
  }
  if (length == 0) {
    split->num_types = 1;
    return;
  }
  if (length < kMinLengthForBlockSplitting) {
    {
      if (split->types_alloc_size < (split->num_blocks + 1)) {
        size_t _new_size = (split->types_alloc_size == 0) ? (split->num_blocks + 1) : split->types_alloc_size;
        uint8_t * new_array;
        while (_new_size < (split->num_blocks + 1))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((uint8_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint8_t)))) : ((void *)0));
        if (!(!!0) && !(!!0) && split->types_alloc_size != 0)
          memcpy(new_array, split->types, split->types_alloc_size * (sizeof(uint8_t)));
        {
          BrotliFree(((m)), (split->types));
          split->types = ((void *)0);
        }
        ;
        split->types = new_array;
        split->types_alloc_size = _new_size;
      }
    }
    ;
    {
      if (split->lengths_alloc_size < (split->num_blocks + 1)) {
        size_t _new_size = (split->lengths_alloc_size == 0) ? (split->num_blocks + 1) : split->lengths_alloc_size;
        uint32_t * new_array;
        while (_new_size < (split->num_blocks + 1))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((uint32_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint32_t)))) : ((void *)0));
        if (!(!!0) && !(!!0) && split->lengths_alloc_size != 0)
          memcpy(new_array, split->lengths, split->lengths_alloc_size * (sizeof(uint32_t)));
        {
          BrotliFree(((m)), (split->lengths));
          split->lengths = ((void *)0);
        }
        ;
        split->lengths = new_array;
        split->lengths_alloc_size = _new_size;
      }
    }
    ;
    if ((!!0))
      return;
    split->num_types = 1;
    split->types[split->num_blocks] = 0;
    split->lengths[split->num_blocks] = (uint32_t)length;
    split->num_blocks++;
    return;
  }
  histograms = ((num_histograms + 1) > 0 ? ((HistogramLiteral *)BrotliAllocate((m), (num_histograms + 1) * (sizeof(HistogramLiteral)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  tmp = histograms + num_histograms;
  InitialEntropyCodesLiteral(data, length, sampling_stride_length, num_histograms, histograms);
  RefineEntropyCodesLiteral(data, length, sampling_stride_length, num_histograms, histograms, tmp);
  {
    uint8_t * block_ids = ((length) > 0 ? ((uint8_t *)BrotliAllocate((m), (length) * (sizeof(uint8_t)))) : ((void *)0));
    size_t num_blocks = 0;
    const size_t bitmaplen = (num_histograms + 7) >> 3;
    double * insert_cost = ((data_size * num_histograms) > 0 ? ((double *)BrotliAllocate((m), (data_size * num_histograms) * (sizeof(double)))) : ((void *)0));
    double * cost = ((num_histograms) > 0 ? ((double *)BrotliAllocate((m), (num_histograms) * (sizeof(double)))) : ((void *)0));
    uint8_t * switch_signal = ((length * bitmaplen) > 0 ? ((uint8_t *)BrotliAllocate((m), (length * bitmaplen) * (sizeof(uint8_t)))) : ((void *)0));
    uint16_t * new_id = ((num_histograms) > 0 ? ((uint16_t *)BrotliAllocate((m), (num_histograms) * (sizeof(uint16_t)))) : ((void *)0));
    const size_t iters = params->quality < 11 ? 3 : 10;
    size_t i;
    if ((!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0)) {
      return;
    }
    for (i = 0; i < iters; ++i) {
      num_blocks = FindBlocksLiteral(data, length, block_switch_cost, num_histograms, histograms, insert_cost, cost, switch_signal, block_ids);
      num_histograms = RemapBlockIdsLiteral(block_ids, length, new_id, num_histograms);
      BuildBlockHistogramsLiteral(data, length, block_ids, num_histograms, histograms);
    }
    {
      BrotliFree((m), (insert_cost));
      insert_cost = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (cost));
      cost = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (switch_signal));
      switch_signal = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (new_id));
      new_id = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (histograms));
      histograms = ((void *)0);
    }
    ;
    ClusterBlocksLiteral(m, data, length, num_blocks, block_ids, split);
    if ((!!0))
      return;
    {
      BrotliFree((m), (block_ids));
      block_ids = ((void *)0);
    }
    ;
  }
}

c_fn static void InitialEntropyCodesCommand(const uint16_t * data, size_t length, size_t stride, size_t num_histograms, HistogramCommand * histograms) {
  uint32_t seed = 7;
  size_t block_length = length / num_histograms;
  size_t i;
  ClearHistogramsCommand(histograms, num_histograms);
  for (i = 0; i < num_histograms; ++i) {
    size_t pos = length * i / num_histograms;
    if (i != 0) {
      pos += MyRand(&seed) % block_length;
    }
    if (pos + stride >= length) {
      pos = length - stride - 1;
    }
    HistogramAddVectorCommand(&histograms[i], data + pos, stride);
  }
}

c_fn static void RandomSampleCommand(uint32_t * seed, const uint16_t * data, size_t length, size_t stride, HistogramCommand * sample) {
  size_t pos = 0;
  if (stride >= length) {
    stride = length;
  } else {
    pos = MyRand(seed) % (length - stride + 1);
  }
  HistogramAddVectorCommand(sample, data + pos, stride);
}

c_fn static void RefineEntropyCodesCommand(const uint16_t * data, size_t length, size_t stride, size_t num_histograms, HistogramCommand * histograms, HistogramCommand * tmp) {
  size_t iters = kIterMulForRefining * length / stride + kMinItersForRefining;
  uint32_t seed = 7;
  size_t iter;
  iters = ((iters + num_histograms - 1) / num_histograms) * num_histograms;
  for (iter = 0; iter < iters; ++iter) {
    HistogramClearCommand(tmp);
    RandomSampleCommand(&seed, data, length, stride, tmp);
    HistogramAddHistogramCommand(&histograms[iter % num_histograms], tmp);
  }
}

c_fn static size_t FindBlocksCommand(const uint16_t * data, const size_t length, const double block_switch_bitcost, const size_t num_histograms, const HistogramCommand * histograms, double * insert_cost, double * cost, uint8_t * switch_signal, uint8_t * block_id) {
  const size_t alphabet_size = HistogramDataSizeCommand();
  const size_t bitmap_len = (num_histograms + 7) >> 3;
  size_t num_blocks = 1;
  size_t byte_ix;
  size_t i;
  size_t j;
  ;
  if (num_histograms <= 1) {
    for (i = 0; i < length; ++i) {
      block_id[i] = 0;
    }
    return 1;
  }
  memset(insert_cost, 0, (sizeof((insert_cost[0]))) * alphabet_size * num_histograms);
  for (i = 0; i < num_histograms; ++i) {
    insert_cost[i] = FastLog2((uint32_t)histograms[i].total_count_);
  }
  for (i = alphabet_size; i != 0; ) {
    .-i;
    for (j = 0; j < num_histograms; ++j) {
      insert_cost[i * num_histograms + j] = insert_cost[j] - BitCost(histograms[j].data_[i]);
    }
  }
  memset(cost, 0, (sizeof((cost[0]))) * num_histograms);
  memset(switch_signal, 0, (sizeof((switch_signal[0]))) * length * bitmap_len);
  for (byte_ix = 0; byte_ix < length; ++byte_ix) {
    size_t ix = byte_ix * bitmap_len;
    size_t symbol = data[byte_ix];
    size_t insert_cost_ix = symbol * num_histograms;
    double min_cost = __c_flt "9.9999999999999997E+98";
    double block_switch_cost = block_switch_bitcost;
    static const size_t prologue_length = 2000;
    static const double multiplier = __c_flt "0.070000000000000007" / 2000;
    size_t k;
    for (k = 0; k < num_histograms; ++k) {
      cost[k] += insert_cost[insert_cost_ix + k];
      if (cost[k] < min_cost) {
        min_cost = cost[k];
        block_id[byte_ix] = (uint8_t)k;
      }
    }
    if (byte_ix < prologue_length) {
      block_switch_cost *= __c_flt "0.77000000000000001" + multiplier * (double)byte_ix;
    }
    for (k = 0; k < num_histograms; ++k) {
      cost[k] -= min_cost;
      if (cost[k] >= block_switch_cost) {
        const uint8_t mask = (uint8_t)(1U << (k & 7));
        cost[k] = block_switch_cost;
        ;
        switch_signal[ix + (k >> 3)] |= mask;
      }
    }
  }
  byte_ix = length - 1;
  {
    size_t ix = byte_ix * bitmap_len;
    uint8_t cur_id = block_id[byte_ix];
    while (byte_ix > 0) {
      const uint8_t mask = (uint8_t)(1U << (cur_id & 7));
      ;
      .-byte_ix;
      ix -= bitmap_len;
      if (switch_signal[ix + (cur_id >> 3)] & mask) {
        if (cur_id != block_id[byte_ix]) {
          cur_id = block_id[byte_ix];
          ++num_blocks;
        }
      }
      block_id[byte_ix] = cur_id;
    }
  }
  return num_blocks;
}

c_fn static size_t RemapBlockIdsCommand(uint8_t * block_ids, const size_t length, uint16_t * new_id, const size_t num_histograms) {
  static const uint16_t kInvalidId = 256;
  uint16_t next_id = 0;
  size_t i;
  for (i = 0; i < num_histograms; ++i) {
    new_id[i] = kInvalidId;
  }
  for (i = 0; i < length; ++i) {
    ;
    if (new_id[block_ids[i]] == kInvalidId) {
      new_id[block_ids[i]] = next_id++;
    }
  }
  for (i = 0; i < length; ++i) {
    block_ids[i] = (uint8_t)new_id[block_ids[i]];
    ;
  }
  ;
  return next_id;
}

c_fn static void BuildBlockHistogramsCommand(const uint16_t * data, const size_t length, const uint8_t * block_ids, const size_t num_histograms, HistogramCommand * histograms) {
  size_t i;
  ClearHistogramsCommand(histograms, num_histograms);
  for (i = 0; i < length; ++i) {
    HistogramAddCommand(&histograms[block_ids[i]], data[i]);
  }
}

c_fn static void ClusterBlocksCommand(MemoryManager * m, const uint16_t * data, const size_t length, const size_t num_blocks, uint8_t * block_ids, BlockSplit * split) {
  uint32_t * histogram_symbols = ((num_blocks) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_blocks) * (sizeof(uint32_t)))) : ((void *)0));
  uint32_t * u32 = ((num_blocks + 4 * 64) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_blocks + 4 * 64) * (sizeof(uint32_t)))) : ((void *)0));
  const size_t expected_num_clusters = 16 * (num_blocks + 64 - 1) / 64;
  size_t all_histograms_size = 0;
  size_t all_histograms_capacity = expected_num_clusters;
  HistogramCommand * all_histograms = ((all_histograms_capacity) > 0 ? ((HistogramCommand *)BrotliAllocate((m), (all_histograms_capacity) * (sizeof(HistogramCommand)))) : ((void *)0));
  size_t cluster_size_size = 0;
  size_t cluster_size_capacity = expected_num_clusters;
  uint32_t * cluster_size = ((cluster_size_capacity) > 0 ? ((uint32_t *)BrotliAllocate((m), (cluster_size_capacity) * (sizeof(uint32_t)))) : ((void *)0));
  size_t num_clusters = 0;
  HistogramCommand * histograms = (((brotli_min_size_t((num_blocks), (64)))) > 0 ? ((HistogramCommand *)BrotliAllocate((m), ((brotli_min_size_t((num_blocks), (64)))) * (sizeof(HistogramCommand)))) : ((void *)0));
  size_t max_num_pairs = 64 * 64 / 2;
  size_t pairs_capacity = max_num_pairs + 1;
  HistogramPair * pairs = ((pairs_capacity) > 0 ? ((HistogramPair *)BrotliAllocate((m), (pairs_capacity) * (sizeof(HistogramPair)))) : ((void *)0));
  size_t pos = 0;
  uint32_t * clusters;
  size_t num_final_clusters;
  static const uint32_t kInvalidIndex = (~((uint32_t)0));
  uint32_t * new_index;
  size_t i;
  uint32_t *const restrict sizes = u32 ? (u32 + 0 * 64) : ((void *)0);
  uint32_t *const restrict new_clusters = u32 ? (u32 + 1 * 64) : ((void *)0);
  uint32_t *const restrict symbols = u32 ? (u32 + 2 * 64) : ((void *)0);
  uint32_t *const restrict remap = u32 ? (u32 + 3 * 64) : ((void *)0);
  uint32_t *const restrict block_lengths = u32 ? (u32 + 4 * 64) : ((void *)0);
  HistogramCommand * tmp = ((2) > 0 ? ((HistogramCommand *)BrotliAllocate((m), (2) * (sizeof(HistogramCommand)))) : ((void *)0));
  if ((!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0)) {
    return;
  }
  memset(u32, 0, (num_blocks + 4 * 64) * (sizeof(uint32_t)));
  {
    size_t block_idx = 0;
    for (i = 0; i < length; ++i) {
      ;
      ++block_lengths[block_idx];
      if (i + 1 == length || block_ids[i] != block_ids[i + 1]) {
        ++block_idx;
      }
    }
    ;
  }
  for (i = 0; i < num_blocks; i += 64) {
    const size_t num_to_combine = (brotli_min_size_t((num_blocks - i), (64)));
    size_t num_new_clusters;
    size_t j;
    for (j = 0; j < num_to_combine; ++j) {
      size_t k;
      size_t block_length = block_lengths[i + j];
      HistogramClearCommand(&histograms[j]);
      for (k = 0; k < block_length; ++k) {
        HistogramAddCommand(&histograms[j], data[pos++]);
      }
      histograms[j].bit_cost_ = BrotliPopulationCostCommand(&histograms[j]);
      new_clusters[j] = (uint32_t)j;
      symbols[j] = (uint32_t)j;
      sizes[j] = 1;
    }
    num_new_clusters = BrotliHistogramCombineCommand(histograms, tmp, sizes, symbols, new_clusters, pairs, num_to_combine, num_to_combine, 64, max_num_pairs);
    {
      if (all_histograms_capacity < (all_histograms_size + num_new_clusters)) {
        size_t _new_size = (all_histograms_capacity == 0) ? (all_histograms_size + num_new_clusters) : all_histograms_capacity;
        HistogramCommand * new_array;
        while (_new_size < (all_histograms_size + num_new_clusters))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((HistogramCommand *)BrotliAllocate(((m)), (_new_size) * (sizeof(HistogramCommand)))) : ((void *)0));
        if (!(!!0) && !(!!0) && all_histograms_capacity != 0)
          memcpy(new_array, all_histograms, all_histograms_capacity * (sizeof(HistogramCommand)));
        {
          BrotliFree(((m)), (all_histograms));
          all_histograms = ((void *)0);
        }
        ;
        all_histograms = new_array;
        all_histograms_capacity = _new_size;
      }
    }
    ;
    {
      if (cluster_size_capacity < (cluster_size_size + num_new_clusters)) {
        size_t _new_size = (cluster_size_capacity == 0) ? (cluster_size_size + num_new_clusters) : cluster_size_capacity;
        uint32_t * new_array;
        while (_new_size < (cluster_size_size + num_new_clusters))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((uint32_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint32_t)))) : ((void *)0));
        if (!(!!0) && !(!!0) && cluster_size_capacity != 0)
          memcpy(new_array, cluster_size, cluster_size_capacity * (sizeof(uint32_t)));
        {
          BrotliFree(((m)), (cluster_size));
          cluster_size = ((void *)0);
        }
        ;
        cluster_size = new_array;
        cluster_size_capacity = _new_size;
      }
    }
    ;
    if ((!!0))
      return;
    for (j = 0; j < num_new_clusters; ++j) {
      all_histograms[all_histograms_size++] = histograms[new_clusters[j]];
      cluster_size[cluster_size_size++] = sizes[new_clusters[j]];
      remap[new_clusters[j]] = (uint32_t)j;
    }
    for (j = 0; j < num_to_combine; ++j) {
      histogram_symbols[i + j] = (uint32_t)num_clusters + remap[symbols[j]];
    }
    num_clusters += num_new_clusters;
    ;
    ;
  }
  {
    BrotliFree((m), (histograms));
    histograms = ((void *)0);
  }
  ;
  max_num_pairs = (brotli_min_size_t((64 * num_clusters), ((num_clusters / 2) * num_clusters)));
  if (pairs_capacity < max_num_pairs + 1) {
    {
      BrotliFree((m), (pairs));
      pairs = ((void *)0);
    }
    ;
    pairs = ((max_num_pairs + 1) > 0 ? ((HistogramPair *)BrotliAllocate((m), (max_num_pairs + 1) * (sizeof(HistogramPair)))) : ((void *)0));
    if ((!!0) || (!!0))
      return;
  }
  clusters = ((num_clusters) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_clusters) * (sizeof(uint32_t)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  for (i = 0; i < num_clusters; ++i) {
    clusters[i] = (uint32_t)i;
  }
  num_final_clusters = BrotliHistogramCombineCommand(all_histograms, tmp, cluster_size, histogram_symbols, clusters, pairs, num_clusters, num_blocks, 256, max_num_pairs);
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
  new_index = ((num_clusters) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_clusters) * (sizeof(uint32_t)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  for (i = 0; i < num_clusters; ++i)
    new_index[i] = kInvalidIndex;
  pos = 0;
  {
    uint32_t next_index = 0;
    for (i = 0; i < num_blocks; ++i) {
      size_t j;
      uint32_t best_out;
      double best_bits;
      HistogramClearCommand(tmp);
      for (j = 0; j < block_lengths[i]; ++j) {
        HistogramAddCommand(tmp, data[pos++]);
      }
      best_out = (i == 0) ? histogram_symbols[0] : histogram_symbols[i - 1];
      best_bits = BrotliHistogramBitCostDistanceCommand(tmp, &all_histograms[best_out], tmp + 1);
      for (j = 0; j < num_final_clusters; ++j) {
        const double cur_bits = BrotliHistogramBitCostDistanceCommand(tmp, &all_histograms[clusters[j]], tmp + 1);
        if (cur_bits < best_bits) {
          best_bits = cur_bits;
          best_out = clusters[j];
        }
      }
      histogram_symbols[i] = best_out;
      if (new_index[best_out] == kInvalidIndex) {
        new_index[best_out] = next_index++;
      }
    }
  }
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
  {
    BrotliFree((m), (all_histograms));
    all_histograms = ((void *)0);
  }
  ;
  {
    if (split->types_alloc_size < (num_blocks)) {
      size_t _new_size = (split->types_alloc_size == 0) ? (num_blocks) : split->types_alloc_size;
      uint8_t * new_array;
      while (_new_size < (num_blocks))
        _new_size *= 2;
      new_array = ((_new_size) > 0 ? ((uint8_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint8_t)))) : ((void *)0));
      if (!(!!0) && !(!!0) && split->types_alloc_size != 0)
        memcpy(new_array, split->types, split->types_alloc_size * (sizeof(uint8_t)));
      {
        BrotliFree(((m)), (split->types));
        split->types = ((void *)0);
      }
      ;
      split->types = new_array;
      split->types_alloc_size = _new_size;
    }
  }
  ;
  {
    if (split->lengths_alloc_size < (num_blocks)) {
      size_t _new_size = (split->lengths_alloc_size == 0) ? (num_blocks) : split->lengths_alloc_size;
      uint32_t * new_array;
      while (_new_size < (num_blocks))
        _new_size *= 2;
      new_array = ((_new_size) > 0 ? ((uint32_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint32_t)))) : ((void *)0));
      if (!(!!0) && !(!!0) && split->lengths_alloc_size != 0)
        memcpy(new_array, split->lengths, split->lengths_alloc_size * (sizeof(uint32_t)));
      {
        BrotliFree(((m)), (split->lengths));
        split->lengths = ((void *)0);
      }
      ;
      split->lengths = new_array;
      split->lengths_alloc_size = _new_size;
    }
  }
  ;
  if ((!!0))
    return;
  {
    uint32_t cur_length = 0;
    size_t block_idx = 0;
    uint8_t max_type = 0;
    for (i = 0; i < num_blocks; ++i) {
      cur_length += block_lengths[i];
      if (i + 1 == num_blocks || histogram_symbols[i] != histogram_symbols[i + 1]) {
        const uint8_t id = (uint8_t)new_index[histogram_symbols[i]];
        split->types[block_idx] = id;
        split->lengths[block_idx] = cur_length;
        max_type = (brotli_max_uint8_t((max_type), (id)));
        cur_length = 0;
        ++block_idx;
      }
    }
    split->num_blocks = block_idx;
    split->num_types = (size_t)max_type + 1;
  }
  {
    BrotliFree((m), (new_index));
    new_index = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (u32));
    u32 = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (histogram_symbols));
    histogram_symbols = ((void *)0);
  }
  ;
}

c_fn static void SplitByteVectorCommand(MemoryManager * m, const uint16_t * data, const size_t length, const size_t symbols_per_histogram, const size_t max_histograms, const size_t sampling_stride_length, const double block_switch_cost, const BrotliEncoderParams * params, BlockSplit * split) {
  const size_t data_size = HistogramDataSizeCommand();
  HistogramCommand * histograms;
  HistogramCommand * tmp;
  size_t num_histograms = length / symbols_per_histogram + 1;
  if (num_histograms > max_histograms) {
    num_histograms = max_histograms;
  }
  if (length == 0) {
    split->num_types = 1;
    return;
  }
  if (length < kMinLengthForBlockSplitting) {
    {
      if (split->types_alloc_size < (split->num_blocks + 1)) {
        size_t _new_size = (split->types_alloc_size == 0) ? (split->num_blocks + 1) : split->types_alloc_size;
        uint8_t * new_array;
        while (_new_size < (split->num_blocks + 1))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((uint8_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint8_t)))) : ((void *)0));
        if (!(!!0) && !(!!0) && split->types_alloc_size != 0)
          memcpy(new_array, split->types, split->types_alloc_size * (sizeof(uint8_t)));
        {
          BrotliFree(((m)), (split->types));
          split->types = ((void *)0);
        }
        ;
        split->types = new_array;
        split->types_alloc_size = _new_size;
      }
    }
    ;
    {
      if (split->lengths_alloc_size < (split->num_blocks + 1)) {
        size_t _new_size = (split->lengths_alloc_size == 0) ? (split->num_blocks + 1) : split->lengths_alloc_size;
        uint32_t * new_array;
        while (_new_size < (split->num_blocks + 1))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((uint32_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint32_t)))) : ((void *)0));
        if (!(!!0) && !(!!0) && split->lengths_alloc_size != 0)
          memcpy(new_array, split->lengths, split->lengths_alloc_size * (sizeof(uint32_t)));
        {
          BrotliFree(((m)), (split->lengths));
          split->lengths = ((void *)0);
        }
        ;
        split->lengths = new_array;
        split->lengths_alloc_size = _new_size;
      }
    }
    ;
    if ((!!0))
      return;
    split->num_types = 1;
    split->types[split->num_blocks] = 0;
    split->lengths[split->num_blocks] = (uint32_t)length;
    split->num_blocks++;
    return;
  }
  histograms = ((num_histograms + 1) > 0 ? ((HistogramCommand *)BrotliAllocate((m), (num_histograms + 1) * (sizeof(HistogramCommand)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  tmp = histograms + num_histograms;
  InitialEntropyCodesCommand(data, length, sampling_stride_length, num_histograms, histograms);
  RefineEntropyCodesCommand(data, length, sampling_stride_length, num_histograms, histograms, tmp);
  {
    uint8_t * block_ids = ((length) > 0 ? ((uint8_t *)BrotliAllocate((m), (length) * (sizeof(uint8_t)))) : ((void *)0));
    size_t num_blocks = 0;
    const size_t bitmaplen = (num_histograms + 7) >> 3;
    double * insert_cost = ((data_size * num_histograms) > 0 ? ((double *)BrotliAllocate((m), (data_size * num_histograms) * (sizeof(double)))) : ((void *)0));
    double * cost = ((num_histograms) > 0 ? ((double *)BrotliAllocate((m), (num_histograms) * (sizeof(double)))) : ((void *)0));
    uint8_t * switch_signal = ((length * bitmaplen) > 0 ? ((uint8_t *)BrotliAllocate((m), (length * bitmaplen) * (sizeof(uint8_t)))) : ((void *)0));
    uint16_t * new_id = ((num_histograms) > 0 ? ((uint16_t *)BrotliAllocate((m), (num_histograms) * (sizeof(uint16_t)))) : ((void *)0));
    const size_t iters = params->quality < 11 ? 3 : 10;
    size_t i;
    if ((!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0)) {
      return;
    }
    for (i = 0; i < iters; ++i) {
      num_blocks = FindBlocksCommand(data, length, block_switch_cost, num_histograms, histograms, insert_cost, cost, switch_signal, block_ids);
      num_histograms = RemapBlockIdsCommand(block_ids, length, new_id, num_histograms);
      BuildBlockHistogramsCommand(data, length, block_ids, num_histograms, histograms);
    }
    {
      BrotliFree((m), (insert_cost));
      insert_cost = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (cost));
      cost = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (switch_signal));
      switch_signal = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (new_id));
      new_id = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (histograms));
      histograms = ((void *)0);
    }
    ;
    ClusterBlocksCommand(m, data, length, num_blocks, block_ids, split);
    if ((!!0))
      return;
    {
      BrotliFree((m), (block_ids));
      block_ids = ((void *)0);
    }
    ;
  }
}

c_fn static void InitialEntropyCodesDistance(const uint16_t * data, size_t length, size_t stride, size_t num_histograms, HistogramDistance * histograms) {
  uint32_t seed = 7;
  size_t block_length = length / num_histograms;
  size_t i;
  ClearHistogramsDistance(histograms, num_histograms);
  for (i = 0; i < num_histograms; ++i) {
    size_t pos = length * i / num_histograms;
    if (i != 0) {
      pos += MyRand(&seed) % block_length;
    }
    if (pos + stride >= length) {
      pos = length - stride - 1;
    }
    HistogramAddVectorDistance(&histograms[i], data + pos, stride);
  }
}

c_fn static void RandomSampleDistance(uint32_t * seed, const uint16_t * data, size_t length, size_t stride, HistogramDistance * sample) {
  size_t pos = 0;
  if (stride >= length) {
    stride = length;
  } else {
    pos = MyRand(seed) % (length - stride + 1);
  }
  HistogramAddVectorDistance(sample, data + pos, stride);
}

c_fn static void RefineEntropyCodesDistance(const uint16_t * data, size_t length, size_t stride, size_t num_histograms, HistogramDistance * histograms, HistogramDistance * tmp) {
  size_t iters = kIterMulForRefining * length / stride + kMinItersForRefining;
  uint32_t seed = 7;
  size_t iter;
  iters = ((iters + num_histograms - 1) / num_histograms) * num_histograms;
  for (iter = 0; iter < iters; ++iter) {
    HistogramClearDistance(tmp);
    RandomSampleDistance(&seed, data, length, stride, tmp);
    HistogramAddHistogramDistance(&histograms[iter % num_histograms], tmp);
  }
}

c_fn static size_t FindBlocksDistance(const uint16_t * data, const size_t length, const double block_switch_bitcost, const size_t num_histograms, const HistogramDistance * histograms, double * insert_cost, double * cost, uint8_t * switch_signal, uint8_t * block_id) {
  const size_t alphabet_size = HistogramDataSizeDistance();
  const size_t bitmap_len = (num_histograms + 7) >> 3;
  size_t num_blocks = 1;
  size_t byte_ix;
  size_t i;
  size_t j;
  ;
  if (num_histograms <= 1) {
    for (i = 0; i < length; ++i) {
      block_id[i] = 0;
    }
    return 1;
  }
  memset(insert_cost, 0, (sizeof((insert_cost[0]))) * alphabet_size * num_histograms);
  for (i = 0; i < num_histograms; ++i) {
    insert_cost[i] = FastLog2((uint32_t)histograms[i].total_count_);
  }
  for (i = alphabet_size; i != 0; ) {
    .-i;
    for (j = 0; j < num_histograms; ++j) {
      insert_cost[i * num_histograms + j] = insert_cost[j] - BitCost(histograms[j].data_[i]);
    }
  }
  memset(cost, 0, (sizeof((cost[0]))) * num_histograms);
  memset(switch_signal, 0, (sizeof((switch_signal[0]))) * length * bitmap_len);
  for (byte_ix = 0; byte_ix < length; ++byte_ix) {
    size_t ix = byte_ix * bitmap_len;
    size_t symbol = data[byte_ix];
    size_t insert_cost_ix = symbol * num_histograms;
    double min_cost = __c_flt "9.9999999999999997E+98";
    double block_switch_cost = block_switch_bitcost;
    static const size_t prologue_length = 2000;
    static const double multiplier = __c_flt "0.070000000000000007" / 2000;
    size_t k;
    for (k = 0; k < num_histograms; ++k) {
      cost[k] += insert_cost[insert_cost_ix + k];
      if (cost[k] < min_cost) {
        min_cost = cost[k];
        block_id[byte_ix] = (uint8_t)k;
      }
    }
    if (byte_ix < prologue_length) {
      block_switch_cost *= __c_flt "0.77000000000000001" + multiplier * (double)byte_ix;
    }
    for (k = 0; k < num_histograms; ++k) {
      cost[k] -= min_cost;
      if (cost[k] >= block_switch_cost) {
        const uint8_t mask = (uint8_t)(1U << (k & 7));
        cost[k] = block_switch_cost;
        ;
        switch_signal[ix + (k >> 3)] |= mask;
      }
    }
  }
  byte_ix = length - 1;
  {
    size_t ix = byte_ix * bitmap_len;
    uint8_t cur_id = block_id[byte_ix];
    while (byte_ix > 0) {
      const uint8_t mask = (uint8_t)(1U << (cur_id & 7));
      ;
      .-byte_ix;
      ix -= bitmap_len;
      if (switch_signal[ix + (cur_id >> 3)] & mask) {
        if (cur_id != block_id[byte_ix]) {
          cur_id = block_id[byte_ix];
          ++num_blocks;
        }
      }
      block_id[byte_ix] = cur_id;
    }
  }
  return num_blocks;
}

c_fn static size_t RemapBlockIdsDistance(uint8_t * block_ids, const size_t length, uint16_t * new_id, const size_t num_histograms) {
  static const uint16_t kInvalidId = 256;
  uint16_t next_id = 0;
  size_t i;
  for (i = 0; i < num_histograms; ++i) {
    new_id[i] = kInvalidId;
  }
  for (i = 0; i < length; ++i) {
    ;
    if (new_id[block_ids[i]] == kInvalidId) {
      new_id[block_ids[i]] = next_id++;
    }
  }
  for (i = 0; i < length; ++i) {
    block_ids[i] = (uint8_t)new_id[block_ids[i]];
    ;
  }
  ;
  return next_id;
}

c_fn static void BuildBlockHistogramsDistance(const uint16_t * data, const size_t length, const uint8_t * block_ids, const size_t num_histograms, HistogramDistance * histograms) {
  size_t i;
  ClearHistogramsDistance(histograms, num_histograms);
  for (i = 0; i < length; ++i) {
    HistogramAddDistance(&histograms[block_ids[i]], data[i]);
  }
}

c_fn static void ClusterBlocksDistance(MemoryManager * m, const uint16_t * data, const size_t length, const size_t num_blocks, uint8_t * block_ids, BlockSplit * split) {
  uint32_t * histogram_symbols = ((num_blocks) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_blocks) * (sizeof(uint32_t)))) : ((void *)0));
  uint32_t * u32 = ((num_blocks + 4 * 64) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_blocks + 4 * 64) * (sizeof(uint32_t)))) : ((void *)0));
  const size_t expected_num_clusters = 16 * (num_blocks + 64 - 1) / 64;
  size_t all_histograms_size = 0;
  size_t all_histograms_capacity = expected_num_clusters;
  HistogramDistance * all_histograms = ((all_histograms_capacity) > 0 ? ((HistogramDistance *)BrotliAllocate((m), (all_histograms_capacity) * (sizeof(HistogramDistance)))) : ((void *)0));
  size_t cluster_size_size = 0;
  size_t cluster_size_capacity = expected_num_clusters;
  uint32_t * cluster_size = ((cluster_size_capacity) > 0 ? ((uint32_t *)BrotliAllocate((m), (cluster_size_capacity) * (sizeof(uint32_t)))) : ((void *)0));
  size_t num_clusters = 0;
  HistogramDistance * histograms = (((brotli_min_size_t((num_blocks), (64)))) > 0 ? ((HistogramDistance *)BrotliAllocate((m), ((brotli_min_size_t((num_blocks), (64)))) * (sizeof(HistogramDistance)))) : ((void *)0));
  size_t max_num_pairs = 64 * 64 / 2;
  size_t pairs_capacity = max_num_pairs + 1;
  HistogramPair * pairs = ((pairs_capacity) > 0 ? ((HistogramPair *)BrotliAllocate((m), (pairs_capacity) * (sizeof(HistogramPair)))) : ((void *)0));
  size_t pos = 0;
  uint32_t * clusters;
  size_t num_final_clusters;
  static const uint32_t kInvalidIndex = (~((uint32_t)0));
  uint32_t * new_index;
  size_t i;
  uint32_t *const restrict sizes = u32 ? (u32 + 0 * 64) : ((void *)0);
  uint32_t *const restrict new_clusters = u32 ? (u32 + 1 * 64) : ((void *)0);
  uint32_t *const restrict symbols = u32 ? (u32 + 2 * 64) : ((void *)0);
  uint32_t *const restrict remap = u32 ? (u32 + 3 * 64) : ((void *)0);
  uint32_t *const restrict block_lengths = u32 ? (u32 + 4 * 64) : ((void *)0);
  HistogramDistance * tmp = ((2) > 0 ? ((HistogramDistance *)BrotliAllocate((m), (2) * (sizeof(HistogramDistance)))) : ((void *)0));
  if ((!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0)) {
    return;
  }
  memset(u32, 0, (num_blocks + 4 * 64) * (sizeof(uint32_t)));
  {
    size_t block_idx = 0;
    for (i = 0; i < length; ++i) {
      ;
      ++block_lengths[block_idx];
      if (i + 1 == length || block_ids[i] != block_ids[i + 1]) {
        ++block_idx;
      }
    }
    ;
  }
  for (i = 0; i < num_blocks; i += 64) {
    const size_t num_to_combine = (brotli_min_size_t((num_blocks - i), (64)));
    size_t num_new_clusters;
    size_t j;
    for (j = 0; j < num_to_combine; ++j) {
      size_t k;
      size_t block_length = block_lengths[i + j];
      HistogramClearDistance(&histograms[j]);
      for (k = 0; k < block_length; ++k) {
        HistogramAddDistance(&histograms[j], data[pos++]);
      }
      histograms[j].bit_cost_ = BrotliPopulationCostDistance(&histograms[j]);
      new_clusters[j] = (uint32_t)j;
      symbols[j] = (uint32_t)j;
      sizes[j] = 1;
    }
    num_new_clusters = BrotliHistogramCombineDistance(histograms, tmp, sizes, symbols, new_clusters, pairs, num_to_combine, num_to_combine, 64, max_num_pairs);
    {
      if (all_histograms_capacity < (all_histograms_size + num_new_clusters)) {
        size_t _new_size = (all_histograms_capacity == 0) ? (all_histograms_size + num_new_clusters) : all_histograms_capacity;
        HistogramDistance * new_array;
        while (_new_size < (all_histograms_size + num_new_clusters))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((HistogramDistance *)BrotliAllocate(((m)), (_new_size) * (sizeof(HistogramDistance)))) : ((void *)0));
        if (!(!!0) && !(!!0) && all_histograms_capacity != 0)
          memcpy(new_array, all_histograms, all_histograms_capacity * (sizeof(HistogramDistance)));
        {
          BrotliFree(((m)), (all_histograms));
          all_histograms = ((void *)0);
        }
        ;
        all_histograms = new_array;
        all_histograms_capacity = _new_size;
      }
    }
    ;
    {
      if (cluster_size_capacity < (cluster_size_size + num_new_clusters)) {
        size_t _new_size = (cluster_size_capacity == 0) ? (cluster_size_size + num_new_clusters) : cluster_size_capacity;
        uint32_t * new_array;
        while (_new_size < (cluster_size_size + num_new_clusters))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((uint32_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint32_t)))) : ((void *)0));
        if (!(!!0) && !(!!0) && cluster_size_capacity != 0)
          memcpy(new_array, cluster_size, cluster_size_capacity * (sizeof(uint32_t)));
        {
          BrotliFree(((m)), (cluster_size));
          cluster_size = ((void *)0);
        }
        ;
        cluster_size = new_array;
        cluster_size_capacity = _new_size;
      }
    }
    ;
    if ((!!0))
      return;
    for (j = 0; j < num_new_clusters; ++j) {
      all_histograms[all_histograms_size++] = histograms[new_clusters[j]];
      cluster_size[cluster_size_size++] = sizes[new_clusters[j]];
      remap[new_clusters[j]] = (uint32_t)j;
    }
    for (j = 0; j < num_to_combine; ++j) {
      histogram_symbols[i + j] = (uint32_t)num_clusters + remap[symbols[j]];
    }
    num_clusters += num_new_clusters;
    ;
    ;
  }
  {
    BrotliFree((m), (histograms));
    histograms = ((void *)0);
  }
  ;
  max_num_pairs = (brotli_min_size_t((64 * num_clusters), ((num_clusters / 2) * num_clusters)));
  if (pairs_capacity < max_num_pairs + 1) {
    {
      BrotliFree((m), (pairs));
      pairs = ((void *)0);
    }
    ;
    pairs = ((max_num_pairs + 1) > 0 ? ((HistogramPair *)BrotliAllocate((m), (max_num_pairs + 1) * (sizeof(HistogramPair)))) : ((void *)0));
    if ((!!0) || (!!0))
      return;
  }
  clusters = ((num_clusters) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_clusters) * (sizeof(uint32_t)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  for (i = 0; i < num_clusters; ++i) {
    clusters[i] = (uint32_t)i;
  }
  num_final_clusters = BrotliHistogramCombineDistance(all_histograms, tmp, cluster_size, histogram_symbols, clusters, pairs, num_clusters, num_blocks, 256, max_num_pairs);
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
  new_index = ((num_clusters) > 0 ? ((uint32_t *)BrotliAllocate((m), (num_clusters) * (sizeof(uint32_t)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  for (i = 0; i < num_clusters; ++i)
    new_index[i] = kInvalidIndex;
  pos = 0;
  {
    uint32_t next_index = 0;
    for (i = 0; i < num_blocks; ++i) {
      size_t j;
      uint32_t best_out;
      double best_bits;
      HistogramClearDistance(tmp);
      for (j = 0; j < block_lengths[i]; ++j) {
        HistogramAddDistance(tmp, data[pos++]);
      }
      best_out = (i == 0) ? histogram_symbols[0] : histogram_symbols[i - 1];
      best_bits = BrotliHistogramBitCostDistanceDistance(tmp, &all_histograms[best_out], tmp + 1);
      for (j = 0; j < num_final_clusters; ++j) {
        const double cur_bits = BrotliHistogramBitCostDistanceDistance(tmp, &all_histograms[clusters[j]], tmp + 1);
        if (cur_bits < best_bits) {
          best_bits = cur_bits;
          best_out = clusters[j];
        }
      }
      histogram_symbols[i] = best_out;
      if (new_index[best_out] == kInvalidIndex) {
        new_index[best_out] = next_index++;
      }
    }
  }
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
  {
    BrotliFree((m), (all_histograms));
    all_histograms = ((void *)0);
  }
  ;
  {
    if (split->types_alloc_size < (num_blocks)) {
      size_t _new_size = (split->types_alloc_size == 0) ? (num_blocks) : split->types_alloc_size;
      uint8_t * new_array;
      while (_new_size < (num_blocks))
        _new_size *= 2;
      new_array = ((_new_size) > 0 ? ((uint8_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint8_t)))) : ((void *)0));
      if (!(!!0) && !(!!0) && split->types_alloc_size != 0)
        memcpy(new_array, split->types, split->types_alloc_size * (sizeof(uint8_t)));
      {
        BrotliFree(((m)), (split->types));
        split->types = ((void *)0);
      }
      ;
      split->types = new_array;
      split->types_alloc_size = _new_size;
    }
  }
  ;
  {
    if (split->lengths_alloc_size < (num_blocks)) {
      size_t _new_size = (split->lengths_alloc_size == 0) ? (num_blocks) : split->lengths_alloc_size;
      uint32_t * new_array;
      while (_new_size < (num_blocks))
        _new_size *= 2;
      new_array = ((_new_size) > 0 ? ((uint32_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint32_t)))) : ((void *)0));
      if (!(!!0) && !(!!0) && split->lengths_alloc_size != 0)
        memcpy(new_array, split->lengths, split->lengths_alloc_size * (sizeof(uint32_t)));
      {
        BrotliFree(((m)), (split->lengths));
        split->lengths = ((void *)0);
      }
      ;
      split->lengths = new_array;
      split->lengths_alloc_size = _new_size;
    }
  }
  ;
  if ((!!0))
    return;
  {
    uint32_t cur_length = 0;
    size_t block_idx = 0;
    uint8_t max_type = 0;
    for (i = 0; i < num_blocks; ++i) {
      cur_length += block_lengths[i];
      if (i + 1 == num_blocks || histogram_symbols[i] != histogram_symbols[i + 1]) {
        const uint8_t id = (uint8_t)new_index[histogram_symbols[i]];
        split->types[block_idx] = id;
        split->lengths[block_idx] = cur_length;
        max_type = (brotli_max_uint8_t((max_type), (id)));
        cur_length = 0;
        ++block_idx;
      }
    }
    split->num_blocks = block_idx;
    split->num_types = (size_t)max_type + 1;
  }
  {
    BrotliFree((m), (new_index));
    new_index = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (u32));
    u32 = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (histogram_symbols));
    histogram_symbols = ((void *)0);
  }
  ;
}

c_fn static void SplitByteVectorDistance(MemoryManager * m, const uint16_t * data, const size_t length, const size_t symbols_per_histogram, const size_t max_histograms, const size_t sampling_stride_length, const double block_switch_cost, const BrotliEncoderParams * params, BlockSplit * split) {
  const size_t data_size = HistogramDataSizeDistance();
  HistogramDistance * histograms;
  HistogramDistance * tmp;
  size_t num_histograms = length / symbols_per_histogram + 1;
  if (num_histograms > max_histograms) {
    num_histograms = max_histograms;
  }
  if (length == 0) {
    split->num_types = 1;
    return;
  }
  if (length < kMinLengthForBlockSplitting) {
    {
      if (split->types_alloc_size < (split->num_blocks + 1)) {
        size_t _new_size = (split->types_alloc_size == 0) ? (split->num_blocks + 1) : split->types_alloc_size;
        uint8_t * new_array;
        while (_new_size < (split->num_blocks + 1))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((uint8_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint8_t)))) : ((void *)0));
        if (!(!!0) && !(!!0) && split->types_alloc_size != 0)
          memcpy(new_array, split->types, split->types_alloc_size * (sizeof(uint8_t)));
        {
          BrotliFree(((m)), (split->types));
          split->types = ((void *)0);
        }
        ;
        split->types = new_array;
        split->types_alloc_size = _new_size;
      }
    }
    ;
    {
      if (split->lengths_alloc_size < (split->num_blocks + 1)) {
        size_t _new_size = (split->lengths_alloc_size == 0) ? (split->num_blocks + 1) : split->lengths_alloc_size;
        uint32_t * new_array;
        while (_new_size < (split->num_blocks + 1))
          _new_size *= 2;
        new_array = ((_new_size) > 0 ? ((uint32_t *)BrotliAllocate(((m)), (_new_size) * (sizeof(uint32_t)))) : ((void *)0));
        if (!(!!0) && !(!!0) && split->lengths_alloc_size != 0)
          memcpy(new_array, split->lengths, split->lengths_alloc_size * (sizeof(uint32_t)));
        {
          BrotliFree(((m)), (split->lengths));
          split->lengths = ((void *)0);
        }
        ;
        split->lengths = new_array;
        split->lengths_alloc_size = _new_size;
      }
    }
    ;
    if ((!!0))
      return;
    split->num_types = 1;
    split->types[split->num_blocks] = 0;
    split->lengths[split->num_blocks] = (uint32_t)length;
    split->num_blocks++;
    return;
  }
  histograms = ((num_histograms + 1) > 0 ? ((HistogramDistance *)BrotliAllocate((m), (num_histograms + 1) * (sizeof(HistogramDistance)))) : ((void *)0));
  if ((!!0) || (!!0))
    return;
  tmp = histograms + num_histograms;
  InitialEntropyCodesDistance(data, length, sampling_stride_length, num_histograms, histograms);
  RefineEntropyCodesDistance(data, length, sampling_stride_length, num_histograms, histograms, tmp);
  {
    uint8_t * block_ids = ((length) > 0 ? ((uint8_t *)BrotliAllocate((m), (length) * (sizeof(uint8_t)))) : ((void *)0));
    size_t num_blocks = 0;
    const size_t bitmaplen = (num_histograms + 7) >> 3;
    double * insert_cost = ((data_size * num_histograms) > 0 ? ((double *)BrotliAllocate((m), (data_size * num_histograms) * (sizeof(double)))) : ((void *)0));
    double * cost = ((num_histograms) > 0 ? ((double *)BrotliAllocate((m), (num_histograms) * (sizeof(double)))) : ((void *)0));
    uint8_t * switch_signal = ((length * bitmaplen) > 0 ? ((uint8_t *)BrotliAllocate((m), (length * bitmaplen) * (sizeof(uint8_t)))) : ((void *)0));
    uint16_t * new_id = ((num_histograms) > 0 ? ((uint16_t *)BrotliAllocate((m), (num_histograms) * (sizeof(uint16_t)))) : ((void *)0));
    const size_t iters = params->quality < 11 ? 3 : 10;
    size_t i;
    if ((!!0) || (!!0) || (!!0) || (!!0) || (!!0) || (!!0)) {
      return;
    }
    for (i = 0; i < iters; ++i) {
      num_blocks = FindBlocksDistance(data, length, block_switch_cost, num_histograms, histograms, insert_cost, cost, switch_signal, block_ids);
      num_histograms = RemapBlockIdsDistance(block_ids, length, new_id, num_histograms);
      BuildBlockHistogramsDistance(data, length, block_ids, num_histograms, histograms);
    }
    {
      BrotliFree((m), (insert_cost));
      insert_cost = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (cost));
      cost = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (switch_signal));
      switch_signal = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (new_id));
      new_id = ((void *)0);
    }
    ;
    {
      BrotliFree((m), (histograms));
      histograms = ((void *)0);
    }
    ;
    ClusterBlocksDistance(m, data, length, num_blocks, block_ids, split);
    if ((!!0))
      return;
    {
      BrotliFree((m), (block_ids));
      block_ids = ((void *)0);
    }
    ;
  }
}

c_fn void C2L_HIDDEN BrotliInitBlockSplit(BlockSplit * self) {
  self->num_types = 0;
  self->num_blocks = 0;
  self->types = 0;
  self->lengths = 0;
  self->types_alloc_size = 0;
  self->lengths_alloc_size = 0;
}

c_fn void C2L_HIDDEN BrotliDestroyBlockSplit(MemoryManager * m, BlockSplit * self) {
  {
    BrotliFree((m), (self->types));
    self->types = ((void *)0);
  }
  ;
  {
    BrotliFree((m), (self->lengths));
    self->lengths = ((void *)0);
  }
  ;
}

c_fn void C2L_HIDDEN BrotliSplitBlock(MemoryManager * m, const Command * cmds, const size_t num_commands, const uint8_t * data, const size_t pos, const size_t mask, const BrotliEncoderParams * params, BlockSplit * literal_split, BlockSplit * insert_and_copy_split, BlockSplit * dist_split) {
  {
    size_t literals_count = CountLiterals(cmds, num_commands);
    uint8_t * literals = ((literals_count) > 0 ? ((uint8_t *)BrotliAllocate((m), (literals_count) * (sizeof(uint8_t)))) : ((void *)0));
    if ((!!0) || (!!0))
      return;
    CopyLiteralsToByteArray(cmds, num_commands, data, pos, mask, literals);
    SplitByteVectorLiteral(m, literals, literals_count, kSymbolsPerLiteralHistogram, kMaxLiteralHistograms, kLiteralStrideLength, kLiteralBlockSwitchCost, params, literal_split);
    if ((!!0))
      return;
    {
      BrotliFree((m), (literals));
      literals = ((void *)0);
    }
    ;
  }
  {
    uint16_t * insert_and_copy_codes = ((num_commands) > 0 ? ((uint16_t *)BrotliAllocate((m), (num_commands) * (sizeof(uint16_t)))) : ((void *)0));
    size_t i;
    if ((!!0) || (!!0))
      return;
    for (i = 0; i < num_commands; ++i) {
      insert_and_copy_codes[i] = cmds[i].cmd_prefix_;
    }
    SplitByteVectorCommand(m, insert_and_copy_codes, num_commands, kSymbolsPerCommandHistogram, kMaxCommandHistograms, kCommandStrideLength, kCommandBlockSwitchCost, params, insert_and_copy_split);
    if ((!!0))
      return;
    {
      BrotliFree((m), (insert_and_copy_codes));
      insert_and_copy_codes = ((void *)0);
    }
    ;
  }
  {
    uint16_t * distance_prefixes = ((num_commands) > 0 ? ((uint16_t *)BrotliAllocate((m), (num_commands) * (sizeof(uint16_t)))) : ((void *)0));
    size_t j = 0;
    size_t i;
    if ((!!0) || (!!0))
      return;
    for (i = 0; i < num_commands; ++i) {
      const Command * cmd = &cmds[i];
      if (CommandCopyLen(cmd) && cmd->cmd_prefix_ >= 128) {
        distance_prefixes[j++] = cmd->dist_prefix_ & 1023;
      }
    }
    SplitByteVectorDistance(m, distance_prefixes, j, kSymbolsPerDistanceHistogram, kMaxCommandHistograms, kDistanceStrideLength, kDistanceBlockSwitchCost, params, dist_split);
    if ((!!0))
      return;
    {
      BrotliFree((m), (distance_prefixes));
      distance_prefixes = ((void *)0);
    }
    ;
  }
}

c_tu_end sourceTU

end Brotli.BlockSplitter
