import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.BackwardReferences

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/enc/backward_references.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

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

c_proto void C2L_HIDDEN BrotliCreateBackwardReferences(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals);

c_global C2L_HIDDEN const uint8_t kIsBase64[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 0, 0, 0, 0, 0, 0,
  0, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 0, 0, 0, 0,
  0, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
};

c_global static const size_t kBase64TriggerLen = 8;

c_pp "static inline int IsBase64Char(uint8_t) __attribute__((always_inline));"
c_fn static inline int IsBase64Char(uint8_t c) {
  return (!!(kIsBase64[c]) ? 1 : 0);
}

c_pp "static inline int MatchTrigger(const uint8_t *, size_t, size_t) __attribute__((always_inline));"
c_fn static inline int MatchTrigger(const uint8_t * ringbuffer, size_t mask, size_t pos) {
  const char * trigger = ";base64,";
  size_t i;
  for (i = 0; i < kBase64TriggerLen; ++i) {
    if (ringbuffer[(pos + i) & mask] != trigger[i])
      return 0;
  }
  return 1;
}

c_global static const uint64_t kBase64Trigger64 = ((((uint64_t)(741619301U)) << 32) | 1935761979U);

c_fn static size_t FindNextBase64Trigger(const uint8_t * ringbuffer, size_t mask, size_t pos, size_t end) {
  while (pos + kBase64TriggerLen <= end) {
    size_t ringbuffer_size = mask + 1;
    size_t pos_index = pos & mask;
    size_t contiguous_len = ringbuffer_size - pos_index;
    size_t max_scan_len = end - pos;
    size_t scan_len = (brotli_min_size_t((contiguous_len), (max_scan_len)));
    const uint8_t * p = (const uint8_t *)memchr(&ringbuffer[pos_index], ';', scan_len);
    if (p != ((void *)0)) {
      size_t offset = (size_t)(p - &ringbuffer[pos_index]);
      if (offset + kBase64TriggerLen <= scan_len) {
        if (BrotliUnalignedRead64(p) == kBase64Trigger64) {
          return pos + offset;
        }
      } else
        if (pos + offset + kBase64TriggerLen <= end) {
          if (MatchTrigger(ringbuffer, mask, pos + offset)) {
            return pos + offset;
          }
        } else {
          return end;
        }
      pos += offset + 1;
    } else {
      pos += scan_len;
    }
  }
  return end;
}

c_pp "static inline int CompareRingbuffer(const uint8_t *, size_t, size_t, size_t, size_t) __attribute__((always_inline));"
c_fn static inline int CompareRingbuffer(const uint8_t * ringbuffer, size_t mask, size_t pos1, size_t pos2, size_t len) {
  size_t idx1 = pos1 & mask;
  size_t idx2 = pos2 & mask;
  if (idx1 + len <= mask + 1 && idx2 + len <= mask + 1) {
    return (!!(memcmp(&ringbuffer[idx1], &ringbuffer[idx2], len) == 0) ? 1 : 0);
  }
  while (len > 0) {
    size_t chunk1 = mask + 1 - (pos1 & mask);
    size_t chunk2 = mask + 1 - (pos2 & mask);
    size_t chunk = (brotli_min_size_t((len), ((brotli_min_size_t((chunk1), (chunk2))))));
    if (memcmp(&ringbuffer[pos1 & mask], &ringbuffer[pos2 & mask], chunk) != 0) {
      return 0;
    }
    pos1 += chunk;
    pos2 += chunk;
    len -= chunk;
  }
  return 1;
}

c_pp "static inline size_t ComputeDistanceCode(size_t, size_t, const int *) __attribute__((always_inline));"
c_fn static inline size_t ComputeDistanceCode(size_t distance, size_t max_distance, const int * dist_cache) {
  if (distance <= max_distance) {
    size_t distance_plus_3 = distance + 3;
    size_t offset0 = distance_plus_3 - (size_t)dist_cache[0];
    size_t offset1 = distance_plus_3 - (size_t)dist_cache[1];
    if (distance == (size_t)dist_cache[0]) {
      return 0;
    } else
      if (distance == (size_t)dist_cache[1]) {
        return 1;
      } else
        if (offset0 < 7) {
          return (158663784 >> (4 * offset0)) & 15;
        } else
          if (offset1 < 7) {
            return (266017486 >> (4 * offset1)) & 15;
          } else
            if (distance == (size_t)dist_cache[2]) {
              return 2;
            } else
              if (distance == (size_t)dist_cache[3]) {
                return 3;
              }
  }
  return distance + 16 - 1;
}

c_pp "static void CreateBackwardReferencesNH2(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH2(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H2 * privat = &hasher->privat._H2;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH2() ? position + num_bytes - StoreLookaheadH2() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH2(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH2() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH2(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH2(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH2(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH2() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH2(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH2(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH2() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH2(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH2() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH2(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH3(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH3(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H3 * privat = &hasher->privat._H3;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH3() ? position + num_bytes - StoreLookaheadH3() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH3(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH3() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH3(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH3(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH3(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH3() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH3(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH3(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH3() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH3(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH3() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH3(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH4(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH4(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H4 * privat = &hasher->privat._H4;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH4() ? position + num_bytes - StoreLookaheadH4() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH4(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH4() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH4(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH4(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH4(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH4() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH4(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH4(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH4() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH4(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH4() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH4(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH5(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH5(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H5 * privat = &hasher->privat._H5;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH5() ? position + num_bytes - StoreLookaheadH5() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH5(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH5() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH5(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH5(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH5(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH5() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH5(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH5(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH5() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH5(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH5() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH5(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH6(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH6(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H6 * privat = &hasher->privat._H6;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH6() ? position + num_bytes - StoreLookaheadH6() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH6(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH6() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH6(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH6(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH6(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH6() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH6(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH6(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH6() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH6(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH6() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH6(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH40(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH40(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H40 * privat = &hasher->privat._H40;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH40() ? position + num_bytes - StoreLookaheadH40() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH40(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH40() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH40(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH40(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH40(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH40() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH40(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH40(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH40() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH40(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH40() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH40(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH41(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH41(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H41 * privat = &hasher->privat._H41;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH41() ? position + num_bytes - StoreLookaheadH41() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH41(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH41() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH41(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH41(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH41(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH41() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH41(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH41(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH41() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH41(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH41() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH41(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH42(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH42(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H42 * privat = &hasher->privat._H42;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH42() ? position + num_bytes - StoreLookaheadH42() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH42(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH42() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH42(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH42(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH42(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH42() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH42(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH42(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH42() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH42(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH42() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH42(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH54(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH54(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H54 * privat = &hasher->privat._H54;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH54() ? position + num_bytes - StoreLookaheadH54() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH54(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH54() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH54(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH54(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH54(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH54() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH54(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH54(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH54() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH54(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH54() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH54(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH35(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH35(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H35 * privat = &hasher->privat._H35;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH35() ? position + num_bytes - StoreLookaheadH35() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH35(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH35() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH35(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH35(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH35(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH35() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH35(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH35(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH35() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH35(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH35() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH35(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH55(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH55(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H55 * privat = &hasher->privat._H55;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH55() ? position + num_bytes - StoreLookaheadH55() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH55(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH55() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH55(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH55(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH55(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH55() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH55(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH55(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH55() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH55(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH55() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH55(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH65(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH65(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H65 * privat = &hasher->privat._H65;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH65() ? position + num_bytes - StoreLookaheadH65() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH65(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH65() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH65(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH65(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH65(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH65() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH65(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH65(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH65() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH65(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH65() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH65(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH58(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH58(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H58 * privat = &hasher->privat._H58;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH58() ? position + num_bytes - StoreLookaheadH58() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH58(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH58() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH58(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH58(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH58(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH58() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH58(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH58(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH58() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH58(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH58() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH58(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH59(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH59(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H59 * privat = &hasher->privat._H59;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH59() ? position + num_bytes - StoreLookaheadH59() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  PreparedDictionaryProbe dict_probes[16];
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH59(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH59() < pos_end) {
    if (position >= next_base64_pos) {
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      if (length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
      }
      insert_length += (scan_pos - position);
      position = scan_pos;
      if (hasher->common.num_base64_regions < params->max_base64_regions) {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
      } else {
        next_base64_pos = pos_end;
      }
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    if (0) {
      PrefetchCompoundDictionaryMatchOpt(&params->dictionary.compound, ringbuffer, ringbuffer_mask, position, dict_probes);
    }
    FindLongestMatchH59(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0) {
      LookupCompoundDictionaryMatchOpt(&params->dictionary.compound, dict_probes, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : (brotli_min_size_t((MinimumBetterLength(sr.score + cost_diff_lazy - 1)), (max_length)));
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        if (0) {
          PrefetchCompoundDictionaryMatchOpt(&params->dictionary.compound, ringbuffer, ringbuffer_mask, position + 1, dict_probes);
        }
        FindLongestMatchH59(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0) {
          LookupCompoundDictionaryMatchOpt(&params->dictionary.compound, dict_probes, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH59() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH59(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        if (0) {
          PrefetchCompoundDictionaryHeadsOpt(&params->dictionary.compound, ringbuffer, ringbuffer_mask, range_end);
        }
        StoreRangeH59(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH59() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH59(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH59() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH59(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesNH68(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesNH68(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H68 * privat = &hasher->privat._H68;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH68() ? position + num_bytes - StoreLookaheadH68() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH68(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH68() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH68(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH68(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (0 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH68(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (0 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH68() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH68(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH68(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH68() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH68(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH68() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH68(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH3(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH3(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H3 * privat = &hasher->privat._H3;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH3() ? position + num_bytes - StoreLookaheadH3() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH3(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH3() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH3(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH3(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH3(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH3() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH3(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH3(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH3() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH3(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH3() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH3(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH4(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH4(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H4 * privat = &hasher->privat._H4;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH4() ? position + num_bytes - StoreLookaheadH4() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH4(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH4() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH4(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH4(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH4(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH4() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH4(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH4(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH4() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH4(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH4() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH4(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH5(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH5(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H5 * privat = &hasher->privat._H5;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH5() ? position + num_bytes - StoreLookaheadH5() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH5(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH5() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH5(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH5(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH5(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH5() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH5(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH5(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH5() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH5(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH5() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH5(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH6(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH6(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H6 * privat = &hasher->privat._H6;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH6() ? position + num_bytes - StoreLookaheadH6() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH6(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH6() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH6(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH6(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH6(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH6() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH6(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH6(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH6() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH6(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH6() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH6(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH40(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH40(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H40 * privat = &hasher->privat._H40;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH40() ? position + num_bytes - StoreLookaheadH40() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH40(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH40() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH40(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH40(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH40(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH40() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH40(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH40(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH40() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH40(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH40() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH40(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH41(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH41(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H41 * privat = &hasher->privat._H41;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH41() ? position + num_bytes - StoreLookaheadH41() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH41(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH41() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH41(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH41(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH41(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH41() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH41(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH41(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH41() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH41(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH41() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH41(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH42(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH42(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H42 * privat = &hasher->privat._H42;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH42() ? position + num_bytes - StoreLookaheadH42() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH42(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH42() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH42(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH42(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH42(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH42() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH42(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH42(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH42() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH42(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH42() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH42(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH55(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH55(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H55 * privat = &hasher->privat._H55;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH55() ? position + num_bytes - StoreLookaheadH55() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH55(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH55() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH55(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH55(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH55(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH55() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH55(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH55(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH55() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH55(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH55() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH55(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH65(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH65(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H65 * privat = &hasher->privat._H65;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH65() ? position + num_bytes - StoreLookaheadH65() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH65(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH65() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH65(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH65(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH65(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH65() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH65(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH65(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH65() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH65(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH65() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH65(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH58(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH58(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H58 * privat = &hasher->privat._H58;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH58() ? position + num_bytes - StoreLookaheadH58() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH58(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH58() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH58(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH58(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH58(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH58() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH58(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH58(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH58() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH58(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH58() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH58(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH59(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH59(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H59 * privat = &hasher->privat._H59;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH59() ? position + num_bytes - StoreLookaheadH59() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  PreparedDictionaryProbe dict_probes[16];
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH59(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH59() < pos_end) {
    if (position >= next_base64_pos) {
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      if (length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
      }
      insert_length += (scan_pos - position);
      position = scan_pos;
      if (hasher->common.num_base64_regions < params->max_base64_regions) {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
      } else {
        next_base64_pos = pos_end;
      }
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    if (1) {
      PrefetchCompoundDictionaryMatchOpt(&params->dictionary.compound, ringbuffer, ringbuffer_mask, position, dict_probes);
    }
    FindLongestMatchH59(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1) {
      LookupCompoundDictionaryMatchOpt(&params->dictionary.compound, dict_probes, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : (brotli_min_size_t((MinimumBetterLength(sr.score + cost_diff_lazy - 1)), (max_length)));
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        if (1) {
          PrefetchCompoundDictionaryMatchOpt(&params->dictionary.compound, ringbuffer, ringbuffer_mask, position + 1, dict_probes);
        }
        FindLongestMatchH59(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1) {
          LookupCompoundDictionaryMatchOpt(&params->dictionary.compound, dict_probes, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH59() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH59(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        if (1) {
          PrefetchCompoundDictionaryHeadsOpt(&params->dictionary.compound, ringbuffer, ringbuffer_mask, range_end);
        }
        StoreRangeH59(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH59() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH59(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH59() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH59(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_pp "static void CreateBackwardReferencesDH68(size_t, size_t, const uint8_t *, size_t, ContextLut, const BrotliEncoderParams *, Hasher *, int *, size_t *, Command *, size_t *, size_t *) __attribute__((noinline));"
c_fn static void CreateBackwardReferencesDH68(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  H68 * privat = &hasher->privat._H68;
  const size_t max_backward_limit = (((size_t)1 << (params->lgwin)) - 16);
  const size_t position_offset = params->stream_offset;
  const Command *const orig_commands = commands;
  size_t insert_length = *last_insert_len;
  const size_t pos_end = position + num_bytes;
  const size_t store_end = num_bytes >= StoreLookaheadH68() ? position + num_bytes - StoreLookaheadH68() + 1 : position;
  const size_t random_heuristics_window_size = LiteralSpreeLengthForSparseSearch(params);
  size_t apply_random_heuristics = position + random_heuristics_window_size;
  const size_t gap = params->dictionary.compound.total_size;
  const size_t kMinScore = (30 * 8 * (sizeof(size_t))) + 100;
  PrepareDistanceCacheH68(privat, dist_cache);
  size_t next_base64_pos = pos_end;
  size_t base64_end = 0;
  if (params->base64_mode && hasher->common.num_base64_regions < params->max_base64_regions) {
    next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
  }
  while (position + HashTypeLengthH68() < pos_end) {
    if (position >= next_base64_pos) {
      if (position > next_base64_pos) {
        size_t payload_end = next_base64_pos + kBase64TriggerLen;
        while (payload_end < pos_end && IsBase64Char(ringbuffer[payload_end & ringbuffer_mask])) {
          payload_end++;
        }
        if (payload_end - (next_base64_pos + kBase64TriggerLen) >= params->min_base64_region_len) {
          base64_end = payload_end;
        }
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, (brotli_max_size_t((position), (payload_end))), pos_end);
        if (position < next_base64_pos) {
          goto skip_base64_trigger;
        }
      }
      size_t scan_pos = position + kBase64TriggerLen;
      size_t first_equal_pos = 0;
      while (scan_pos < pos_end) {
        uint8_t c = ringbuffer[scan_pos & ringbuffer_mask];
        if (IsBase64Char(c)) {
          if (first_equal_pos != 0) {
            scan_pos = first_equal_pos;
            break;
          }
          scan_pos++;
        } else
          if (c == '=') {
            if (first_equal_pos == 0) {
              first_equal_pos = scan_pos;
            }
            scan_pos++;
          } else {
            break;
          }
      }
      size_t start_pos = position + kBase64TriggerLen;
      size_t length = scan_pos - start_pos;
      while (length > 0 && ringbuffer[(start_pos + length - 1) & ringbuffer_mask] == '=') {
        length.-;
      }
      int is_dupe = 0;
      size_t copy_len = scan_pos - position;
      size_t dupe_dist = 0;
      if (length > 0 && hasher->common.num_base64_regions > 0) {
        size_t r = hasher->common.num_base64_regions;
        while (r > 0) {
          .-r;
          size_t prev_start = hasher->common.base64_regions[r].start_literal_pos;
          size_t prev_length = hasher->common.base64_regions[r].length;
          if (prev_length != length) {
            continue;
          }
          size_t prev_pos = prev_start - kBase64TriggerLen;
          size_t distance = position - prev_pos;
          if (distance == 0 || distance > max_backward_limit) {
            continue;
          }
          if (CompareRingbuffer(ringbuffer, ringbuffer_mask, prev_pos, position, copy_len)) {
            is_dupe = 1;
            dupe_dist = distance;
            break;
          }
        }
      }
      if (is_dupe) {
        size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
        size_t distance_code = ComputeDistanceCode(dupe_dist, dictionary_start + gap, dist_cache);
        if ((dupe_dist <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)dupe_dist;
          PrepareDistanceCacheH68(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, copy_len, 0, distance_code);
        *num_literals += insert_length;
        insert_length = 0;
        position = scan_pos;
        apply_random_heuristics = position + 2 * copy_len + random_heuristics_window_size;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      }
      if (length >= params->min_base64_region_len && length > 0) {
        hasher->common.base64_regions[hasher->common.num_base64_regions].start_literal_pos = start_pos;
        hasher->common.base64_regions[hasher->common.num_base64_regions].length = length;
        hasher->common.num_base64_regions++;
        insert_length += (scan_pos - position);
        position = scan_pos;
        if (hasher->common.num_base64_regions < params->max_base64_regions) {
          next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position, pos_end);
        } else {
          next_base64_pos = pos_end;
        }
        continue;
      } else {
        next_base64_pos = FindNextBase64Trigger(ringbuffer, ringbuffer_mask, position + 1, pos_end);
        goto skip_base64_trigger;
      }
    }
    skip_base64_trigger:
    ;
    if (position < base64_end && position > apply_random_heuristics) {
      insert_length += base64_end - position;
      position = base64_end;
      continue;
    }
    size_t max_length = pos_end - position;
    size_t max_distance = (brotli_min_size_t((position), (max_backward_limit)));
    size_t dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
    HasherSearchResult sr;
    int dict_id = 0;
    uint8_t p1 = 0;
    uint8_t p2 = 0;
    if (params->dictionary.contextual.context_based) {
      p1 = position >= 1 ? ringbuffer[(size_t)(position - 1) & ringbuffer_mask] : 0;
      p2 = position >= 2 ? ringbuffer[(size_t)(position - 2) & ringbuffer_mask] : 0;
      dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
    }
    sr.len = 0;
    sr.len_code_delta = 0;
    sr.distance = 0;
    sr.score = kMinScore;
    FindLongestMatchH68(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr);
    if (1 && position >= base64_end) {
      LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position, max_length, dictionary_start, params->dist.max_distance, &sr);
    }
    if (sr.score > kMinScore) {
      int delayed_backward_references_in_row = 0;
      .-max_length;
      for (; ; .-max_length) {
        const size_t cost_diff_lazy = 175;
        HasherSearchResult sr2;
        sr2.len = params->quality < 5 ? (brotli_min_size_t((sr.len - 1), (max_length))) : 0;
        sr2.len_code_delta = 0;
        sr2.distance = 0;
        sr2.score = kMinScore;
        max_distance = (brotli_min_size_t((position + 1), (max_backward_limit)));
        dictionary_start = (brotli_min_size_t((position + 1 + position_offset), (max_backward_limit)));
        if (params->dictionary.contextual.context_based) {
          p2 = p1;
          p1 = ringbuffer[position & ringbuffer_mask];
          dict_id = params->dictionary.contextual.context_map[((literal_context_lut)[p1] | ((literal_context_lut) + 256)[p2])];
        }
        FindLongestMatchH68(privat, params->dictionary.contextual.dict[dict_id], ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, max_distance, dictionary_start + gap, params->dist.max_distance, &sr2);
        if (1 && position + 1 >= base64_end) {
          LookupCompoundDictionaryMatch(&params->dictionary.compound, ringbuffer, ringbuffer_mask, dist_cache, position + 1, max_length, dictionary_start, params->dist.max_distance, &sr2);
        }
        if (sr2.score >= sr.score + cost_diff_lazy) {
          ++position;
          ++insert_length;
          sr = sr2;
          if (++delayed_backward_references_in_row < 4 && position + HashTypeLengthH68() < pos_end) {
            continue;
          }
        }
        break;
      }
      apply_random_heuristics = position + 2 * sr.len + random_heuristics_window_size;
      dictionary_start = (brotli_min_size_t((position + position_offset), (max_backward_limit)));
      {
        size_t distance_code = ComputeDistanceCode(sr.distance, dictionary_start + gap, dist_cache);
        if ((sr.distance <= (dictionary_start + gap)) && distance_code > 0) {
          dist_cache[3] = dist_cache[2];
          dist_cache[2] = dist_cache[1];
          dist_cache[1] = dist_cache[0];
          dist_cache[0] = (int)sr.distance;
          PrepareDistanceCacheH68(privat, dist_cache);
        }
        InitCommand(commands++, &params->dist, insert_length, sr.len, sr.len_code_delta, distance_code);
      }
      *num_literals += insert_length;
      insert_length = 0;
      {
        size_t range_start = position + 2;
        size_t range_end = (brotli_min_size_t((position + sr.len), (store_end)));
        if (sr.distance < (sr.len >> 2)) {
          range_start = (brotli_min_size_t((range_end), ((brotli_max_size_t((range_start), (position + sr.len - (sr.distance << 2)))))));
        }
        StoreRangeH68(privat, ringbuffer, ringbuffer_mask, range_start, range_end);
      }
      position += sr.len;
    } else {
      ++insert_length;
      ++position;
      if (position > apply_random_heuristics) {
        if (position > apply_random_heuristics + 4 * random_heuristics_window_size) {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH68() - 1), (4)));
          size_t pos_jump = (brotli_min_size_t((position + 16), (pos_end - kMargin)));
          for (; position < pos_jump; position += 4) {
            StoreH68(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 4;
          }
        } else {
          const size_t kMargin = (brotli_max_size_t((StoreLookaheadH68() - 1), (2)));
          size_t pos_jump = (brotli_min_size_t((position + 8), (pos_end - kMargin)));
          for (; position < pos_jump; position += 2) {
            StoreH68(privat, ringbuffer, ringbuffer_mask, position);
            insert_length += 2;
          }
        }
      }
    }
  }
  insert_length += pos_end - position;
  *last_insert_len = insert_length;
  *num_commands += (size_t)(commands - orig_commands);
}

c_fn void C2L_HIDDEN BrotliCreateBackwardReferences(size_t num_bytes, size_t position, const uint8_t * ringbuffer, size_t ringbuffer_mask, ContextLut literal_context_lut, const BrotliEncoderParams * params, Hasher * hasher, int * dist_cache, size_t * last_insert_len, Command * commands, size_t * num_commands, size_t * num_literals) {
  if (params->dictionary.compound.num_chunks != 0) {
    switch (params->hasher.type) {
    case 3:
      CreateBackwardReferencesDH3(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 4:
      CreateBackwardReferencesDH4(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 5:
      CreateBackwardReferencesDH5(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 6:
      CreateBackwardReferencesDH6(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 58:
      CreateBackwardReferencesDH58(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 59:
      CreateBackwardReferencesDH59(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 68:
      CreateBackwardReferencesDH68(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 40:
      CreateBackwardReferencesDH40(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 41:
      CreateBackwardReferencesDH41(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 42:
      CreateBackwardReferencesDH42(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 55:
      CreateBackwardReferencesDH55(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    case 65:
      CreateBackwardReferencesDH65(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
    return;
    default:
      ;
    break;
    }
  }
  switch (params->hasher.type) {
  case 2:
    CreateBackwardReferencesNH2(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 3:
    CreateBackwardReferencesNH3(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 4:
    CreateBackwardReferencesNH4(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 5:
    CreateBackwardReferencesNH5(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 6:
    CreateBackwardReferencesNH6(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 40:
    CreateBackwardReferencesNH40(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 41:
    CreateBackwardReferencesNH41(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 42:
    CreateBackwardReferencesNH42(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 54:
    CreateBackwardReferencesNH54(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 58:
    CreateBackwardReferencesNH58(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 59:
    CreateBackwardReferencesNH59(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 68:
    CreateBackwardReferencesNH68(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 35:
    CreateBackwardReferencesNH35(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 55:
    CreateBackwardReferencesNH55(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  case 65:
    CreateBackwardReferencesNH65(num_bytes, position, ringbuffer, ringbuffer_mask, literal_context_lut, params, hasher, dist_cache, last_insert_len, commands, num_commands, num_literals);
  return;
  default:
    ;
  break;
  }
}

c_tu_end sourceTU

end Brotli.BackwardReferences
