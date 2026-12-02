import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.CompressFragmentTwoPass

open C99

c_link_alias C2L_HIDDEN := hidden


c_tu_begin sourceTU "c/enc/compress_fragment_two_pass.c"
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

c_proto void C2L_HIDDEN BrotliCreateHuffmanTree(const uint32_t * data, const size_t length, const int tree_limit, HuffmanTree * tree, uint8_t * depth);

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

c_pp "static inline uint32_t Hash(const uint8_t *, size_t, size_t) __attribute__((always_inline));"
c_fn static inline uint32_t Hash(const uint8_t * p, size_t shift, size_t length) {
  const uint64_t h = (BrotliUnalignedRead64(p) << ((8 - length) * 8)) * kHashMul32;
  return (uint32_t)(h >> shift);
}

c_pp "static inline uint32_t HashBytesAtOffset(uint64_t, size_t, size_t, size_t) __attribute__((always_inline));"
c_fn static inline uint32_t HashBytesAtOffset(uint64_t v, size_t offset, size_t shift, size_t length) {
  ;
  {
    const uint64_t h = ((v >> (8 * offset)) << ((8 - length) * 8)) * kHashMul32;
    return (uint32_t)(h >> shift);
  }
}

c_pp "static inline int IsMatch(const uint8_t *, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline int IsMatch(const uint8_t * p1, const uint8_t * p2, size_t length) {
  if (BrotliUnalignedRead32(p1) == BrotliUnalignedRead32(p2)) {
    if (length == 4)
      return 1;
    return (!!(p1[4] == p2[4] && p1[5] == p2[5]) ? 1 : 0);
  }
  return 0;
}

c_fn static void BuildAndStoreCommandPrefixCode(BrotliTwoPassArena * s, size_t * storage_ix, uint8_t * storage) {
  memset(s->tmp_depth, 0, (sizeof((s->tmp_depth))));
  BrotliCreateHuffmanTree(s->cmd_histo, 64, 15, s->tmp_tree, s->cmd_depth);
  BrotliCreateHuffmanTree(&s->cmd_histo[64], 64, 14, s->tmp_tree, &s->cmd_depth[64]);
  memcpy(s->tmp_depth, s->cmd_depth + 24, 24);
  memcpy(s->tmp_depth + 24, s->cmd_depth, 8);
  memcpy(s->tmp_depth + 32, s->cmd_depth + 48, 8);
  memcpy(s->tmp_depth + 40, s->cmd_depth + 8, 8);
  memcpy(s->tmp_depth + 48, s->cmd_depth + 56, 8);
  memcpy(s->tmp_depth + 56, s->cmd_depth + 16, 8);
  BrotliConvertBitDepthsToSymbols(s->tmp_depth, 64, s->tmp_bits);
  memcpy(s->cmd_bits, s->tmp_bits + 24, 16);
  memcpy(s->cmd_bits + 8, s->tmp_bits + 40, 16);
  memcpy(s->cmd_bits + 16, s->tmp_bits + 56, 16);
  memcpy(s->cmd_bits + 24, s->tmp_bits, 48);
  memcpy(s->cmd_bits + 48, s->tmp_bits + 32, 16);
  memcpy(s->cmd_bits + 56, s->tmp_bits + 48, 16);
  BrotliConvertBitDepthsToSymbols(&s->cmd_depth[64], 64, &s->cmd_bits[64]);
  {
    size_t i;
    memset(s->tmp_depth, 0, 64);
    memcpy(s->tmp_depth, s->cmd_depth + 24, 8);
    memcpy(s->tmp_depth + 64, s->cmd_depth + 32, 8);
    memcpy(s->tmp_depth + 128, s->cmd_depth + 40, 8);
    memcpy(s->tmp_depth + 192, s->cmd_depth + 48, 8);
    memcpy(s->tmp_depth + 384, s->cmd_depth + 56, 8);
    for (i = 0; i < 8; ++i) {
      s->tmp_depth[128 + 8 * i] = s->cmd_depth[i];
      s->tmp_depth[256 + 8 * i] = s->cmd_depth[8 + i];
      s->tmp_depth[448 + 8 * i] = s->cmd_depth[16 + i];
    }
    BrotliStoreHuffmanTree(s->tmp_depth, 704, s->tmp_tree, storage_ix, storage);
  }
  BrotliStoreHuffmanTree(&s->cmd_depth[64], 64, s->tmp_tree, storage_ix, storage);
}

c_pp "static inline void EmitInsertLen(uint32_t, uint32_t **) __attribute__((always_inline));"
c_fn static inline void EmitInsertLen(uint32_t insertlen, uint32_t * * commands) {
  if (insertlen < 6) {
    **commands = insertlen;
  } else
    if (insertlen < 130) {
      const uint32_t tail = insertlen - 2;
      const uint32_t nbits = Log2FloorNonZero(tail) - 1U;
      const uint32_t prefix = tail >> nbits;
      const uint32_t inscode = (nbits << 1) + prefix + 2;
      const uint32_t extra = tail - (prefix << nbits);
      **commands = inscode | (extra << 8);
    } else
      if (insertlen < 2114) {
        const uint32_t tail = insertlen - 66;
        const uint32_t nbits = Log2FloorNonZero(tail);
        const uint32_t code = nbits + 10;
        const uint32_t extra = tail - (1U << nbits);
        **commands = code | (extra << 8);
      } else
        if (insertlen < 6210) {
          const uint32_t extra = insertlen - 2114;
          **commands = 21 | (extra << 8);
        } else
          if (insertlen < 22594) {
            const uint32_t extra = insertlen - 6210;
            **commands = 22 | (extra << 8);
          } else {
            const uint32_t extra = insertlen - 22594;
            **commands = 23 | (extra << 8);
          }
  ++(*commands);
}

c_pp "static inline void EmitCopyLen(size_t, uint32_t **) __attribute__((always_inline));"
c_fn static inline void EmitCopyLen(size_t copylen, uint32_t * * commands) {
  if (copylen < 10) {
    **commands = (uint32_t)(copylen + 38);
  } else
    if (copylen < 134) {
      const size_t tail = copylen - 6;
      const size_t nbits = Log2FloorNonZero(tail) - 1;
      const size_t prefix = tail >> nbits;
      const size_t code = (nbits << 1) + prefix + 44;
      const size_t extra = tail - (prefix << nbits);
      **commands = (uint32_t)(code | (extra << 8));
    } else
      if (copylen < 2118) {
        const size_t tail = copylen - 70;
        const size_t nbits = Log2FloorNonZero(tail);
        const size_t code = nbits + 52;
        const size_t extra = tail - ((size_t)1 << nbits);
        **commands = (uint32_t)(code | (extra << 8));
      } else {
        const size_t extra = copylen - 2118;
        **commands = (uint32_t)(63 | (extra << 8));
      }
  ++(*commands);
}

c_pp "static inline void EmitCopyLenLastDistance(size_t, uint32_t **) __attribute__((always_inline));"
c_fn static inline void EmitCopyLenLastDistance(size_t copylen, uint32_t * * commands) {
  if (copylen < 12) {
    **commands = (uint32_t)(copylen + 20);
    ++(*commands);
  } else
    if (copylen < 72) {
      const size_t tail = copylen - 8;
      const size_t nbits = Log2FloorNonZero(tail) - 1;
      const size_t prefix = tail >> nbits;
      const size_t code = (nbits << 1) + prefix + 28;
      const size_t extra = tail - (prefix << nbits);
      **commands = (uint32_t)(code | (extra << 8));
      ++(*commands);
    } else
      if (copylen < 136) {
        const size_t tail = copylen - 8;
        const size_t code = (tail >> 5) + 54;
        const size_t extra = tail & 31;
        **commands = (uint32_t)(code | (extra << 8));
        ++(*commands);
        **commands = 64;
        ++(*commands);
      } else
        if (copylen < 2120) {
          const size_t tail = copylen - 72;
          const size_t nbits = Log2FloorNonZero(tail);
          const size_t code = nbits + 52;
          const size_t extra = tail - ((size_t)1 << nbits);
          **commands = (uint32_t)(code | (extra << 8));
          ++(*commands);
          **commands = 64;
          ++(*commands);
        } else {
          const size_t extra = copylen - 2120;
          **commands = (uint32_t)(63 | (extra << 8));
          ++(*commands);
          **commands = 64;
          ++(*commands);
        }
}

c_pp "static inline void EmitDistance(uint32_t, uint32_t **) __attribute__((always_inline));"
c_fn static inline void EmitDistance(uint32_t distance, uint32_t * * commands) {
  uint32_t d = distance + 3;
  uint32_t nbits = Log2FloorNonZero(d) - 1;
  const uint32_t prefix = (d >> nbits) & 1;
  const uint32_t offset = (2 + prefix) << nbits;
  const uint32_t distcode = 2 * (nbits - 1) + prefix + 80;
  uint32_t extra = d - offset;
  **commands = distcode | (extra << 8);
  ++(*commands);
}

c_fn static void BrotliStoreMetaBlockHeader(size_t len, int is_uncompressed, size_t * storage_ix, uint8_t * storage) {
  size_t nibbles = 6;
  BrotliWriteBits(1, 0, storage_ix, storage);
  if (len <= (1U << 16)) {
    nibbles = 4;
  } else
    if (len <= (1U << 20)) {
      nibbles = 5;
    }
  BrotliWriteBits(2, nibbles - 4, storage_ix, storage);
  BrotliWriteBits(nibbles * 4, len - 1, storage_ix, storage);
  BrotliWriteBits(1, (uint64_t)is_uncompressed, storage_ix, storage);
}

c_pp "static inline void CreateCommands(const uint8_t *, size_t, size_t, const uint8_t *, int *, size_t, size_t, uint8_t **, uint32_t **) __attribute__((always_inline));"
c_fn static inline void CreateCommands(const uint8_t * input, size_t block_size, size_t input_size, const uint8_t * base_ip, int * table, size_t table_bits, size_t min_match, uint8_t * * literals, uint32_t * * commands) {
  const uint8_t * ip = input;
  const size_t shift = 64U - table_bits;
  const uint8_t * ip_end = input + block_size;
  const uint8_t * next_emit = input;
  int last_distance = -1;
  const size_t kInputMarginBytes = 16;
  if ((__builtin_expect(!!(block_size >= kInputMarginBytes), 1))) {
    const size_t len_limit = (brotli_min_size_t((block_size - min_match), (input_size - kInputMarginBytes)));
    const uint8_t * ip_limit = input + len_limit;
    uint32_t next_hash;
    for (next_hash = Hash(++ip, shift, min_match); ; ) {
      uint32_t skip = 32;
      const uint8_t * next_ip = ip;
      const uint8_t * candidate;
      ;
      trawl:
      do {
        uint32_t hash = next_hash;
        uint32_t bytes_between_hash_lookups = skip++ >> 5;
        ip = next_ip;
        ;
        next_ip = ip + bytes_between_hash_lookups;
        if ((__builtin_expect(next_ip > ip_limit, 0))) {
          goto emit_remainder;
        }
        next_hash = Hash(next_ip, shift, min_match);
        candidate = ip - last_distance;
        if (IsMatch(ip, candidate, min_match)) {
          if ((__builtin_expect(!!(candidate < ip), 1))) {
            table[hash] = (int)(ip - base_ip);
            break;
          }
        }
        candidate = base_ip + table[hash];
        ;
        ;
        table[hash] = (int)(ip - base_ip);
      } while ((__builtin_expect(!!(!IsMatch(ip, candidate, min_match)), 1)));
      if (ip - candidate > (long)(((size_t)1 << (18)) - 16))
        goto trawl;
      {
        const uint8_t * base = ip;
        size_t matched = min_match + FindMatchLengthWithLimit(candidate + min_match, ip + min_match, (size_t)(ip_end - ip) - min_match);
        int distance = (int)(base - candidate);
        int insert = (int)(base - next_emit);
        ip += matched;
        ;
        EmitInsertLen((uint32_t)insert, commands);
        ;
        memcpy(*literals, next_emit, (size_t)insert);
        *literals += insert;
        if (distance == last_distance) {
          **commands = 64;
          ++(*commands);
        } else {
          EmitDistance((uint32_t)distance, commands);
          last_distance = distance;
        }
        EmitCopyLenLastDistance(matched, commands);
        ;
        next_emit = ip;
        if ((__builtin_expect(ip >= ip_limit, 0))) {
          goto emit_remainder;
        }
        {
          uint64_t input_bytes;
          uint32_t cur_hash;
          uint32_t prev_hash;
          if (min_match == 4) {
            input_bytes = BrotliUnalignedRead64(ip - 3);
            cur_hash = HashBytesAtOffset(input_bytes, 3, shift, min_match);
            prev_hash = HashBytesAtOffset(input_bytes, 0, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 3);
            prev_hash = HashBytesAtOffset(input_bytes, 1, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 2);
            prev_hash = HashBytesAtOffset(input_bytes, 0, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 1);
          } else {
            input_bytes = BrotliUnalignedRead64(ip - 5);
            prev_hash = HashBytesAtOffset(input_bytes, 0, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 5);
            prev_hash = HashBytesAtOffset(input_bytes, 1, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 4);
            prev_hash = HashBytesAtOffset(input_bytes, 2, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 3);
            input_bytes = BrotliUnalignedRead64(ip - 2);
            cur_hash = HashBytesAtOffset(input_bytes, 2, shift, min_match);
            prev_hash = HashBytesAtOffset(input_bytes, 0, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 2);
            prev_hash = HashBytesAtOffset(input_bytes, 1, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 1);
          }
          candidate = base_ip + table[cur_hash];
          table[cur_hash] = (int)(ip - base_ip);
        }
      }
      while (ip - candidate <= (long)(((size_t)1 << (18)) - 16) && IsMatch(ip, candidate, min_match)) {
        const uint8_t * base = ip;
        size_t matched = min_match + FindMatchLengthWithLimit(candidate + min_match, ip + min_match, (size_t)(ip_end - ip) - min_match);
        ip += matched;
        last_distance = (int)(base - candidate);
        ;
        EmitCopyLen(matched, commands);
        EmitDistance((uint32_t)last_distance, commands);
        ;
        next_emit = ip;
        if ((__builtin_expect(ip >= ip_limit, 0))) {
          goto emit_remainder;
        }
        {
          uint64_t input_bytes;
          uint32_t cur_hash;
          uint32_t prev_hash;
          if (min_match == 4) {
            input_bytes = BrotliUnalignedRead64(ip - 3);
            cur_hash = HashBytesAtOffset(input_bytes, 3, shift, min_match);
            prev_hash = HashBytesAtOffset(input_bytes, 0, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 3);
            prev_hash = HashBytesAtOffset(input_bytes, 1, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 2);
            prev_hash = HashBytesAtOffset(input_bytes, 2, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 1);
          } else {
            input_bytes = BrotliUnalignedRead64(ip - 5);
            prev_hash = HashBytesAtOffset(input_bytes, 0, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 5);
            prev_hash = HashBytesAtOffset(input_bytes, 1, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 4);
            prev_hash = HashBytesAtOffset(input_bytes, 2, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 3);
            input_bytes = BrotliUnalignedRead64(ip - 2);
            cur_hash = HashBytesAtOffset(input_bytes, 2, shift, min_match);
            prev_hash = HashBytesAtOffset(input_bytes, 0, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 2);
            prev_hash = HashBytesAtOffset(input_bytes, 1, shift, min_match);
            table[prev_hash] = (int)(ip - base_ip - 1);
          }
          candidate = base_ip + table[cur_hash];
          table[cur_hash] = (int)(ip - base_ip);
        }
      }
      next_hash = Hash(++ip, shift, min_match);
    }
  }
  emit_remainder:
  ;
  if (next_emit < ip_end) {
    const uint32_t insert = (uint32_t)(ip_end - next_emit);
    EmitInsertLen(insert, commands);
    ;
    memcpy(*literals, next_emit, insert);
    *literals += insert;
  }
}

c_fn static void StoreCommands(BrotliTwoPassArena * s, const uint8_t * literals, const size_t num_literals, const uint32_t * commands, const size_t num_commands, size_t * storage_ix, uint8_t * storage) {
  static const uint32_t kNumExtraBits[128] = {
    0, 0, 0, 0, 0, 0, 1, 1,
    2, 2, 3, 3, 4, 4, 5, 5,
    6, 7, 8, 9, 10, 12, 14, 24,
    0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 2, 2, 3, 3, 4, 4,
    0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 2, 2, 3, 3, 4, 4,
    5, 5, 6, 7, 8, 9, 10, 24,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 2, 2, 3, 3, 4, 4,
    5, 5, 6, 6, 7, 7, 8, 8,
    9, 9, 10, 10, 11, 11, 12, 12,
    13, 13, 14, 14, 15, 15, 16, 16,
    17, 17, 18, 18, 19, 19, 20, 20,
    21, 21, 22, 22, 23, 23, 24, 24
  };
  static const uint32_t kInsertOffset[24] = {
    0, 1, 2, 3, 4, 5, 6, 8,
    10, 14, 18, 26, 34, 50, 66, 98,
    130, 194, 322, 578, 1090, 2114, 6210, 22594
  };
  size_t i;
  memset(s->lit_histo, 0, (sizeof((s->lit_histo))));
  memset(s->cmd_depth, 0, (sizeof((s->cmd_depth))));
  memset(s->cmd_bits, 0, (sizeof((s->cmd_bits))));
  memset(s->cmd_histo, 0, (sizeof((s->cmd_histo))));
  for (i = 0; i < num_literals; ++i) {
    ++s->lit_histo[literals[i]];
  }
  BrotliBuildAndStoreHuffmanTreeFast(s->tmp_tree, s->lit_histo, num_literals, 8, s->lit_depth, s->lit_bits, storage_ix, storage);
  for (i = 0; i < num_commands; ++i) {
    const uint32_t code = commands[i] & 255;
    ;
    ++s->cmd_histo[code];
  }
  s->cmd_histo[1] += 1;
  s->cmd_histo[2] += 1;
  s->cmd_histo[64] += 1;
  s->cmd_histo[84] += 1;
  BuildAndStoreCommandPrefixCode(s, storage_ix, storage);
  for (i = 0; i < num_commands; ++i) {
    const uint32_t cmd = commands[i];
    const uint32_t code = cmd & 255;
    const uint32_t extra = cmd >> 8;
    ;
    BrotliWriteBits(s->cmd_depth[code], s->cmd_bits[code], storage_ix, storage);
    BrotliWriteBits(kNumExtraBits[code], extra, storage_ix, storage);
    if (code < 24) {
      const uint32_t insert = kInsertOffset[code] + extra;
      uint32_t j;
      for (j = 0; j < insert; ++j) {
        const uint8_t lit = *literals;
        BrotliWriteBits(s->lit_depth[lit], s->lit_bits[lit], storage_ix, storage);
        ++literals;
      }
    }
  }
}

c_fn static int ShouldCompress(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, size_t num_literals) {
  double corpus_size = (double)input_size;
  if ((double)num_literals < __c_flt "0.97999999999999998" * corpus_size) {
    return 1;
  } else {
    const double max_total_bit_cost = corpus_size * 8 * __c_flt "0.97999999999999998" / 43;
    size_t i;
    memset(s->lit_histo, 0, (sizeof((s->lit_histo))));
    for (i = 0; i < input_size; i += 43) {
      ++s->lit_histo[input[i]];
    }
    return (!!(BrotliBitsEntropy(s->lit_histo, 256) < max_total_bit_cost) ? 1 : 0);
  }
}

c_fn static void RewindBitPosition(const size_t new_storage_ix, size_t * storage_ix, uint8_t * storage) {
  const size_t bitpos = new_storage_ix & 7;
  const size_t mask = (1U << bitpos) - 1;
  storage[new_storage_ix >> 3] &= (uint8_t)mask;
  *storage_ix = new_storage_ix;
}

c_fn static void EmitUncompressedMetaBlock(const uint8_t * input, size_t input_size, size_t * storage_ix, uint8_t * storage) {
  BrotliStoreMetaBlockHeader(input_size, 1, storage_ix, storage);
  *storage_ix = (*storage_ix + 7U) & ~7U;
  memcpy(&storage[*storage_ix >> 3], input, input_size);
  *storage_ix += input_size << 3;
  storage[*storage_ix >> 3] = 0;
}

c_pp "static inline void BrotliCompressFragmentTwoPassImpl(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t, size_t, size_t *, uint8_t *) __attribute__((always_inline));"
c_fn static inline void BrotliCompressFragmentTwoPassImpl(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t table_bits, size_t min_match, size_t * storage_ix, uint8_t * storage) {
  const uint8_t * base_ip = input;
  (void)(is_last);
  while (input_size > 0) {
    size_t block_size = (brotli_min_size_t((input_size), (kCompressFragmentTwoPassBlockSize)));
    uint32_t * commands = command_buf;
    uint8_t * literals = literal_buf;
    size_t num_literals;
    CreateCommands(input, block_size, input_size, base_ip, table, table_bits, min_match, &literals, &commands);
    num_literals = (size_t)(literals - literal_buf);
    if (ShouldCompress(s, input, block_size, num_literals)) {
      const size_t num_commands = (size_t)(commands - command_buf);
      BrotliStoreMetaBlockHeader(block_size, 0, storage_ix, storage);
      BrotliWriteBits(13, 0, storage_ix, storage);
      StoreCommands(s, literal_buf, num_literals, command_buf, num_commands, storage_ix, storage);
    } else {
      EmitUncompressedMetaBlock(input, block_size, storage_ix, storage);
    }
    input += block_size;
    input_size -= block_size;
  }
}

c_pp "static void BrotliCompressFragmentTwoPassImpl8(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl8(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (8 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 8, min_match, storage_ix, storage);
}

c_pp "static void BrotliCompressFragmentTwoPassImpl9(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl9(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (9 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 9, min_match, storage_ix, storage);
}

c_pp "static void BrotliCompressFragmentTwoPassImpl10(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl10(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (10 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 10, min_match, storage_ix, storage);
}

c_pp "static void BrotliCompressFragmentTwoPassImpl11(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl11(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (11 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 11, min_match, storage_ix, storage);
}

c_pp "static void BrotliCompressFragmentTwoPassImpl12(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl12(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (12 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 12, min_match, storage_ix, storage);
}

c_pp "static void BrotliCompressFragmentTwoPassImpl13(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl13(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (13 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 13, min_match, storage_ix, storage);
}

c_pp "static void BrotliCompressFragmentTwoPassImpl14(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl14(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (14 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 14, min_match, storage_ix, storage);
}

c_pp "static void BrotliCompressFragmentTwoPassImpl15(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl15(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (15 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 15, min_match, storage_ix, storage);
}

c_pp "static void BrotliCompressFragmentTwoPassImpl16(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl16(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (16 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 16, min_match, storage_ix, storage);
}

c_pp "static void BrotliCompressFragmentTwoPassImpl17(BrotliTwoPassArena *, const uint8_t *, size_t, int, uint32_t *, uint8_t *, int *, size_t *, uint8_t *) __attribute__((noinline));"
c_fn static void BrotliCompressFragmentTwoPassImpl17(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t * storage_ix, uint8_t * storage) {
  size_t min_match = (17 <= 15) ? 4 : 6;
  BrotliCompressFragmentTwoPassImpl(s, input, input_size, is_last, command_buf, literal_buf, table, 17, min_match, storage_ix, storage);
}

c_fn void C2L_HIDDEN BrotliCompressFragmentTwoPass(BrotliTwoPassArena * s, const uint8_t * input, size_t input_size, int is_last, uint32_t * command_buf, uint8_t * literal_buf, int * table, size_t table_size, size_t * storage_ix, uint8_t * storage) {
  const size_t initial_storage_ix = *storage_ix;
  const size_t table_bits = Log2FloorNonZero(table_size);
  switch (table_bits) {
  case 8:
    BrotliCompressFragmentTwoPassImpl8(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  case 9:
    BrotliCompressFragmentTwoPassImpl9(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  case 10:
    BrotliCompressFragmentTwoPassImpl10(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  case 11:
    BrotliCompressFragmentTwoPassImpl11(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  case 12:
    BrotliCompressFragmentTwoPassImpl12(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  case 13:
    BrotliCompressFragmentTwoPassImpl13(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  case 14:
    BrotliCompressFragmentTwoPassImpl14(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  case 15:
    BrotliCompressFragmentTwoPassImpl15(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  case 16:
    BrotliCompressFragmentTwoPassImpl16(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  case 17:
    BrotliCompressFragmentTwoPassImpl17(s, input, input_size, is_last, command_buf, literal_buf, table, storage_ix, storage);
  break;
  default:
    ;
  break;
  }
  if (*storage_ix - initial_storage_ix > 31 + (input_size << 3)) {
    RewindBitPosition(initial_storage_ix, storage_ix, storage);
    EmitUncompressedMetaBlock(input, input_size, storage_ix, storage);
  }
  if (is_last) {
    BrotliWriteBits(1, 1, storage_ix, storage);
    BrotliWriteBits(1, 1, storage_ix, storage);
    *storage_ix = (*storage_ix + 7U) & ~7U;
  }
}

c_tu_end sourceTU

end Brotli.CompressFragmentTwoPass
