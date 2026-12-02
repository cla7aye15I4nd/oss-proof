import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.StaticDict

open C99

c_link_alias C2L_HIDDEN := hidden

c_tu_begin sourceTU "c/enc/static_dict.c"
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

c_struct BrotliDictionary {
  uint8_t size_bits_by_length[32];
  uint32_t offsets_by_length[32];
  size_t data_size;
  const uint8_t * data;
};

c_typedef struct BrotliDictionary BrotliDictionary;

c_global static const uint32_t kPreparedDictionaryMagic = 3736923616U;

c_global static const uint32_t kSharedDictionaryMagic = 3736923617U;

c_global static const uint32_t kManagedDictionaryMagic = 3736923618U;

c_global static const uint32_t kLeanPreparedDictionaryMagic = 3736923619U;

c_global static const uint64_t kPreparedDictionaryHashMul64Long = ((((uint64_t)(534993531U)) << 32) | 3545734099U);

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

c_global static const uint32_t kInvalidMatch = 268435455;

c_proto int C2L_HIDDEN BrotliFindAllStaticDictionaryMatches(const BrotliEncoderDictionary * dictionary, const uint8_t * data, size_t min_length, size_t max_length, uint32_t * matches);

c_enum BrotliWordTransformType {
  BROTLI_TRANSFORM_IDENTITY = 0,
  BROTLI_TRANSFORM_OMIT_LAST_1 = 1,
  BROTLI_TRANSFORM_OMIT_LAST_2 = 2,
  BROTLI_TRANSFORM_OMIT_LAST_3 = 3,
  BROTLI_TRANSFORM_OMIT_LAST_4 = 4,
  BROTLI_TRANSFORM_OMIT_LAST_5 = 5,
  BROTLI_TRANSFORM_OMIT_LAST_6 = 6,
  BROTLI_TRANSFORM_OMIT_LAST_7 = 7,
  BROTLI_TRANSFORM_OMIT_LAST_8 = 8,
  BROTLI_TRANSFORM_OMIT_LAST_9 = 9,
  BROTLI_TRANSFORM_UPPERCASE_FIRST = 10,
  BROTLI_TRANSFORM_UPPERCASE_ALL = 11,
  BROTLI_TRANSFORM_OMIT_FIRST_1 = 12,
  BROTLI_TRANSFORM_OMIT_FIRST_2 = 13,
  BROTLI_TRANSFORM_OMIT_FIRST_3 = 14,
  BROTLI_TRANSFORM_OMIT_FIRST_4 = 15,
  BROTLI_TRANSFORM_OMIT_FIRST_5 = 16,
  BROTLI_TRANSFORM_OMIT_FIRST_6 = 17,
  BROTLI_TRANSFORM_OMIT_FIRST_7 = 18,
  BROTLI_TRANSFORM_OMIT_FIRST_8 = 19,
  BROTLI_TRANSFORM_OMIT_FIRST_9 = 20,
  BROTLI_TRANSFORM_SHIFT_FIRST = 21,
  BROTLI_TRANSFORM_SHIFT_ALL = 22,
  BROTLI_NUM_TRANSFORM_TYPES
};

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

c_pp "static inline void AddMatch(size_t, size_t, size_t, uint32_t *) __attribute__((always_inline));"
c_fn static inline void AddMatch(size_t distance, size_t len, size_t len_code, uint32_t * matches) {
  uint32_t match = (uint32_t)((distance << 5) + len_code);
  matches[len] = (brotli_min_uint32_t((matches[len]), (match)));
}

c_pp "static inline size_t DictMatchLength(const BrotliDictionary *, const uint8_t *, size_t, size_t, size_t) __attribute__((always_inline));"
c_fn static inline size_t DictMatchLength(const BrotliDictionary * dictionary, const uint8_t * data, size_t id, size_t len, size_t maxlen) {
  const size_t offset = dictionary->offsets_by_length[len] + len * id;
  return FindMatchLengthWithLimit(&dictionary->data[offset], data, (brotli_min_size_t((len), (maxlen))));
}

c_pp "static inline int IsMatch(const BrotliDictionary *, DictWord, const uint8_t *, size_t) __attribute__((always_inline));"
c_fn static inline int IsMatch(const BrotliDictionary * dictionary, DictWord w, const uint8_t * data, size_t max_length) {
  if (w.len > max_length) {
    return 0;
  } else {
    const size_t offset = dictionary->offsets_by_length[w.len] + (size_t)w.len * (size_t)w.idx;
    const uint8_t * dict = &dictionary->data[offset];
    if (w.transform == 0) {
      return (!!(FindMatchLengthWithLimit(dict, data, w.len) == w.len) ? 1 : 0);
    } else
      if (w.transform == 10) {
        return (!!(dict[0] >= 'a' && dict[0] <= 'z' && (dict[0] ^ 32) == data[0] && FindMatchLengthWithLimit(&dict[1], &data[1], w.len - 1U) == w.len - 1U) ? 1 : 0);
      } else {
        size_t i;
        for (i = 0; i < w.len; ++i) {
          if (dict[i] >= 'a' && dict[i] <= 'z') {
            if ((dict[i] ^ 32) != data[i])
              return 0;
          } else {
            if (dict[i] != data[i])
              return 0;
          }
        }
        return 1;
      }
  }
}

c_fn static int BrotliFindAllStaticDictionaryMatchesFor(const BrotliEncoderDictionary * dictionary, const uint8_t * data, size_t min_length, size_t max_length, uint32_t * matches) {
  int has_found_match = 0;
  {
    size_t offset = dictionary->buckets[Hash15(data)];
    int end = !offset;
    while (!end) {
      DictWord w = dictionary->dict_words[offset++];
      const size_t l = w.len & 31;
      const size_t n = (size_t)1 << dictionary->words->size_bits_by_length[l];
      const size_t id = w.idx;
      end = !!(w.len & 128);
      w.len = (uint8_t)l;
      if (w.transform == 0) {
        const size_t matchlen = DictMatchLength(dictionary->words, data, id, l, max_length);
        const uint8_t * s;
        size_t minlen;
        size_t maxlen;
        size_t len;
        if (matchlen == l) {
          AddMatch(id, l, l, matches);
          has_found_match = 1;
        }
        if (matchlen >= l - 1) {
          AddMatch(id + 12 * n, l - 1, l, matches);
          if (l + 2 < max_length && data[l - 1] == 'i' && data[l] == 'n' && data[l + 1] == 'g' && data[l + 2] == ' ') {
            AddMatch(id + 49 * n, l + 3, l, matches);
          }
          has_found_match = 1;
        }
        minlen = min_length;
        if (l > 9)
          minlen = (brotli_max_size_t((minlen), (l - 9)));
        maxlen = (brotli_min_size_t((matchlen), (l - 2)));
        for (len = minlen; len <= maxlen; ++len) {
          size_t cut = l - len;
          size_t transform_id = (cut << 2) + (size_t)((dictionary->cutoffTransforms >> (cut * 6)) & 63);
          AddMatch(id + transform_id * n, len, l, matches);
          has_found_match = 1;
        }
        if (matchlen < l || l + 6 >= max_length) {
          continue;
        }
        s = &data[l];
        if (s[0] == ' ') {
          AddMatch(id + n, l + 1, l, matches);
          if (s[1] == 'a') {
            if (s[2] == ' ') {
              AddMatch(id + 28 * n, l + 3, l, matches);
            } else
              if (s[2] == 's') {
                if (s[3] == ' ')
                  AddMatch(id + 46 * n, l + 4, l, matches);
              } else
                if (s[2] == 't') {
                  if (s[3] == ' ')
                    AddMatch(id + 60 * n, l + 4, l, matches);
                } else
                  if (s[2] == 'n') {
                    if (s[3] == 'd' && s[4] == ' ') {
                      AddMatch(id + 10 * n, l + 5, l, matches);
                    }
                  }
          } else
            if (s[1] == 'b') {
              if (s[2] == 'y' && s[3] == ' ') {
                AddMatch(id + 38 * n, l + 4, l, matches);
              }
            } else
              if (s[1] == 'i') {
                if (s[2] == 'n') {
                  if (s[3] == ' ')
                    AddMatch(id + 16 * n, l + 4, l, matches);
                } else
                  if (s[2] == 's') {
                    if (s[3] == ' ')
                      AddMatch(id + 47 * n, l + 4, l, matches);
                  }
              } else
                if (s[1] == 'f') {
                  if (s[2] == 'o') {
                    if (s[3] == 'r' && s[4] == ' ') {
                      AddMatch(id + 25 * n, l + 5, l, matches);
                    }
                  } else
                    if (s[2] == 'r') {
                      if (s[3] == 'o' && s[4] == 'm' && s[5] == ' ') {
                        AddMatch(id + 37 * n, l + 6, l, matches);
                      }
                    }
                } else
                  if (s[1] == 'o') {
                    if (s[2] == 'f') {
                      if (s[3] == ' ')
                        AddMatch(id + 8 * n, l + 4, l, matches);
                    } else
                      if (s[2] == 'n') {
                        if (s[3] == ' ')
                          AddMatch(id + 45 * n, l + 4, l, matches);
                      }
                  } else
                    if (s[1] == 'n') {
                      if (s[2] == 'o' && s[3] == 't' && s[4] == ' ') {
                        AddMatch(id + 80 * n, l + 5, l, matches);
                      }
                    } else
                      if (s[1] == 't') {
                        if (s[2] == 'h') {
                          if (s[3] == 'e') {
                            if (s[4] == ' ')
                              AddMatch(id + 5 * n, l + 5, l, matches);
                          } else
                            if (s[3] == 'a') {
                              if (s[4] == 't' && s[5] == ' ') {
                                AddMatch(id + 29 * n, l + 6, l, matches);
                              }
                            }
                        } else
                          if (s[2] == 'o') {
                            if (s[3] == ' ')
                              AddMatch(id + 17 * n, l + 4, l, matches);
                          }
                      } else
                        if (s[1] == 'w') {
                          if (s[2] == 'i' && s[3] == 't' && s[4] == 'h' && s[5] == ' ') {
                            AddMatch(id + 35 * n, l + 6, l, matches);
                          }
                        }
        } else
          if (s[0] == '"') {
            AddMatch(id + 19 * n, l + 1, l, matches);
            if (s[1] == '>') {
              AddMatch(id + 21 * n, l + 2, l, matches);
            }
          } else
            if (s[0] == '.') {
              AddMatch(id + 20 * n, l + 1, l, matches);
              if (s[1] == ' ') {
                AddMatch(id + 31 * n, l + 2, l, matches);
                if (s[2] == 'T' && s[3] == 'h') {
                  if (s[4] == 'e') {
                    if (s[5] == ' ')
                      AddMatch(id + 43 * n, l + 6, l, matches);
                  } else
                    if (s[4] == 'i') {
                      if (s[5] == 's' && s[6] == ' ') {
                        AddMatch(id + 75 * n, l + 7, l, matches);
                      }
                    }
                }
              }
            } else
              if (s[0] == ',') {
                AddMatch(id + 76 * n, l + 1, l, matches);
                if (s[1] == ' ') {
                  AddMatch(id + 14 * n, l + 2, l, matches);
                }
              } else
                if (s[0] == '\x0a') {
                  AddMatch(id + 22 * n, l + 1, l, matches);
                  if (s[1] == '\x09') {
                    AddMatch(id + 50 * n, l + 2, l, matches);
                  }
                } else
                  if (s[0] == ']') {
                    AddMatch(id + 24 * n, l + 1, l, matches);
                  } else
                    if (s[0] == '\x27') {
                      AddMatch(id + 36 * n, l + 1, l, matches);
                    } else
                      if (s[0] == ':') {
                        AddMatch(id + 51 * n, l + 1, l, matches);
                      } else
                        if (s[0] == '(') {
                          AddMatch(id + 57 * n, l + 1, l, matches);
                        } else
                          if (s[0] == '=') {
                            if (s[1] == '"') {
                              AddMatch(id + 70 * n, l + 2, l, matches);
                            } else
                              if (s[1] == '\x27') {
                                AddMatch(id + 86 * n, l + 2, l, matches);
                              }
                          } else
                            if (s[0] == 'a') {
                              if (s[1] == 'l' && s[2] == ' ') {
                                AddMatch(id + 84 * n, l + 3, l, matches);
                              }
                            } else
                              if (s[0] == 'e') {
                                if (s[1] == 'd') {
                                  if (s[2] == ' ')
                                    AddMatch(id + 53 * n, l + 3, l, matches);
                                } else
                                  if (s[1] == 'r') {
                                    if (s[2] == ' ')
                                      AddMatch(id + 82 * n, l + 3, l, matches);
                                  } else
                                    if (s[1] == 's') {
                                      if (s[2] == 't' && s[3] == ' ') {
                                        AddMatch(id + 95 * n, l + 4, l, matches);
                                      }
                                    }
                              } else
                                if (s[0] == 'f') {
                                  if (s[1] == 'u' && s[2] == 'l' && s[3] == ' ') {
                                    AddMatch(id + 90 * n, l + 4, l, matches);
                                  }
                                } else
                                  if (s[0] == 'i') {
                                    if (s[1] == 'v') {
                                      if (s[2] == 'e' && s[3] == ' ') {
                                        AddMatch(id + 92 * n, l + 4, l, matches);
                                      }
                                    } else
                                      if (s[1] == 'z') {
                                        if (s[2] == 'e' && s[3] == ' ') {
                                          AddMatch(id + 100 * n, l + 4, l, matches);
                                        }
                                      }
                                  } else
                                    if (s[0] == 'l') {
                                      if (s[1] == 'e') {
                                        if (s[2] == 's' && s[3] == 's' && s[4] == ' ') {
                                          AddMatch(id + 93 * n, l + 5, l, matches);
                                        }
                                      } else
                                        if (s[1] == 'y') {
                                          if (s[2] == ' ')
                                            AddMatch(id + 61 * n, l + 3, l, matches);
                                        }
                                    } else
                                      if (s[0] == 'o') {
                                        if (s[1] == 'u' && s[2] == 's' && s[3] == ' ') {
                                          AddMatch(id + 106 * n, l + 4, l, matches);
                                        }
                                      }
      } else {
        const int is_all_caps = (!!(w.transform != BROTLI_TRANSFORM_UPPERCASE_FIRST) ? 1 : 0);
        const uint8_t * s;
        if (!IsMatch(dictionary->words, w, data, max_length)) {
          continue;
        }
        AddMatch(id + (is_all_caps ? 44 : 9) * n, l, l, matches);
        has_found_match = 1;
        if (l + 1 >= max_length) {
          continue;
        }
        s = &data[l];
        if (s[0] == ' ') {
          AddMatch(id + (is_all_caps ? 68 : 4) * n, l + 1, l, matches);
        } else
          if (s[0] == '"') {
            AddMatch(id + (is_all_caps ? 87 : 66) * n, l + 1, l, matches);
            if (s[1] == '>') {
              AddMatch(id + (is_all_caps ? 97 : 69) * n, l + 2, l, matches);
            }
          } else
            if (s[0] == '.') {
              AddMatch(id + (is_all_caps ? 101 : 79) * n, l + 1, l, matches);
              if (s[1] == ' ') {
                AddMatch(id + (is_all_caps ? 114 : 88) * n, l + 2, l, matches);
              }
            } else
              if (s[0] == ',') {
                AddMatch(id + (is_all_caps ? 112 : 99) * n, l + 1, l, matches);
                if (s[1] == ' ') {
                  AddMatch(id + (is_all_caps ? 107 : 58) * n, l + 2, l, matches);
                }
              } else
                if (s[0] == '\x27') {
                  AddMatch(id + (is_all_caps ? 94 : 74) * n, l + 1, l, matches);
                } else
                  if (s[0] == '(') {
                    AddMatch(id + (is_all_caps ? 113 : 78) * n, l + 1, l, matches);
                  } else
                    if (s[0] == '=') {
                      if (s[1] == '"') {
                        AddMatch(id + (is_all_caps ? 105 : 104) * n, l + 2, l, matches);
                      } else
                        if (s[1] == '\x27') {
                          AddMatch(id + (is_all_caps ? 116 : 108) * n, l + 2, l, matches);
                        }
                    }
      }
    }
  }
  if (max_length >= 5 && (data[0] == ' ' || data[0] == '.')) {
    int is_space = (!!(data[0] == ' ') ? 1 : 0);
    size_t offset = dictionary->buckets[Hash15(&data[1])];
    int end = !offset;
    while (!end) {
      DictWord w = dictionary->dict_words[offset++];
      const size_t l = w.len & 31;
      const size_t n = (size_t)1 << dictionary->words->size_bits_by_length[l];
      const size_t id = w.idx;
      end = !!(w.len & 128);
      w.len = (uint8_t)l;
      if (w.transform == 0) {
        const uint8_t * s;
        if (!IsMatch(dictionary->words, w, &data[1], max_length - 1)) {
          continue;
        }
        AddMatch(id + (is_space ? 6 : 32) * n, l + 1, l, matches);
        has_found_match = 1;
        if (l + 2 >= max_length) {
          continue;
        }
        s = &data[l + 1];
        if (s[0] == ' ') {
          AddMatch(id + (is_space ? 2 : 77) * n, l + 2, l, matches);
        } else
          if (s[0] == '(') {
            AddMatch(id + (is_space ? 89 : 67) * n, l + 2, l, matches);
          } else
            if (is_space) {
              if (s[0] == ',') {
                AddMatch(id + 103 * n, l + 2, l, matches);
                if (s[1] == ' ') {
                  AddMatch(id + 33 * n, l + 3, l, matches);
                }
              } else
                if (s[0] == '.') {
                  AddMatch(id + 71 * n, l + 2, l, matches);
                  if (s[1] == ' ') {
                    AddMatch(id + 52 * n, l + 3, l, matches);
                  }
                } else
                  if (s[0] == '=') {
                    if (s[1] == '"') {
                      AddMatch(id + 81 * n, l + 3, l, matches);
                    } else
                      if (s[1] == '\x27') {
                        AddMatch(id + 98 * n, l + 3, l, matches);
                      }
                  }
            }
      } else
        if (is_space) {
          const int is_all_caps = (!!(w.transform != BROTLI_TRANSFORM_UPPERCASE_FIRST) ? 1 : 0);
          const uint8_t * s;
          if (!IsMatch(dictionary->words, w, &data[1], max_length - 1)) {
            continue;
          }
          AddMatch(id + (is_all_caps ? 85 : 30) * n, l + 1, l, matches);
          has_found_match = 1;
          if (l + 2 >= max_length) {
            continue;
          }
          s = &data[l + 1];
          if (s[0] == ' ') {
            AddMatch(id + (is_all_caps ? 83 : 15) * n, l + 2, l, matches);
          } else
            if (s[0] == ',') {
              if (!is_all_caps) {
                AddMatch(id + 109 * n, l + 2, l, matches);
              }
              if (s[1] == ' ') {
                AddMatch(id + (is_all_caps ? 111 : 65) * n, l + 3, l, matches);
              }
            } else
              if (s[0] == '.') {
                AddMatch(id + (is_all_caps ? 115 : 96) * n, l + 2, l, matches);
                if (s[1] == ' ') {
                  AddMatch(id + (is_all_caps ? 117 : 91) * n, l + 3, l, matches);
                }
              } else
                if (s[0] == '=') {
                  if (s[1] == '"') {
                    AddMatch(id + (is_all_caps ? 110 : 118) * n, l + 3, l, matches);
                  } else
                    if (s[1] == '\x27') {
                      AddMatch(id + (is_all_caps ? 119 : 120) * n, l + 3, l, matches);
                    }
                }
        }
    }
  }
  if (max_length >= 6) {
    if ((data[1] == ' ' && (data[0] == 'e' || data[0] == 's' || data[0] == ',')) || (data[0] == 194 && data[1] == 160)) {
      size_t offset = dictionary->buckets[Hash15(&data[2])];
      int end = !offset;
      while (!end) {
        DictWord w = dictionary->dict_words[offset++];
        const size_t l = w.len & 31;
        const size_t n = (size_t)1 << dictionary->words->size_bits_by_length[l];
        const size_t id = w.idx;
        end = !!(w.len & 128);
        w.len = (uint8_t)l;
        if (w.transform == 0 && IsMatch(dictionary->words, w, &data[2], max_length - 2)) {
          if (data[0] == 194) {
            AddMatch(id + 102 * n, l + 2, l, matches);
            has_found_match = 1;
          } else
            if (l + 2 < max_length && data[l + 2] == ' ') {
              size_t t = data[0] == 'e' ? 18 : (data[0] == 's' ? 7 : 13);
              AddMatch(id + t * n, l + 3, l, matches);
              has_found_match = 1;
            }
        }
      }
    }
  }
  if (max_length >= 9) {
    if ((data[0] == ' ' && data[1] == 't' && data[2] == 'h' && data[3] == 'e' && data[4] == ' ') || (data[0] == '.' && data[1] == 'c' && data[2] == 'o' && data[3] == 'm' && data[4] == '/')) {
      size_t offset = dictionary->buckets[Hash15(&data[5])];
      int end = !offset;
      while (!end) {
        DictWord w = dictionary->dict_words[offset++];
        const size_t l = w.len & 31;
        const size_t n = (size_t)1 << dictionary->words->size_bits_by_length[l];
        const size_t id = w.idx;
        end = !!(w.len & 128);
        w.len = (uint8_t)l;
        if (w.transform == 0 && IsMatch(dictionary->words, w, &data[5], max_length - 5)) {
          AddMatch(id + (data[0] == ' ' ? 41 : 72) * n, l + 5, l, matches);
          has_found_match = 1;
          if (l + 5 < max_length) {
            const uint8_t * s = &data[l + 5];
            if (data[0] == ' ') {
              if (l + 8 < max_length && s[0] == ' ' && s[1] == 'o' && s[2] == 'f' && s[3] == ' ') {
                AddMatch(id + 62 * n, l + 9, l, matches);
                if (l + 12 < max_length && s[4] == 't' && s[5] == 'h' && s[6] == 'e' && s[7] == ' ') {
                  AddMatch(id + 73 * n, l + 13, l, matches);
                }
              }
            }
          }
        }
      }
    }
  }
  return has_found_match;
}

c_fn int C2L_HIDDEN BrotliFindAllStaticDictionaryMatches(const BrotliEncoderDictionary * dictionary, const uint8_t * data, size_t min_length, size_t max_length, uint32_t * matches) {
  int has_found_match = BrotliFindAllStaticDictionaryMatchesFor(dictionary, data, min_length, max_length, matches);
  if (!!dictionary->parent && dictionary->parent->num_dictionaries > 1) {
    uint32_t matches2[38];
    int l;
    const BrotliEncoderDictionary * dictionary2 = dictionary->parent->dict[0];
    if (dictionary2 == dictionary) {
      dictionary2 = dictionary->parent->dict[1];
    }
    for (l = 0; l < 37 + 1; l++) {
      matches2[l] = kInvalidMatch;
    }
    has_found_match |= BrotliFindAllStaticDictionaryMatchesFor(dictionary2, data, min_length, max_length, matches2);
    for (l = 0; l < 37 + 1; l++) {
      if (matches2[l] != kInvalidMatch) {
        uint32_t dist = (uint32_t)(matches2[l] >> 5);
        uint32_t len_code = matches2[l] & 31;
        uint32_t skipdist = (uint32_t)((uint32_t)(1 << dictionary->words->size_bits_by_length[len_code]) & ~1U) * (uint32_t)dictionary->num_transforms;
        dist += skipdist;
        AddMatch(dist, (size_t)l, len_code, matches);
      }
    }
  }
  return has_found_match;
}

c_tu_end sourceTU

end Brotli.StaticDict
