import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Brotli.CompoundDictionary

open C99

c_link_alias C2L_HIDDEN := hidden

c_tu_begin sourceTU "c/enc/compound_dictionary.c"
c_pp "#undef C99_HIDDEN"
c_pp "#define C99_HIDDEN __attribute__((visibility(\"hidden\")))"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_fn static PreparedDictionary * CreatePreparedDictionaryWithParams(MemoryManager * m, const uint8_t * source, size_t source_size, uint32_t bucket_bits, uint32_t slot_bits, uint32_t hash_bits, uint16_t bucket_limit) {
  uint32_t num_slots = 1U << slot_bits;
  uint32_t num_buckets = 1U << bucket_bits;
  uint32_t hash_shift = 64U - bucket_bits;
  uint64_t hash_mask = (~((uint64_t)0U)) >> (64 - hash_bits);
  uint32_t slot_mask = num_slots - 1;
  size_t alloc_size = ((sizeof(uint32_t)) << slot_bits) + ((sizeof(uint32_t)) << slot_bits) + ((sizeof(uint16_t)) << bucket_bits) + ((sizeof(uint32_t)) << bucket_bits) + ((sizeof(uint32_t)) * source_size);
  uint8_t * flat = ((void *)0);
  PreparedDictionary * result = ((void *)0);
  uint16_t * num = ((void *)0);
  uint32_t * bucket_heads = ((void *)0);
  uint32_t * next_bucket = ((void *)0);
  uint32_t * slot_offsets = ((void *)0);
  uint16_t * heads = ((void *)0);
  uint32_t * items = ((void *)0);
  uint8_t * * source_ref = ((void *)0);
  uint32_t i;
  uint32_t * slot_size = ((void *)0);
  uint32_t * slot_limit = ((void *)0);
  uint32_t total_items = 0;
  if (slot_bits > 16)
    return ((void *)0);
  if (slot_bits > bucket_bits)
    return ((void *)0);
  if (bucket_bits - slot_bits >= 16)
    return ((void *)0);
  flat = ((alloc_size) > 0 ? ((uint8_t *)BrotliAllocate((m), (alloc_size) * (sizeof(uint8_t)))) : ((void *)0));
  if ((!!0) || (!!0))
    return ((void *)0);
  slot_size = (uint32_t *)flat;
  slot_limit = (uint32_t *)(&slot_size[num_slots]);
  num = (uint16_t *)(&slot_limit[num_slots]);
  bucket_heads = (uint32_t *)(&num[num_buckets]);
  next_bucket = (uint32_t *)(&bucket_heads[num_buckets]);
  memset(num, 0, num_buckets * (sizeof((num[0]))));
  for (i = 0; i + 7 < source_size; ++i) {
    const uint64_t h = (BrotliUnalignedRead64(&source[i]) & hash_mask) * kPreparedDictionaryHashMul64Long;
    const uint32_t key = (uint32_t)(h >> hash_shift);
    uint16_t count = num[key];
    next_bucket[i] = (count == 0) ? ((uint32_t)(-1)) : bucket_heads[key];
    bucket_heads[key] = i;
    count++;
    if (count > bucket_limit)
      count = bucket_limit;
    num[key] = count;
  }
  for (i = 0; i < num_slots; ++i) {
    int overflow = 0;
    slot_limit[i] = bucket_limit;
    while (1) {
      uint32_t limit = slot_limit[i];
      size_t j;
      uint32_t count = 0;
      overflow = 0;
      for (j = i; j < num_buckets; j += num_slots) {
        uint32_t size = num[j];
        if (count >= 65535) {
          overflow = 1;
          break;
        }
        if (size > limit)
          size = limit;
        count += size;
      }
      if (!overflow) {
        slot_size[i] = count;
        total_items += count;
        break;
      }
      slot_limit[i].-;
    }
  }
  alloc_size = (sizeof(PreparedDictionary)) + ((sizeof(uint32_t)) << slot_bits) + ((sizeof(uint16_t)) << bucket_bits) + ((sizeof(uint32_t)) * total_items) + (sizeof(uint8_t *));
  result = (PreparedDictionary *)((alloc_size) > 0 ? ((uint8_t *)BrotliAllocate((m), (alloc_size) * (sizeof(uint8_t)))) : ((void *)0));
  if ((!!0) || (!!0)) {
    {
      BrotliFree((m), (flat));
      flat = ((void *)0);
    }
    ;
    return ((void *)0);
  }
  slot_offsets = (uint32_t *)(&result[1]);
  heads = (uint16_t *)(&slot_offsets[num_slots]);
  items = (uint32_t *)(&heads[num_buckets]);
  source_ref = (uint8_t * *)(&items[total_items]);
  result->magic = kLeanPreparedDictionaryMagic;
  result->num_items = total_items;
  result->source_size = (uint32_t)source_size;
  result->hash_bits = hash_bits;
  result->bucket_bits = bucket_bits;
  result->slot_bits = slot_bits;
  BROTLI_UNALIGNED_STORE_PTR(source_ref, source);
  total_items = 0;
  for (i = 0; i < num_slots; ++i) {
    slot_offsets[i] = total_items;
    total_items += slot_size[i];
    slot_size[i] = 0;
  }
  for (i = 0; i < num_buckets; ++i) {
    uint32_t slot = i & slot_mask;
    uint32_t count = num[i];
    uint32_t pos;
    size_t j;
    size_t cursor = slot_size[slot];
    if (count > slot_limit[slot])
      count = slot_limit[slot];
    if (count == 0) {
      heads[i] = 65535;
      continue;
    }
    heads[i] = (uint16_t)cursor;
    cursor += slot_offsets[slot];
    slot_size[slot] += count;
    pos = bucket_heads[i];
    for (j = 0; j < count; j++) {
      items[cursor++] = pos;
      pos = next_bucket[pos];
    }
    items[cursor - 1] |= 2147483648U;
  }
  {
    BrotliFree((m), (flat));
    flat = ((void *)0);
  }
  ;
  return result;
}

c_fn PreparedDictionary * C2L_HIDDEN CreatePreparedDictionary(MemoryManager * m, const uint8_t * source, size_t source_size) {
  uint32_t bucket_bits = 17;
  uint32_t slot_bits = 7;
  uint32_t hash_bits = 40;
  uint16_t bucket_limit = 32;
  size_t volume = 16U << bucket_bits;
  if (source_size > (1U << (23U + (sizeof(size_t))))) {
    return ((void *)0);
  }
  while (volume < source_size && bucket_bits < 22) {
    bucket_bits++;
    slot_bits++;
    volume <<= 1;
  }
  return CreatePreparedDictionaryWithParams(m, source, source_size, bucket_bits, slot_bits, hash_bits, bucket_limit);
}

c_fn void C2L_HIDDEN DestroyPreparedDictionary(MemoryManager * m, PreparedDictionary * dictionary) {
  if (!dictionary)
    return;
  {
    BrotliFree((m), (dictionary));
    dictionary = ((void *)0);
  }
  ;
}

c_fn int C2L_HIDDEN AttachPreparedDictionary(CompoundDictionary * compound, const PreparedDictionary * dictionary) {
  size_t length = 0;
  size_t index = 0;
  if (compound->num_chunks == 15) {
    return 0;
  }
  if (!dictionary)
    return 0;
  length = dictionary->source_size;
  if (length > (1U << (23U + (sizeof(size_t)))) - compound->total_size) {
    return 0;
  }
  index = compound->num_chunks;
  compound->total_size += length;
  compound->chunks[index] = dictionary;
  compound->chunk_offsets[index + 1] = compound->total_size;
  {
    uint32_t * slot_offsets = (uint32_t *)(&dictionary[1]);
    uint16_t * heads = (uint16_t *)(&slot_offsets[(size_t)1U << dictionary->slot_bits]);
    uint32_t * items = (uint32_t *)(&heads[(size_t)1U << dictionary->bucket_bits]);
    const void * tail = (void *)&items[dictionary->num_items];
    if (dictionary->magic == kPreparedDictionaryMagic) {
      compound->chunk_source[index] = (const uint8_t *)tail;
    } else {
      compound->chunk_source[index] = (const uint8_t *)BROTLI_UNALIGNED_LOAD_PTR((const uint8_t * *)tail);
    }
    {
      PreparedDictionaryView * view = &compound->chunk_views[index];
      view->slot_offsets = slot_offsets;
      view->heads = heads;
      view->items = items;
      view->source = compound->chunk_source[index];
      view->source_size = dictionary->source_size;
      view->hash_shift = 64U - dictionary->bucket_bits;
      view->slot_mask = (~((uint32_t)0U)) >> (32 - dictionary->slot_bits);
      view->hash_mask = (~((uint64_t)0U)) >> (64 - dictionary->hash_bits);
    }
  }
  compound->num_chunks++;
  return 1;
}

c_tu_end sourceTU

end Brotli.CompoundDictionary
