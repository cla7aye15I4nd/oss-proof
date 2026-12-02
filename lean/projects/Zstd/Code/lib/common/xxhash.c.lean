import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Zstd.Xxhash

open C99

c_tu_begin sourceTU "lib/common/xxhash.c"


c_pp "unsigned int ZSTD_XXH_versionNumber(void) __attribute__((const));"
c_proto unsigned int ZSTD_XXH_versionNumber(void);

c_typedef unsigned long size_t;

c_typedef enum { XXH_OK = 0, XXH_ERROR } XXH_errorcode;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef uint32_t XXH32_hash_t;

c_pp "XXH32_hash_t ZSTD_XXH32(const void *, size_t, XXH32_hash_t) __attribute__((pure));"
c_proto XXH32_hash_t ZSTD_XXH32(const void * input, size_t length, XXH32_hash_t seed);

c_fwd struct XXH32_state_s;

c_typedef struct XXH32_state_s XXH32_state_t;

c_pp "XXH32_state_t * ZSTD_XXH32_createState(void) __attribute__((malloc));"
c_proto XXH32_state_t * ZSTD_XXH32_createState(void);

c_proto XXH_errorcode ZSTD_XXH32_freeState(XXH32_state_t * statePtr);

c_proto void ZSTD_XXH32_copyState(XXH32_state_t * dst_state, const XXH32_state_t * src_state);

c_proto XXH_errorcode ZSTD_XXH32_reset(XXH32_state_t * statePtr, XXH32_hash_t seed);

c_proto XXH_errorcode ZSTD_XXH32_update(XXH32_state_t * statePtr, const void * input, size_t length);

c_pp "XXH32_hash_t ZSTD_XXH32_digest(const XXH32_state_t *) __attribute__((pure));"
c_proto XXH32_hash_t ZSTD_XXH32_digest(const XXH32_state_t * statePtr);

c_typedef struct {
  unsigned char digest[4];
} XXH32_canonical_t;

c_proto void ZSTD_XXH32_canonicalFromHash(XXH32_canonical_t * dst, XXH32_hash_t hash);

c_pp "XXH32_hash_t ZSTD_XXH32_hashFromCanonical(const XXH32_canonical_t *) __attribute__((pure));"
c_proto XXH32_hash_t ZSTD_XXH32_hashFromCanonical(const XXH32_canonical_t * src);

c_typedef uint64_t XXH64_hash_t;

c_pp "XXH64_hash_t ZSTD_XXH64(const void *, size_t, XXH64_hash_t) __attribute__((pure));"
c_proto XXH64_hash_t ZSTD_XXH64(const void * input, size_t length, XXH64_hash_t seed);

c_fwd struct XXH64_state_s;

c_typedef struct XXH64_state_s XXH64_state_t;

c_pp "XXH64_state_t * ZSTD_XXH64_createState(void) __attribute__((malloc));"
c_proto XXH64_state_t * ZSTD_XXH64_createState(void);

c_proto XXH_errorcode ZSTD_XXH64_freeState(XXH64_state_t * statePtr);

c_proto void ZSTD_XXH64_copyState(XXH64_state_t * dst_state, const XXH64_state_t * src_state);

c_proto XXH_errorcode ZSTD_XXH64_reset(XXH64_state_t * statePtr, XXH64_hash_t seed);

c_proto XXH_errorcode ZSTD_XXH64_update(XXH64_state_t * statePtr, const void * input, size_t length);

c_pp "XXH64_hash_t ZSTD_XXH64_digest(const XXH64_state_t *) __attribute__((pure));"
c_proto XXH64_hash_t ZSTD_XXH64_digest(const XXH64_state_t * statePtr);

c_typedef struct {
  unsigned char digest[8];
} XXH64_canonical_t;

c_proto void ZSTD_XXH64_canonicalFromHash(XXH64_canonical_t * dst, XXH64_hash_t hash);

c_pp "XXH64_hash_t ZSTD_XXH64_hashFromCanonical(const XXH64_canonical_t *) __attribute__((pure));"
c_proto XXH64_hash_t ZSTD_XXH64_hashFromCanonical(const XXH64_canonical_t * src);

c_struct XXH32_state_s {
  XXH32_hash_t total_len_32;
  XXH32_hash_t large_len;
  XXH32_hash_t v[4];
  XXH32_hash_t mem32[4];
  XXH32_hash_t memsize;
  XXH32_hash_t reserved;
};

c_struct XXH64_state_s {
  XXH64_hash_t total_len;
  XXH64_hash_t v[4];
  XXH64_hash_t mem64[4];
  XXH32_hash_t memsize;
  XXH32_hash_t reserved32;
  XXH64_hash_t reserved64;
};

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "static void * XXH_malloc(size_t) __attribute__((malloc));"
c_fn static void * XXH_malloc(size_t s) {
  return malloc(s);
}

c_fn static void XXH_free(void * p) {
  free(p);
}

c_fn static void * XXH_memcpy(void * dest, const void * src, size_t size) {
  return memcpy(dest, src, size);
}

c_typedef uint8_t xxh_u8;

c_typedef XXH32_hash_t xxh_u32;

c_typedef __c_aligned(1) xxh_u32 xxh_unalign32;

c_fn static xxh_u32 XXH_read32(const void * ptr) {
  return *((const xxh_unalign32 *)ptr);
}

c_fn static xxh_u32 XXH_swap32(xxh_u32 x) {
  return ((x << 24) & 4278190080U) | ((x << 8) & 16711680) | ((x >> 8) & 65280) | ((x >> 24) & 255);
}

c_typedef enum { XXH_aligned, XXH_unaligned } XXH_alignment;

c_pp "static inline xxh_u32 XXH_readLE32(const void *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline xxh_u32 XXH_readLE32(const void * ptr) {
  return 1 ? XXH_read32(ptr) : XXH_swap32(XXH_read32(ptr));
}

c_fn static xxh_u32 XXH_readBE32(const void * ptr) {
  return 1 ? XXH_swap32(XXH_read32(ptr)) : XXH_read32(ptr);
}

c_pp "static inline xxh_u32 XXH_readLE32_align(const void *, XXH_alignment) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline xxh_u32 XXH_readLE32_align(const void * ptr, XXH_alignment align) {
  if (align == XXH_unaligned) {
    return XXH_readLE32(ptr);
  } else {
    return 1 ? *(const xxh_u32 *)ptr : XXH_swap32(*(const xxh_u32 *)ptr);
  }
}

c_fn unsigned int ZSTD_XXH_versionNumber(void) {
  return (0 * 100 * 100 + 8 * 100 + 2);
}

c_fn static xxh_u32 XXH32_round(xxh_u32 acc, xxh_u32 input) {
  acc += input * 2246822519U;
  acc = __builtin_rotateleft32(acc, 13);
  acc *= 2654435761U;
  return acc;
}

c_fn static xxh_u32 XXH32_avalanche(xxh_u32 hash) {
  hash ^= hash >> 15;
  hash *= 2246822519U;
  hash ^= hash >> 13;
  hash *= 3266489917U;
  hash ^= hash >> 16;
  return hash;
}

c_pp "static xxh_u32 XXH32_finalize(xxh_u32, const xxh_u8 *, size_t, XXH_alignment) __attribute__((pure));"
c_fn static xxh_u32 XXH32_finalize(xxh_u32 hash, const xxh_u8 * ptr, size_t len, XXH_alignment align) {
  if (ptr == 0)
    __builtin_assume(len == 0);
  if (!0) {
    len &= 15;
    while (len >= 4) {
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
      len -= 4;
    }
    while (len > 0) {
      do {
        hash += (*ptr++) * 374761393U;
        hash = __builtin_rotateleft32(hash, 11) * 2654435761U;
      } while (0);
      .-len;
    }
    return XXH32_avalanche(hash);
  } else {
    switch (len & 15) {
    case 12:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    ;
    case 8:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    ;
    case 4:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    return XXH32_avalanche(hash);
    case 13:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    ;
    case 9:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    ;
    case 5:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    do {
      hash += (*ptr++) * 374761393U;
      hash = __builtin_rotateleft32(hash, 11) * 2654435761U;
    } while (0);
    return XXH32_avalanche(hash);
    case 14:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    ;
    case 10:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    ;
    case 6:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    do {
      hash += (*ptr++) * 374761393U;
      hash = __builtin_rotateleft32(hash, 11) * 2654435761U;
    } while (0);
    do {
      hash += (*ptr++) * 374761393U;
      hash = __builtin_rotateleft32(hash, 11) * 2654435761U;
    } while (0);
    return XXH32_avalanche(hash);
    case 15:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    ;
    case 11:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    ;
    case 7:
      do {
        hash += XXH_readLE32_align(ptr, align) * 3266489917U;
        ptr += 4;
        hash = __builtin_rotateleft32(hash, 17) * 668265263U;
      } while (0);
    ;
    case 3:
      do {
        hash += (*ptr++) * 374761393U;
        hash = __builtin_rotateleft32(hash, 11) * 2654435761U;
      } while (0);
    ;
    case 2:
      do {
        hash += (*ptr++) * 374761393U;
        hash = __builtin_rotateleft32(hash, 11) * 2654435761U;
      } while (0);
    ;
    case 1:
      do {
        hash += (*ptr++) * 374761393U;
        hash = __builtin_rotateleft32(hash, 11) * 2654435761U;
      } while (0);
    ;
    case 0:
      return XXH32_avalanche(hash);
    }
    __builtin_assume(0);
    return hash;
  }
}

c_pp "static inline xxh_u32 XXH32_endian_align(const xxh_u8 *, size_t, xxh_u32, XXH_alignment) __attribute__((always_inline, pure));"
c_pp "__attribute__((unused))"
c_fn static inline xxh_u32 XXH32_endian_align(const xxh_u8 * input, size_t len, xxh_u32 seed, XXH_alignment align) {
  xxh_u32 h32;
  if (input == 0)
    __builtin_assume(len == 0);
  if (len >= 16) {
    const xxh_u8 *const bEnd = input + len;
    const xxh_u8 *const limit = bEnd - 15;
    xxh_u32 v1 = seed + 2654435761U + 2246822519U;
    xxh_u32 v2 = seed + 2246822519U;
    xxh_u32 v3 = seed + 0;
    xxh_u32 v4 = seed - 2654435761U;
    do {
      v1 = XXH32_round(v1, XXH_readLE32_align(input, align));
      input += 4;
      v2 = XXH32_round(v2, XXH_readLE32_align(input, align));
      input += 4;
      v3 = XXH32_round(v3, XXH_readLE32_align(input, align));
      input += 4;
      v4 = XXH32_round(v4, XXH_readLE32_align(input, align));
      input += 4;
    } while (input < limit);
    h32 = __builtin_rotateleft32(v1, 1) + __builtin_rotateleft32(v2, 7) + __builtin_rotateleft32(v3, 12) + __builtin_rotateleft32(v4, 18);
  } else {
    h32 = seed + 374761393U;
  }
  h32 += (xxh_u32)len;
  return XXH32_finalize(h32, input, len & 15, align);
}

c_fn XXH32_hash_t ZSTD_XXH32(const void * input, size_t len, XXH32_hash_t seed) {
  if (0) {
    if ((((size_t)input) & 3) == 0) {
      return XXH32_endian_align((const xxh_u8 *)input, len, seed, XXH_aligned);
    }
  }
  return XXH32_endian_align((const xxh_u8 *)input, len, seed, XXH_unaligned);
}

c_fn XXH32_state_t * ZSTD_XXH32_createState(void) {
  return (XXH32_state_t *)XXH_malloc((sizeof(XXH32_state_t)));
}

c_fn XXH_errorcode ZSTD_XXH32_freeState(XXH32_state_t * statePtr) {
  XXH_free(statePtr);
  return XXH_OK;
}

c_fn void ZSTD_XXH32_copyState(XXH32_state_t * dstState, const XXH32_state_t * srcState) {
  XXH_memcpy(dstState, srcState, (sizeof((*dstState))));
}

c_fn XXH_errorcode ZSTD_XXH32_reset(XXH32_state_t * statePtr, XXH32_hash_t seed) {
  __builtin_assume(statePtr != 0);
  memset(statePtr, 0, (sizeof((*statePtr))));
  statePtr->v[0] = seed + 2654435761U + 2246822519U;
  statePtr->v[1] = seed + 2246822519U;
  statePtr->v[2] = seed + 0;
  statePtr->v[3] = seed - 2654435761U;
  return XXH_OK;
}

c_fn XXH_errorcode ZSTD_XXH32_update(XXH32_state_t * state, const void * input, size_t len) {
  if (input == 0) {
    __builtin_assume(len == 0);
    return XXH_OK;
  }
  {
    const xxh_u8 * p = (const xxh_u8 *)input;
    const xxh_u8 *const bEnd = p + len;
    state->total_len_32 += (XXH32_hash_t)len;
    state->large_len |= (XXH32_hash_t)((len >= 16) | (state->total_len_32 >= 16));
    if (state->memsize + len < 16) {
      XXH_memcpy((xxh_u8 *)(state->mem32) + state->memsize, input, len);
      state->memsize += (XXH32_hash_t)len;
      return XXH_OK;
    }
    if (state->memsize) {
      XXH_memcpy((xxh_u8 *)(state->mem32) + state->memsize, input, 16 - state->memsize);
      {
        const xxh_u32 * p32 = state->mem32;
        state->v[0] = XXH32_round(state->v[0], XXH_readLE32(p32));
        p32++;
        state->v[1] = XXH32_round(state->v[1], XXH_readLE32(p32));
        p32++;
        state->v[2] = XXH32_round(state->v[2], XXH_readLE32(p32));
        p32++;
        state->v[3] = XXH32_round(state->v[3], XXH_readLE32(p32));
      }
      p += 16 - state->memsize;
      state->memsize = 0;
    }
    if (p <= bEnd - 16) {
      const xxh_u8 *const limit = bEnd - 16;
      do {
        state->v[0] = XXH32_round(state->v[0], XXH_readLE32(p));
        p += 4;
        state->v[1] = XXH32_round(state->v[1], XXH_readLE32(p));
        p += 4;
        state->v[2] = XXH32_round(state->v[2], XXH_readLE32(p));
        p += 4;
        state->v[3] = XXH32_round(state->v[3], XXH_readLE32(p));
        p += 4;
      } while (p <= limit);
    }
    if (p < bEnd) {
      XXH_memcpy(state->mem32, p, (size_t)(bEnd - p));
      state->memsize = (unsigned int)(bEnd - p);
    }
  }
  return XXH_OK;
}

c_fn XXH32_hash_t ZSTD_XXH32_digest(const XXH32_state_t * state) {
  xxh_u32 h32;
  if (state->large_len) {
    h32 = __builtin_rotateleft32(state->v[0], 1) + __builtin_rotateleft32(state->v[1], 7) + __builtin_rotateleft32(state->v[2], 12) + __builtin_rotateleft32(state->v[3], 18);
  } else {
    h32 = state->v[2] + 374761393U;
  }
  h32 += state->total_len_32;
  return XXH32_finalize(h32, (const xxh_u8 *)state->mem32, state->memsize, XXH_aligned);
}

c_fn void ZSTD_XXH32_canonicalFromHash(XXH32_canonical_t * dst, XXH32_hash_t hash) {
  do {
  } while (0);
  if (1)
    hash = XXH_swap32(hash);
  XXH_memcpy(dst, &hash, (sizeof((*dst))));
}

c_fn XXH32_hash_t ZSTD_XXH32_hashFromCanonical(const XXH32_canonical_t * src) {
  return XXH_readBE32(src);
}

c_typedef XXH64_hash_t xxh_u64;

c_typedef __c_aligned(1) xxh_u64 xxh_unalign64;

c_fn static xxh_u64 XXH_read64(const void * ptr) {
  return *((const xxh_unalign64 *)ptr);
}

c_fn static xxh_u64 XXH_swap64(xxh_u64 x) {
  return ((x << 56) & 18374686479671623680ULL) | ((x << 40) & 71776119061217280ULL) | ((x << 24) & 280375465082880ULL) | ((x << 8) & 1095216660480ULL) | ((x >> 8) & 4278190080ULL) | ((x >> 24) & 16711680ULL) | ((x >> 40) & 65280ULL) | ((x >> 56) & 255ULL);
}

c_pp "static inline xxh_u64 XXH_readLE64(const void *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline xxh_u64 XXH_readLE64(const void * ptr) {
  return 1 ? XXH_read64(ptr) : XXH_swap64(XXH_read64(ptr));
}

c_fn static xxh_u64 XXH_readBE64(const void * ptr) {
  return 1 ? XXH_swap64(XXH_read64(ptr)) : XXH_read64(ptr);
}

c_pp "static inline xxh_u64 XXH_readLE64_align(const void *, XXH_alignment) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline xxh_u64 XXH_readLE64_align(const void * ptr, XXH_alignment align) {
  if (align == XXH_unaligned)
    return XXH_readLE64(ptr);
  else
    return 1 ? *(const xxh_u64 *)ptr : XXH_swap64(*(const xxh_u64 *)ptr);
}

c_fn static xxh_u64 XXH64_round(xxh_u64 acc, xxh_u64 input) {
  acc += input * 14029467366897019727ULL;
  acc = __builtin_rotateleft64(acc, 31);
  acc *= 11400714785074694791ULL;
  return acc;
}

c_fn static xxh_u64 XXH64_mergeRound(xxh_u64 acc, xxh_u64 val) {
  val = XXH64_round(0, val);
  acc ^= val;
  acc = acc * 11400714785074694791ULL + 9650029242287828579ULL;
  return acc;
}

c_fn static xxh_u64 XXH64_avalanche(xxh_u64 hash) {
  hash ^= hash >> 33;
  hash *= 14029467366897019727ULL;
  hash ^= hash >> 29;
  hash *= 1609587929392839161ULL;
  hash ^= hash >> 32;
  return hash;
}

c_pp "static xxh_u64 XXH64_finalize(xxh_u64, const xxh_u8 *, size_t, XXH_alignment) __attribute__((pure));"
c_fn static xxh_u64 XXH64_finalize(xxh_u64 hash, const xxh_u8 * ptr, size_t len, XXH_alignment align) {
  if (ptr == 0)
    __builtin_assume(len == 0);
  len &= 31;
  while (len >= 8) {
    const xxh_u64 k1 = XXH64_round(0, XXH_readLE64_align(ptr, align));
    ptr += 8;
    hash ^= k1;
    hash = __builtin_rotateleft64(hash, 27) * 11400714785074694791ULL + 9650029242287828579ULL;
    len -= 8;
  }
  if (len >= 4) {
    hash ^= (xxh_u64)(XXH_readLE32_align(ptr, align)) * 11400714785074694791ULL;
    ptr += 4;
    hash = __builtin_rotateleft64(hash, 23) * 14029467366897019727ULL + 1609587929392839161ULL;
    len -= 4;
  }
  while (len > 0) {
    hash ^= (*ptr++) * 2870177450012600261ULL;
    hash = __builtin_rotateleft64(hash, 11) * 11400714785074694791ULL;
    .-len;
  }
  return XXH64_avalanche(hash);
}

c_pp "static inline xxh_u64 XXH64_endian_align(const xxh_u8 *, size_t, xxh_u64, XXH_alignment) __attribute__((always_inline, pure));"
c_pp "__attribute__((unused))"
c_fn static inline xxh_u64 XXH64_endian_align(const xxh_u8 * input, size_t len, xxh_u64 seed, XXH_alignment align) {
  xxh_u64 h64;
  if (input == 0)
    __builtin_assume(len == 0);
  if (len >= 32) {
    const xxh_u8 *const bEnd = input + len;
    const xxh_u8 *const limit = bEnd - 31;
    xxh_u64 v1 = seed + 11400714785074694791ULL + 14029467366897019727ULL;
    xxh_u64 v2 = seed + 14029467366897019727ULL;
    xxh_u64 v3 = seed + 0;
    xxh_u64 v4 = seed - 11400714785074694791ULL;
    do {
      v1 = XXH64_round(v1, XXH_readLE64_align(input, align));
      input += 8;
      v2 = XXH64_round(v2, XXH_readLE64_align(input, align));
      input += 8;
      v3 = XXH64_round(v3, XXH_readLE64_align(input, align));
      input += 8;
      v4 = XXH64_round(v4, XXH_readLE64_align(input, align));
      input += 8;
    } while (input < limit);
    h64 = __builtin_rotateleft64(v1, 1) + __builtin_rotateleft64(v2, 7) + __builtin_rotateleft64(v3, 12) + __builtin_rotateleft64(v4, 18);
    h64 = XXH64_mergeRound(h64, v1);
    h64 = XXH64_mergeRound(h64, v2);
    h64 = XXH64_mergeRound(h64, v3);
    h64 = XXH64_mergeRound(h64, v4);
  } else {
    h64 = seed + 2870177450012600261ULL;
  }
  h64 += (xxh_u64)len;
  return XXH64_finalize(h64, input, len, align);
}

c_fn XXH64_hash_t ZSTD_XXH64(const void * input, size_t len, XXH64_hash_t seed) {
  if (0) {
    if ((((size_t)input) & 7) == 0) {
      return XXH64_endian_align((const xxh_u8 *)input, len, seed, XXH_aligned);
    }
  }
  return XXH64_endian_align((const xxh_u8 *)input, len, seed, XXH_unaligned);
}

c_fn XXH64_state_t * ZSTD_XXH64_createState(void) {
  return (XXH64_state_t *)XXH_malloc((sizeof(XXH64_state_t)));
}

c_fn XXH_errorcode ZSTD_XXH64_freeState(XXH64_state_t * statePtr) {
  XXH_free(statePtr);
  return XXH_OK;
}

c_fn void ZSTD_XXH64_copyState(XXH64_state_t * dstState, const XXH64_state_t * srcState) {
  XXH_memcpy(dstState, srcState, (sizeof((*dstState))));
}

c_fn XXH_errorcode ZSTD_XXH64_reset(XXH64_state_t * statePtr, XXH64_hash_t seed) {
  __builtin_assume(statePtr != 0);
  memset(statePtr, 0, (sizeof((*statePtr))));
  statePtr->v[0] = seed + 11400714785074694791ULL + 14029467366897019727ULL;
  statePtr->v[1] = seed + 14029467366897019727ULL;
  statePtr->v[2] = seed + 0;
  statePtr->v[3] = seed - 11400714785074694791ULL;
  return XXH_OK;
}

c_fn XXH_errorcode ZSTD_XXH64_update(XXH64_state_t * state, const void * input, size_t len) {
  if (input == 0) {
    __builtin_assume(len == 0);
    return XXH_OK;
  }
  {
    const xxh_u8 * p = (const xxh_u8 *)input;
    const xxh_u8 *const bEnd = p + len;
    state->total_len += len;
    if (state->memsize + len < 32) {
      XXH_memcpy(((xxh_u8 *)state->mem64) + state->memsize, input, len);
      state->memsize += (xxh_u32)len;
      return XXH_OK;
    }
    if (state->memsize) {
      XXH_memcpy(((xxh_u8 *)state->mem64) + state->memsize, input, 32 - state->memsize);
      state->v[0] = XXH64_round(state->v[0], XXH_readLE64(state->mem64 + 0));
      state->v[1] = XXH64_round(state->v[1], XXH_readLE64(state->mem64 + 1));
      state->v[2] = XXH64_round(state->v[2], XXH_readLE64(state->mem64 + 2));
      state->v[3] = XXH64_round(state->v[3], XXH_readLE64(state->mem64 + 3));
      p += 32 - state->memsize;
      state->memsize = 0;
    }
    if (p + 32 <= bEnd) {
      const xxh_u8 *const limit = bEnd - 32;
      do {
        state->v[0] = XXH64_round(state->v[0], XXH_readLE64(p));
        p += 8;
        state->v[1] = XXH64_round(state->v[1], XXH_readLE64(p));
        p += 8;
        state->v[2] = XXH64_round(state->v[2], XXH_readLE64(p));
        p += 8;
        state->v[3] = XXH64_round(state->v[3], XXH_readLE64(p));
        p += 8;
      } while (p <= limit);
    }
    if (p < bEnd) {
      XXH_memcpy(state->mem64, p, (size_t)(bEnd - p));
      state->memsize = (unsigned int)(bEnd - p);
    }
  }
  return XXH_OK;
}

c_fn XXH64_hash_t ZSTD_XXH64_digest(const XXH64_state_t * state) {
  xxh_u64 h64;
  if (state->total_len >= 32) {
    h64 = __builtin_rotateleft64(state->v[0], 1) + __builtin_rotateleft64(state->v[1], 7) + __builtin_rotateleft64(state->v[2], 12) + __builtin_rotateleft64(state->v[3], 18);
    h64 = XXH64_mergeRound(h64, state->v[0]);
    h64 = XXH64_mergeRound(h64, state->v[1]);
    h64 = XXH64_mergeRound(h64, state->v[2]);
    h64 = XXH64_mergeRound(h64, state->v[3]);
  } else {
    h64 = state->v[2] + 2870177450012600261ULL;
  }
  h64 += (xxh_u64)state->total_len;
  return XXH64_finalize(h64, (const xxh_u8 *)state->mem64, (size_t)state->total_len, XXH_aligned);
}

c_fn void ZSTD_XXH64_canonicalFromHash(XXH64_canonical_t * dst, XXH64_hash_t hash) {
  do {
  } while (0);
  if (1)
    hash = XXH_swap64(hash);
  XXH_memcpy(dst, &hash, (sizeof((*dst))));
}

c_fn XXH64_hash_t ZSTD_XXH64_hashFromCanonical(const XXH64_canonical_t * src) {
  return XXH_readBE64(src);
}

c_tu_end sourceTU

end Zstd.Xxhash
