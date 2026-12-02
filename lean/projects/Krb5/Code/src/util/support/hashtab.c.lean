import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.UtilSupport.Hashtab

open C99

c_tu_begin sourceTU "src/util/support/hashtab.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_typedef char k5_os_nothread_mutex;

c_fn static inline int k5_os_nothread_mutex_finish_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_destroy(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_lock(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_unlock(k5_os_nothread_mutex * m) {
  return 0;
}

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

c_proto int k5_os_mutex_lock(k5_os_mutex * m);

c_proto int k5_os_mutex_unlock(k5_os_mutex * m);

c_typedef k5_os_mutex k5_mutex_t;

c_fn static inline int k5_mutex_init(k5_mutex_t * m) {
  return k5_os_mutex_init(m);
}

c_fn static inline int k5_mutex_finish_init(k5_mutex_t * m) {
  return (0);
}

c_fn static inline void k5_mutex_lock(k5_mutex_t * m) {
  int r = k5_os_mutex_lock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_lock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_struct c2lean_cast_1 {
  uint16_t i;
} c_packed;

c_fn static inline void store_16_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (__bswap_16(val)));
}

c_struct c2lean_cast_2 {
  uint32_t i;
} c_packed;

c_fn static inline void store_32_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (__bswap_32(val)));
}

c_struct c2lean_cast_3 {
  uint64_t i;
} c_packed;

c_fn static inline void store_64_be(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (__bswap_64(val)));
}

c_fn static inline unsigned short load_16_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_16((((const struct c2lean_cast_1 *)(p))->i));
}

c_fn static inline unsigned int load_32_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_32((((const struct c2lean_cast_2 *)(p))->i));
}

c_fn static inline uint64_t load_64_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_64((((const struct c2lean_cast_3 *)(p))->i));
}

c_fn static inline void store_16_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (val));
}

c_fn static inline void store_32_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (val));
}

c_fn static inline void store_64_le(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (val));
}

c_fn static inline unsigned short load_16_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_1 *)(p))->i);
}

c_fn static inline unsigned int load_32_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_2 *)(p))->i);
}

c_fn static inline uint64_t load_64_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_3 *)(p))->i);
}

c_fn static inline void store_16_n(unsigned int val, void * vp) {
  uint16_t n = val;
  memcpy(vp, &n, 2);
}

c_fn static inline void store_32_n(unsigned int val, void * vp) {
  uint32_t n = val;
  memcpy(vp, &n, 4);
}

c_fn static inline void store_64_n(uint64_t val, void * vp) {
  uint64_t n = val;
  memcpy(vp, &n, 8);
}

c_fn static inline unsigned short load_16_n(const void * p) {
  uint16_t n;
  memcpy(&n, p, 2);
  return n;
}

c_fn static inline unsigned int load_32_n(const void * p) {
  uint32_t n;
  memcpy(&n, p, 4);
  return n;
}

c_fn static inline uint64_t load_64_n(const void * p) {
  uint64_t n;
  memcpy(&n, p, 8);
  return n;
}

c_fn static inline uint64_t k5_htonll(uint64_t val) {
  return __bswap_64(val);
}

c_fn static inline uint64_t k5_ntohll(uint64_t val) {
  return k5_htonll(val);
}

c_fwd struct k5_hashtab;

c_proto int k5_hashtab_create(const uint8_t * seed, size_t initial_buckets, struct k5_hashtab * * ht_out);

c_proto void k5_hashtab_free(struct k5_hashtab * ht);

c_proto int k5_hashtab_add(struct k5_hashtab * ht, const void * key, size_t klen, void * val);

c_proto int k5_hashtab_remove(struct k5_hashtab * ht, const void * key, size_t klen);

c_proto void * k5_hashtab_get(struct k5_hashtab * ht, const void * key, size_t klen);

c_proto uint64_t k5_siphash24(const uint8_t * data, size_t len, const uint8_t * seed);

c_struct entry {
  const void * key;
  size_t klen;
  void * val;
  struct {
    struct entry * sle_next;
  } next;
};

c_fwd struct bucket_list;

c_struct bucket_list {
  struct entry * slh_first;
};

c_struct k5_hashtab {
  uint64_t k0;
  uint64_t k1;
  size_t nbuckets;
  size_t nentries;
  struct bucket_list * buckets;
};

c_fn static inline uint64_t rotl64(uint64_t x, int r) {
  return (x << r) | (x >> (64 - r));
}

c_fn static inline void sipround(uint64_t * v0, uint64_t * v1, uint64_t * v2, uint64_t * v3) {
  *v0 += *v1;
  *v2 += *v3;
  *v1 = rotl64(*v1, 13) ^ *v0;
  *v3 = rotl64(*v3, 16) ^ *v2;
  *v0 = rotl64(*v0, 32);
  *v2 += *v1;
  *v0 += *v3;
  *v1 = rotl64(*v1, 17) ^ *v2;
  *v3 = rotl64(*v3, 21) ^ *v0;
  *v2 = rotl64(*v2, 32);
}

c_fn static uint64_t siphash24(const uint8_t * data, size_t len, uint64_t k0, uint64_t k1) {
  uint64_t v0 = k0 ^ 8317987319222330741L;
  uint64_t v1 = k1 ^ 7237128888997146477L;
  uint64_t v2 = k0 ^ 7816392313619706465L;
  uint64_t v3 = k1 ^ 8387220255154660723L;
  uint64_t mi;
  const uint8_t * p;
  const uint8_t * end = data + (len - len % 8);
  uint8_t last[8] = { 0 };
  for (p = data; p < end; p += 8) {
    mi = load_64_le(p);
    v3 ^= mi;
    sipround(&v0, &v1, &v2, &v3);
    sipround(&v0, &v1, &v2, &v3);
    v0 ^= mi;
  }
  if (len % 8 > 0)
    memcpy(last, end, len % 8);
  last[7] = len & 255;
  mi = load_64_le(last);
  v3 ^= mi;
  sipround(&v0, &v1, &v2, &v3);
  sipround(&v0, &v1, &v2, &v3);
  v0 ^= mi;
  v2 ^= 255;
  sipround(&v0, &v1, &v2, &v3);
  sipround(&v0, &v1, &v2, &v3);
  sipround(&v0, &v1, &v2, &v3);
  sipround(&v0, &v1, &v2, &v3);
  return v0 ^ v1 ^ v2 ^ v3;
}

c_fn uint64_t k5_siphash24(const uint8_t * data, size_t len, const uint8_t * seed) {
  uint64_t k0 = load_64_le(seed);
  uint64_t k1 = load_64_le(seed + 8);
  return siphash24(data, len, k0, k1);
}

c_fn int k5_hashtab_create(const uint8_t * seed, size_t initial_buckets, struct k5_hashtab * * ht_out) {
  struct k5_hashtab * ht;
  *ht_out = ((void *)0);
  ht = malloc((sizeof((*ht))));
  if (ht == ((void *)0))
    return 12;
  if (seed != ((void *)0)) {
    ht->k0 = load_64_le(seed);
    ht->k1 = load_64_le(seed + 8);
  } else {
    ht->k0 = ht->k1 = 0;
  }
  ht->nbuckets = (initial_buckets > 0) ? initial_buckets : 64;
  ht->nentries = 0;
  ht->buckets = calloc(ht->nbuckets, (sizeof((*ht->buckets))));
  if (ht->buckets == ((void *)0)) {
    free(ht);
    return 12;
  }
  *ht_out = ht;
  return 0;
}

c_fn void k5_hashtab_free(struct k5_hashtab * ht) {
  size_t i;
  struct entry * ent;
  for (i = 0; i < ht->nbuckets; i++) {
    while (!((&ht->buckets[i])->slh_first == ((void *)0))) {
      ent = ((&ht->buckets[i])->slh_first);
      do {
        (&ht->buckets[i])->slh_first = (&ht->buckets[i])->slh_first->next.sle_next;
      } while (0);
      free(ent);
    }
  }
  free(ht->buckets);
  free(ht);
}

c_fn static int resize_table(struct k5_hashtab * ht) {
  size_t i;
  size_t j;
  size_t newsize = ht->nbuckets * 2;
  struct bucket_list * newbuckets;
  struct entry * ent;
  newbuckets = calloc(newsize, (sizeof((*newbuckets))));
  if (newbuckets == ((void *)0))
    return 12;
  for (i = 0; i < ht->nbuckets; i++) {
    while (!((&ht->buckets[i])->slh_first == ((void *)0))) {
      ent = ((&ht->buckets[i])->slh_first);
      j = siphash24(ent->key, ent->klen, ht->k0, ht->k1) % newsize;
      do {
        (&ht->buckets[i])->slh_first = (&ht->buckets[i])->slh_first->next.sle_next;
      } while (0);
      do {
        (ent)->next.sle_next = (&newbuckets[j])->slh_first;
        (&newbuckets[j])->slh_first = (ent);
      } while (0);
    }
  }
  free(ht->buckets);
  ht->buckets = newbuckets;
  ht->nbuckets = newsize;
  return 0;
}

c_fn int k5_hashtab_add(struct k5_hashtab * ht, const void * key, size_t klen, void * val) {
  size_t i;
  struct entry * ent;
  if (ht->nentries == ht->nbuckets) {
    if (resize_table(ht) != 0)
      return 12;
  }
  ent = malloc((sizeof((*ent))));
  if (ent == ((void *)0))
    return 12;
  ent->key = key;
  ent->klen = klen;
  ent->val = val;
  i = siphash24(key, klen, ht->k0, ht->k1) % ht->nbuckets;
  do {
    (ent)->next.sle_next = (&ht->buckets[i])->slh_first;
    (&ht->buckets[i])->slh_first = (ent);
  } while (0);
  ht->nentries++;
  return 0;
}

c_fn int k5_hashtab_remove(struct k5_hashtab * ht, const void * key, size_t klen) {
  size_t i;
  struct entry * ent;
  i = siphash24(key, klen, ht->k0, ht->k1) % ht->nbuckets;
  for ((ent) = (&ht->buckets[i])->slh_first; (ent); (ent) = (ent)->next.sle_next) {
    if (ent->klen == klen && memcmp(ent->key, key, klen) == 0) {
      do {
        if ((&ht->buckets[i])->slh_first == (ent)) {
          do {
            ((&ht->buckets[i]))->slh_first = ((&ht->buckets[i]))->slh_first->next.sle_next;
          } while (0);
        } else {
          struct entry * curelm = (&ht->buckets[i])->slh_first;
          while (curelm->next.sle_next != (ent))
            curelm = curelm->next.sle_next;
          curelm->next.sle_next = curelm->next.sle_next->next.sle_next;
        }
      } while (0);
      free(ent);
      ht->nentries.-;
      return 1;
    }
  }
  return 0;
}

c_fn void * k5_hashtab_get(struct k5_hashtab * ht, const void * key, size_t klen) {
  size_t i;
  struct entry * ent;
  i = siphash24(key, klen, ht->k0, ht->k1) % ht->nbuckets;
  for ((ent) = (&ht->buckets[i])->slh_first; (ent); (ent) = (ent)->next.sle_next) {
    if (ent->klen == klen && memcmp(ent->key, key, klen) == 0)
      return ent->val;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Krb5.UtilSupport.Hashtab
