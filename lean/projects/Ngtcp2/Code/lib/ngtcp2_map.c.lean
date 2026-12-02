import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Map

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_map.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef void * (*ngtcp2_malloc)(size_t, void *);

c_typedef void (*ngtcp2_free)(void *, void *);

c_typedef void * (*ngtcp2_calloc)(size_t, size_t, void *);

c_typedef void * (*ngtcp2_realloc)(void *, size_t, void *);

c_struct ngtcp2_mem {
  void * user_data;
  ngtcp2_malloc malloc;
  ngtcp2_free free;
  ngtcp2_calloc calloc;
  ngtcp2_realloc realloc;
};

c_typedef struct ngtcp2_mem ngtcp2_mem;

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_proto void * ngtcp2_mem_calloc(const ngtcp2_mem * mem, size_t nmemb, size_t size);

c_typedef uint64_t ngtcp2_map_key_type;

c_struct ngtcp2_map {
  ngtcp2_map_key_type * keys;
  size_t * psl;
  void * * data;
  const ngtcp2_mem * mem;
  uint64_t seed;
  size_t size;
  size_t hashbits;
};

c_typedef struct ngtcp2_map ngtcp2_map;

c_proto void ngtcp2_map_init(ngtcp2_map * map, uint64_t seed, const ngtcp2_mem * mem);

c_proto void ngtcp2_map_free(ngtcp2_map * map);

c_proto int ngtcp2_map_insert(ngtcp2_map * map, ngtcp2_map_key_type key, void * data);

c_proto void * ngtcp2_map_find(const ngtcp2_map * map, ngtcp2_map_key_type key);

c_proto int ngtcp2_map_remove(ngtcp2_map * map, ngtcp2_map_key_type key);

c_proto void ngtcp2_map_clear(ngtcp2_map * map);

c_proto size_t ngtcp2_map_size(const ngtcp2_map * map);

c_proto int ngtcp2_map_each(const ngtcp2_map * map, int (*func)(void *, void *), void * ptr);

c_proto void ngtcp2_map_print_distance(const ngtcp2_map * map);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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
  int _flags2;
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
  size_t __pad5;
  int _mode;
  char _unused2[20];
};

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_proto const uint8_t * ngtcp2_get_uvarint(uint64_t * dest, const uint8_t * p);

c_fn static inline const uint8_t * ngtcp2_get_varint(int64_t * dest, const uint8_t * p) {
  uint64_t n;
  p = ngtcp2_get_uvarint(&n, p);
  *dest = (int64_t)n;
  return p;
}

c_fn static inline long long ngtcp2_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long ngtcp2_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int ngtcp2_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short ngtcp2_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char ngtcp2_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char ngtcp2_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long ngtcp2_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long ngtcp2_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int ngtcp2_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short ngtcp2_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char ngtcp2_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long ngtcp2_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long ngtcp2_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int ngtcp2_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short ngtcp2_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char ngtcp2_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char ngtcp2_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long ngtcp2_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long ngtcp2_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int ngtcp2_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short ngtcp2_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char ngtcp2_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_fn void ngtcp2_map_init(ngtcp2_map * map, uint64_t seed, const ngtcp2_mem * mem) {
  *map = (ngtcp2_map){ 0, 0, 0, mem, seed, 0, 0 };
}

c_fn void ngtcp2_map_free(ngtcp2_map * map) {
  if (!map) {
    return;
  }
  ngtcp2_mem_free(map->mem, map->keys);
}

c_fn int ngtcp2_map_each(const ngtcp2_map * map, int (*func)(void *, void *), void * ptr) {
  int rv;
  size_t i;
  size_t tablelen;
  if (map->size == 0) {
    return 0;
  }
  tablelen = (size_t)1 << map->hashbits;
  for (i = 0; i < tablelen; ++i) {
    if (map->psl[i] == 0) {
      continue;
    }
    rv = func(map->data[i], ptr);
    if (rv != 0) {
      return rv;
    }
  }
  return 0;
}

c_fn static size_t map_index(const ngtcp2_map * map, ngtcp2_map_key_type key) {
  key ^= map->seed;
  key ^= key >> 33;
  key *= 18397679294719823053ULL;
  key ^= key >> 33;
  key *= 14181476777654086739ULL;
  key ^= key >> 33;
  return (size_t)(key >> (64 - map->hashbits));
}

c_fn void ngtcp2_map_print_distance(const ngtcp2_map * map) {
  size_t i;
  size_t idx;
  size_t tablelen;
  if (map->size == 0) {
    return;
  }
  tablelen = (size_t)1 << map->hashbits;
  for (i = 0; i < tablelen; ++i) {
    if (map->psl[i] == 0) {
      fprintf(stderr, "@%zu <EMPTY>\x0a", i);
      continue;
    }
    idx = map_index(map, map->keys[i]);
    fprintf(stderr, "@%zu key=%lu base=%zu distance=%zu\x0a", i, map->keys[i], idx, map->psl[i] - 1);
  }
}

c_fn static void map_set_entry(ngtcp2_map * map, size_t idx, ngtcp2_map_key_type key, size_t psl, void * data) {
  map->keys[idx] = key;
  map->psl[idx] = psl;
  map->data[idx] = data;
}

c_fn static int map_insert(ngtcp2_map * map, ngtcp2_map_key_type key, void * data) {
  size_t idx = map_index(map, key);
  size_t mask = ((size_t)1 << map->hashbits) - 1;
  size_t psl = 1;
  size_t kpsl;
  for (; ; ) {
    kpsl = map->psl[idx];
    if (kpsl == 0) {
      map_set_entry(map, idx, key, psl, data);
      ++map->size;
      return 0;
    }
    if (psl > kpsl) {
      do {
        ngtcp2_map_key_type t = (ngtcp2_map_key_type)*(&key);
        *(&key) = *(&map->keys[idx]);
        *(&map->keys[idx]) = t;
      } while (0);
      do {
        size_t t = (size_t)*(&psl);
        *(&psl) = *(&map->psl[idx]);
        *(&map->psl[idx]) = t;
      } while (0);
      do {
        void * t = (void *)*(&data);
        *(&data) = *(&map->data[idx]);
        *(&map->data[idx]) = t;
      } while (0);
    } else
      if (map->keys[idx] == key) {
        return -201;
      }
    ++psl;
    idx = (idx + 1) & mask;
  }
}

c_fn static int map_resize(ngtcp2_map * map, size_t new_hashbits) {
  size_t i;
  size_t tablelen;
  ngtcp2_map new_map = { 0, 0, 0, map->mem, map->seed, 0, new_hashbits };
  void * buf;
  int rv;
  (void)rv;
  if (new_hashbits > ((sizeof(size_t)) * 8 - 1)) {
    return -501;
  }
  tablelen = (size_t)1 << new_hashbits;
  buf = ngtcp2_mem_calloc(map->mem, tablelen, (sizeof(ngtcp2_map_key_type)) + (sizeof(size_t)) + (sizeof(void *)));
  if (!buf) {
    return -501;
  }
  new_map.keys = buf;
  new_map.psl = (size_t *)(void *)((uint8_t *)new_map.keys + tablelen * (sizeof(ngtcp2_map_key_type)));
  new_map.data = (void *)((uint8_t *)new_map.psl + tablelen * (sizeof(size_t)));
  if (map->size) {
    tablelen = (size_t)1 << map->hashbits;
    for (i = 0; i < tablelen; ++i) {
      if (map->psl[i] == 0) {
        continue;
      }
      rv = map_insert(&new_map, map->keys[i], map->data[i]);
      ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 222, __PRETTY_FUNCTION__); }));
    }
  }
  ngtcp2_mem_free(map->mem, map->keys);
  map->keys = new_map.keys;
  map->psl = new_map.psl;
  map->data = new_map.data;
  map->hashbits = new_hashbits;
  return 0;
}

c_fn int ngtcp2_map_insert(ngtcp2_map * map, ngtcp2_map_key_type key, void * data) {
  int rv;
  size_t tablelen;
  ((void)(sizeof(((data) ? 1 : 0))), __c_stmt_expr({ if (data) { } else __assert_fail("data", __FILE__, 239, __PRETTY_FUNCTION__); }));
  tablelen = (size_t)1 << map->hashbits;
  if (map->size + 1 >= (tablelen - (tablelen >> 3))) {
    rv = map_resize(map, map->hashbits ? map->hashbits + 1 : 4);
    if (rv != 0) {
      return rv;
    }
  }
  return map_insert(map, key, data);
}

c_fn void * ngtcp2_map_find(const ngtcp2_map * map, ngtcp2_map_key_type key) {
  size_t idx;
  size_t psl = 1;
  size_t mask;
  if (map->size == 0) {
    return ((void *)0);
  }
  idx = map_index(map, key);
  mask = ((size_t)1 << map->hashbits) - 1;
  for (; ; ) {
    if (psl > map->psl[idx]) {
      return ((void *)0);
    }
    if (map->keys[idx] == key) {
      return map->data[idx];
    }
    ++psl;
    idx = (idx + 1) & mask;
  }
}

c_fn int ngtcp2_map_remove(ngtcp2_map * map, ngtcp2_map_key_type key) {
  size_t idx;
  size_t dest;
  size_t psl = 1;
  size_t kpsl;
  size_t mask;
  if (map->size == 0) {
    return -201;
  }
  idx = map_index(map, key);
  mask = ((size_t)1 << map->hashbits) - 1;
  for (; ; ) {
    if (psl > map->psl[idx]) {
      return -201;
    }
    if (map->keys[idx] == key) {
      dest = idx;
      idx = (idx + 1) & mask;
      for (; ; ) {
        kpsl = map->psl[idx];
        if (kpsl <= 1) {
          map->psl[dest] = 0;
          break;
        }
        map_set_entry(map, dest, map->keys[idx], kpsl - 1, map->data[idx]);
        dest = idx;
        idx = (idx + 1) & mask;
      }
      .-map->size;
      return 0;
    }
    ++psl;
    idx = (idx + 1) & mask;
  }
}

c_fn void ngtcp2_map_clear(ngtcp2_map * map) {
  if (map->size == 0) {
    return;
  }
  memset(map->psl, 0, (sizeof((*map->psl))) * ((size_t)1 << map->hashbits));
  map->size = 0;
}

c_fn size_t ngtcp2_map_size(const ngtcp2_map * map)
  requires struct_valid(map, lean("ngtcp2_map"));
  ensures true;
{
  return map->size;
}

c_tu_end sourceTU

end Ngtcp2.Map
