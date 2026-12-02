import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Map

open C99

c_spec_lib C99.Spec
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit
c_spec_pred field_eq_pre [tags, m] := Nghttp2.Spec.FieldEq
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq

c_tu_begin mapTU "lib/nghttp2_map.c"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_enum {
  NGHTTP2_ERR_INVALID_ARGUMENT = -501,
  NGHTTP2_ERR_BUFFER_ERROR = -502,
  NGHTTP2_ERR_UNSUPPORTED_VERSION = -503,
  NGHTTP2_ERR_WOULDBLOCK = -504,
  NGHTTP2_ERR_PROTO = -505,
  NGHTTP2_ERR_INVALID_FRAME = -506,
  NGHTTP2_ERR_EOF = -507,
  NGHTTP2_ERR_DEFERRED = -508,
  NGHTTP2_ERR_STREAM_ID_NOT_AVAILABLE = -509,
  NGHTTP2_ERR_STREAM_CLOSED = -510,
  NGHTTP2_ERR_STREAM_CLOSING = -511,
  NGHTTP2_ERR_STREAM_SHUT_WR = -512,
  NGHTTP2_ERR_INVALID_STREAM_ID = -513,
  NGHTTP2_ERR_INVALID_STREAM_STATE = -514,
  NGHTTP2_ERR_DEFERRED_DATA_EXIST = -515,
  NGHTTP2_ERR_START_STREAM_NOT_ALLOWED = -516,
  NGHTTP2_ERR_GOAWAY_ALREADY_SENT = -517,
  NGHTTP2_ERR_INVALID_HEADER_BLOCK = -518,
  NGHTTP2_ERR_INVALID_STATE = -519,
  NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE = -521,
  NGHTTP2_ERR_FRAME_SIZE_ERROR = -522,
  NGHTTP2_ERR_HEADER_COMP = -523,
  NGHTTP2_ERR_FLOW_CONTROL = -524,
  NGHTTP2_ERR_INSUFF_BUFSIZE = -525,
  NGHTTP2_ERR_PAUSE = -526,
  NGHTTP2_ERR_TOO_MANY_INFLIGHT_SETTINGS = -527,
  NGHTTP2_ERR_PUSH_DISABLED = -528,
  NGHTTP2_ERR_DATA_EXIST = -529,
  NGHTTP2_ERR_SESSION_CLOSING = -530,
  NGHTTP2_ERR_HTTP_HEADER = -531,
  NGHTTP2_ERR_HTTP_MESSAGING = -532,
  NGHTTP2_ERR_REFUSED_STREAM = -533,
  NGHTTP2_ERR_INTERNAL = -534,
  NGHTTP2_ERR_CANCEL = -535,
  NGHTTP2_ERR_SETTINGS_EXPECTED = -536,
  NGHTTP2_ERR_TOO_MANY_SETTINGS = -537,
  NGHTTP2_ERR_FATAL = -900,
  NGHTTP2_ERR_NOMEM = -901,
  NGHTTP2_ERR_CALLBACK_FAILURE = -902,
  NGHTTP2_ERR_BAD_CLIENT_MAGIC = -903,
  NGHTTP2_ERR_FLOODED = -904,
  NGHTTP2_ERR_TOO_MANY_CONTINUATIONS = -905
};

c_typedef void * (*nghttp2_malloc)(size_t, void *);

c_typedef void (*nghttp2_free)(void *, void *);

c_typedef void * (*nghttp2_calloc)(size_t, size_t, void *);

c_typedef void * (*nghttp2_realloc)(void *, size_t, void *);

c_typedef struct {
  void * mem_user_data;
  nghttp2_malloc malloc;
  nghttp2_free free;
  nghttp2_calloc calloc;
  nghttp2_realloc realloc;
} nghttp2_mem;

c_proto void nghttp2_mem_free(nghttp2_mem * mem, void * ptr);

c_proto void * nghttp2_mem_calloc(nghttp2_mem * mem, size_t nmemb, size_t size);

c_typedef uint64_t nghttp2_map_key_type;

c_struct nghttp2_map {
  nghttp2_map_key_type * keys;
  size_t * psl;
  void * * data;
  nghttp2_mem * mem;
  uint64_t seed;
  size_t size;
  size_t hashbits;
};

c_typedef struct nghttp2_map nghttp2_map;

c_proto void nghttp2_map_init(nghttp2_map * map, uint64_t seed, nghttp2_mem * mem);

c_proto void nghttp2_map_free(nghttp2_map * map);

c_proto int nghttp2_map_insert(nghttp2_map * map, nghttp2_map_key_type key, void * data);

c_proto void * nghttp2_map_find(const nghttp2_map * map, nghttp2_map_key_type key);

c_proto int nghttp2_map_remove(nghttp2_map * map, nghttp2_map_key_type key);

c_proto void nghttp2_map_clear(nghttp2_map * map);

c_proto size_t nghttp2_map_size(const nghttp2_map * map);

c_proto int nghttp2_map_each(const nghttp2_map * map, int (*func)(void *, void *), void * ptr);

c_proto void nghttp2_map_print_distance(const nghttp2_map * map);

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

c_fn static inline int8_t nghttp2_max_int8(int8_t a, int8_t b) {
  return a < b ? b : a;
}

c_fn static inline int16_t nghttp2_max_int16(int16_t a, int16_t b) {
  return a < b ? b : a;
}

c_fn static inline int32_t nghttp2_max_int32(int32_t a, int32_t b) {
  return a < b ? b : a;
}

c_fn static inline int64_t nghttp2_max_int64(int64_t a, int64_t b) {
  return a < b ? b : a;
}

c_fn static inline uint8_t nghttp2_max_uint8(uint8_t a, uint8_t b) {
  return a < b ? b : a;
}

c_fn static inline uint16_t nghttp2_max_uint16(uint16_t a, uint16_t b) {
  return a < b ? b : a;
}

c_fn static inline uint32_t nghttp2_max_uint32(uint32_t a, uint32_t b) {
  return a < b ? b : a;
}

c_fn static inline uint64_t nghttp2_max_uint64(uint64_t a, uint64_t b) {
  return a < b ? b : a;
}

c_fn static inline size_t nghttp2_max_size(size_t a, size_t b) {
  return a < b ? b : a;
}

c_fn static inline int8_t nghttp2_min_int8(int8_t a, int8_t b) {
  return a < b ? a : b;
}

c_fn static inline int16_t nghttp2_min_int16(int16_t a, int16_t b) {
  return a < b ? a : b;
}

c_fn static inline int32_t nghttp2_min_int32(int32_t a, int32_t b) {
  return a < b ? a : b;
}

c_fn static inline int64_t nghttp2_min_int64(int64_t a, int64_t b) {
  return a < b ? a : b;
}

c_fn static inline uint8_t nghttp2_min_uint8(uint8_t a, uint8_t b) {
  return a < b ? a : b;
}

c_fn static inline uint16_t nghttp2_min_uint16(uint16_t a, uint16_t b) {
  return a < b ? a : b;
}

c_fn static inline uint32_t nghttp2_min_uint32(uint32_t a, uint32_t b) {
  return a < b ? a : b;
}

c_fn static inline uint64_t nghttp2_min_uint64(uint64_t a, uint64_t b) {
  return a < b ? a : b;
}

c_fn static inline size_t nghttp2_min_size(size_t a, size_t b) {
  return a < b ? a : b;
}

c_global extern const uint8_t nghttp2_downcase_tbl[];

c_fn static inline uint8_t nghttp2_downcase_byte(uint8_t c) {
  return nghttp2_downcase_tbl[c];
}

c_fn void nghttp2_map_init(nghttp2_map * map, uint64_t seed, nghttp2_mem * mem) {
  *map = (nghttp2_map){ 0, 0, 0, mem, seed, 0, 0 };
}

c_fn void nghttp2_map_free(nghttp2_map * map) {
  if (!map) {
    return;
  }
  nghttp2_mem_free(map->mem, map->keys);
}

c_fn int nghttp2_map_each(const nghttp2_map * map, int (*func)(void *, void *), void * ptr) {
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

c_fn static size_t map_index(const nghttp2_map * map, nghttp2_map_key_type key) {
  key ^= map->seed;
  key ^= key >> 33;
  key *= 18397679294719823053ULL;
  key ^= key >> 33;
  key *= 14181476777654086739ULL;
  key ^= key >> 33;
  return (size_t)(key >> (64 - map->hashbits));
}

c_fn void nghttp2_map_print_distance(const nghttp2_map * map) {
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

c_fn static void map_set_entry(nghttp2_map * map, size_t idx, nghttp2_map_key_type key, size_t psl, void * data) {
  map->keys[idx] = key;
  map->psl[idx] = psl;
  map->data[idx] = data;
}

c_fn static int map_insert(nghttp2_map * map, nghttp2_map_key_type key, void * data) {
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
        nghttp2_map_key_type t = (nghttp2_map_key_type)*(&key);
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
        return NGHTTP2_ERR_INVALID_ARGUMENT;
      }
    ++psl;
    idx = (idx + 1) & mask;
  }
}

c_fn static int map_resize(nghttp2_map * map, size_t new_hashbits) {
  size_t i;
  size_t tablelen;
  nghttp2_map new_map = { 0, 0, 0, map->mem, map->seed, 0, new_hashbits };
  void * buf;
  int rv;
  (void)rv;
  if (new_hashbits > ((sizeof(size_t)) * 8 - 1)) {
    return NGHTTP2_ERR_NOMEM;
  }
  tablelen = (size_t)1 << new_hashbits;
  buf = nghttp2_mem_calloc(map->mem, tablelen, (sizeof(nghttp2_map_key_type)) + (sizeof(size_t)) + (sizeof(void *)));
  if (!buf) {
    return NGHTTP2_ERR_NOMEM;
  }
  new_map.keys = buf;
  new_map.psl = (size_t *)(void *)((uint8_t *)new_map.keys + tablelen * (sizeof(nghttp2_map_key_type)));
  new_map.data = (void *)((uint8_t *)new_map.psl + tablelen * (sizeof(size_t)));
  if (map->size) {
    tablelen = (size_t)1 << map->hashbits;
    for (i = 0; i < tablelen; ++i) {
      if (map->psl[i] == 0) {
        continue;
      }
      rv = map_insert(&new_map, map->keys[i], map->data[i]);
      ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 221, __PRETTY_FUNCTION__); }));
    }
  }
  nghttp2_mem_free(map->mem, map->keys);
  map->keys = new_map.keys;
  map->psl = new_map.psl;
  map->data = new_map.data;
  map->hashbits = new_hashbits;
  return 0;
}

c_fn int nghttp2_map_insert(nghttp2_map * map, nghttp2_map_key_type key, void * data) {
  int rv;
  size_t tablelen;
  ((void)(sizeof(((data) ? 1 : 0))), __c_stmt_expr({ if (data) { } else __assert_fail("data", __FILE__, 238, __PRETTY_FUNCTION__); }));
  tablelen = (size_t)1 << map->hashbits;
  if (map->size + 1 >= (tablelen - (tablelen >> 3))) {
    rv = map_resize(map, map->hashbits ? map->hashbits + 1 : 4);
    if (rv != 0) {
      return rv;
    }
  }
  return map_insert(map, key, data);
}

c_fn void * nghttp2_map_find(const nghttp2_map * map, nghttp2_map_key_type key) {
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

c_fn int nghttp2_map_remove(nghttp2_map * map, nghttp2_map_key_type key) {
  size_t idx;
  size_t dest;
  size_t psl = 1;
  size_t kpsl;
  size_t mask;
  if (map->size == 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  idx = map_index(map, key);
  mask = ((size_t)1 << map->hashbits) - 1;
  for (; ; ) {
    if (psl > map->psl[idx]) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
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

c_fn void nghttp2_map_clear(nghttp2_map * map)
  requires field_eq_pre(map, lean("nghttp2_map"), lean("size"), lean(Machine.Val.int .u64 0)) ||
           (struct_cell(map, lean("nghttp2_map")) &&
            field_init(map, lean("nghttp2_map"), lean("size")) &&
            lean(∃ hb : BitVec 64, ∃ psl : Machine.Val,
              C99.Spec.readField? tags m map "nghttp2_map" "hashbits" = some (.int .u64 hb) ∧
              hb.toNat < 61 ∧
              C99.Spec.readField? tags m map "nghttp2_map" "psl" = some psl ∧
              C99.Spec.Writable m psl (8 * (1 <<< hb.toNat)) ∧
              C99.Spec.DisjointFrom psl owned ∧
              ∀ b om op, map = .ptr b om → psl = .ptr b op →
                op.toInt + (8 * (1 <<< hb.toNat) : Int) ≤ om.toInt ∨ om.toInt + 56 ≤ op.toInt));
  modifies lean(fun b => C99.Spec.writes [map] b ∨
    ∃ off, C99.Spec.readField? tags m map "nghttp2_map" "psl" = some (.ptr b off));
  ensures field_eq(map, lean("nghttp2_map"), lean("size"), lean(Machine.Val.int .u64 0));
{
  if (map->size == 0) {
    return;
  }
  memset(map->psl, 0, (sizeof((*map->psl))) * ((size_t)1 << map->hashbits));
  map->size = 0;
}

c_fn size_t nghttp2_map_size(const nghttp2_map * map)
  requires field_init(map, lean("nghttp2_map"), lean("size"));
  modifies nothing;
  ensures field_eq(map, lean("nghttp2_map"), lean("size"), lean(Machine.Val.int .u64 ret.toBitVec));
{
  return map->size;
}

c_tu_end mapTU

end Nghttp2.Lib.Map
