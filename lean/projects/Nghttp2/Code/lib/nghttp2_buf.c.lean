import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Buf

open C99 C99.Spec

c_spec_lib C99.Spec
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit

c_tu_begin bufTU "lib/nghttp2_buf.c"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef long ptrdiff_t;

c_typedef ptrdiff_t nghttp2_ssize;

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

c_typedef struct {
  uint8_t * base;
  size_t len;
} nghttp2_vec;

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

c_proto void * nghttp2_mem_malloc(nghttp2_mem * mem, size_t size);

c_proto void nghttp2_mem_free(nghttp2_mem * mem, void * ptr);

c_proto void * nghttp2_mem_realloc(nghttp2_mem * mem, void * ptr, size_t size);

c_typedef struct {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
  uint8_t * mark;
} nghttp2_buf;

c_proto void nghttp2_buf_init(nghttp2_buf * buf);

c_proto int nghttp2_buf_init2(nghttp2_buf * buf, size_t initial, nghttp2_mem * mem);

c_proto void nghttp2_buf_free(nghttp2_buf * buf, nghttp2_mem * mem);

c_proto int nghttp2_buf_reserve(nghttp2_buf * buf, size_t new_cap, nghttp2_mem * mem);

c_proto void nghttp2_buf_reset(nghttp2_buf * buf);

c_proto void nghttp2_buf_wrap_init(nghttp2_buf * buf, uint8_t * begin, size_t len);

c_fwd struct nghttp2_buf_chain;

c_typedef struct nghttp2_buf_chain nghttp2_buf_chain;

c_struct nghttp2_buf_chain {
  nghttp2_buf_chain * next;
  nghttp2_buf buf;
};

c_typedef struct {
  nghttp2_buf_chain * head;
  nghttp2_buf_chain * cur;
  nghttp2_mem * mem;
  size_t chunk_length;
  size_t max_chunk;
  size_t chunk_used;
  size_t chunk_keep;
  size_t offset;
} nghttp2_bufs;

c_proto int nghttp2_bufs_init(nghttp2_bufs * bufs, size_t chunk_length, size_t max_chunk, nghttp2_mem * mem);

c_proto int nghttp2_bufs_init2(nghttp2_bufs * bufs, size_t chunk_length, size_t max_chunk, size_t offset, nghttp2_mem * mem);

c_proto int nghttp2_bufs_init3(nghttp2_bufs * bufs, size_t chunk_length, size_t max_chunk, size_t chunk_keep, size_t offset, nghttp2_mem * mem);

c_proto void nghttp2_bufs_free(nghttp2_bufs * bufs);

c_proto int nghttp2_bufs_wrap_init(nghttp2_bufs * bufs, uint8_t * begin, size_t len, nghttp2_mem * mem);

c_proto int nghttp2_bufs_wrap_init2(nghttp2_bufs * bufs, const nghttp2_vec * vec, size_t veclen, nghttp2_mem * mem);

c_proto void nghttp2_bufs_wrap_free(nghttp2_bufs * bufs);

c_proto int nghttp2_bufs_realloc(nghttp2_bufs * bufs, size_t chunk_length);

c_proto int nghttp2_bufs_add(nghttp2_bufs * bufs, const void * data, size_t len);

c_proto int nghttp2_bufs_addb(nghttp2_bufs * bufs, uint8_t b);

c_proto int nghttp2_bufs_addb_hold(nghttp2_bufs * bufs, uint8_t b);

c_proto int nghttp2_bufs_orb(nghttp2_bufs * bufs, uint8_t b);

c_proto int nghttp2_bufs_orb_hold(nghttp2_bufs * bufs, uint8_t b);

c_proto nghttp2_ssize nghttp2_bufs_remove(nghttp2_bufs * bufs, uint8_t * * out);

c_proto size_t nghttp2_bufs_remove_copy(nghttp2_bufs * bufs, uint8_t * out);

c_proto void nghttp2_bufs_reset(nghttp2_bufs * bufs);

c_proto int nghttp2_bufs_advance(nghttp2_bufs * bufs);

c_proto void nghttp2_bufs_seek_last_present(nghttp2_bufs * bufs);

c_proto int nghttp2_bufs_next_present(nghttp2_bufs * bufs);

c_proto size_t nghttp2_bufs_len(nghttp2_bufs * bufs);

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

c_proto uint8_t * nghttp2_cpymem(uint8_t * dest, const void * src, size_t len);

c_global static const uint8_t inibuf;

c_fn void nghttp2_buf_init(nghttp2_buf * buf) {
  *buf = (nghttp2_buf){ (uint8_t *)&inibuf, (uint8_t *)&inibuf, (uint8_t *)&inibuf, (uint8_t *)&inibuf, (uint8_t *)&inibuf };
}

c_fn int nghttp2_buf_init2(nghttp2_buf * buf, size_t initial, nghttp2_mem * mem) {
  nghttp2_buf_init(buf);
  return nghttp2_buf_reserve(buf, initial, mem);
}

c_fn void nghttp2_buf_free(nghttp2_buf * buf, nghttp2_mem * mem) {
  if (buf == ((void *)0) || buf->begin == &inibuf) {
    return;
  }
  nghttp2_mem_free(mem, buf->begin);
  buf->begin = ((void *)0);
}

c_fn int nghttp2_buf_reserve(nghttp2_buf * buf, size_t size, nghttp2_mem * mem) {
  uint8_t * p;
  nghttp2_ssize pos_offset;
  nghttp2_ssize last_offset;
  nghttp2_ssize mark_offset;
  if ((size_t)(buf->end - buf->begin) >= size) {
    return 0;
  }
  pos_offset = buf->pos - buf->begin;
  last_offset = buf->last - buf->begin;
  mark_offset = buf->mark - buf->begin;
  p = nghttp2_mem_realloc(mem, buf->begin == &inibuf ? ((void *)0) : buf->begin, size);
  if (!p) {
    return NGHTTP2_ERR_NOMEM;
  }
  *buf = (nghttp2_buf){ p, p + size, p + pos_offset, p + last_offset, p + mark_offset };
  return 0;
}

c_fn void nghttp2_buf_reset(nghttp2_buf * buf)
  requires struct_cell(buf, lean("nghttp2_buf")) &&
           field_init(buf, lean("nghttp2_buf"), lean("begin"));
  modifies buf;
  ensures lean(∃ v, readField? tags m buf "nghttp2_buf" "begin" = some v ∧
                    readField? tags m' buf "nghttp2_buf" "begin" = some v ∧
                    readField? tags m' buf "nghttp2_buf" "pos" = some v ∧
                    readField? tags m' buf "nghttp2_buf" "last" = some v ∧
                    readField? tags m' buf "nghttp2_buf" "mark" = some v);
{
  buf->pos = buf->last = buf->mark = buf->begin;
}

c_fn void nghttp2_buf_wrap_init(nghttp2_buf * buf, uint8_t * begin, size_t len)
  requires struct_cell(buf, lean("nghttp2_buf")) &&
           (len == 0 || lean(∃ b blk off, begin = .ptr b off ∧ m.blocks b = some blk ∧
             0 ≤ off.toInt ∧ off.toInt + (len.toNat : Int) ≤ (blk.size : Int)));
  modifies buf;
  ensures lean(readField? tags m' buf "nghttp2_buf" "begin" = some begin ∧
               readField? tags m' buf "nghttp2_buf" "pos" = some begin ∧
               readField? tags m' buf "nghttp2_buf" "last" = some begin ∧
               readField? tags m' buf "nghttp2_buf" "mark" = some begin ∧
               (len.toNat = 0 → readField? tags m' buf "nghttp2_buf" "end" = some begin) ∧
               (∀ b off, len.toNat ≠ 0 → begin = .ptr b off →
                 readField? tags m' buf "nghttp2_buf" "end" =
                   some (.ptr b (Int64.ofInt (off.toInt + (len.toNat : Int))))));
{
  buf->begin = buf->pos = buf->last = buf->mark = buf->end = begin;
  if (len) {
    buf->end += len;
  }
}

c_fn static int buf_chain_new(nghttp2_buf_chain * * chain, size_t chunk_length, nghttp2_mem * mem) {
  int rv;
  *chain = nghttp2_mem_malloc(mem, (sizeof(nghttp2_buf_chain)));
  if (*chain == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  (*chain)->next = ((void *)0);
  rv = nghttp2_buf_init2(&(*chain)->buf, chunk_length, mem);
  if (rv != 0) {
    nghttp2_mem_free(mem, *chain);
    return NGHTTP2_ERR_NOMEM;
  }
  return 0;
}

c_fn static void buf_chain_del(nghttp2_buf_chain * chain, nghttp2_mem * mem) {
  nghttp2_buf_free(&chain->buf, mem);
  nghttp2_mem_free(mem, chain);
}

c_fn int nghttp2_bufs_init(nghttp2_bufs * bufs, size_t chunk_length, size_t max_chunk, nghttp2_mem * mem) {
  return nghttp2_bufs_init2(bufs, chunk_length, max_chunk, 0, mem);
}

c_fn int nghttp2_bufs_init2(nghttp2_bufs * bufs, size_t chunk_length, size_t max_chunk, size_t offset, nghttp2_mem * mem) {
  return nghttp2_bufs_init3(bufs, chunk_length, max_chunk, max_chunk, offset, mem);
}

c_fn int nghttp2_bufs_init3(nghttp2_bufs * bufs, size_t chunk_length, size_t max_chunk, size_t chunk_keep, size_t offset, nghttp2_mem * mem) {
  int rv;
  nghttp2_buf_chain * chain;
  if (chunk_keep == 0 || max_chunk < chunk_keep || chunk_length < offset) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  rv = buf_chain_new(&chain, chunk_length, mem);
  if (rv != 0) {
    return rv;
  }
  bufs->mem = mem;
  bufs->offset = offset;
  bufs->head = chain;
  bufs->cur = bufs->head;
  do {
    (&bufs->cur->buf)->pos += offset;
    (&bufs->cur->buf)->last += offset;
  } while (0);
  bufs->chunk_length = chunk_length;
  bufs->chunk_used = 1;
  bufs->max_chunk = max_chunk;
  bufs->chunk_keep = chunk_keep;
  return 0;
}

c_fn int nghttp2_bufs_realloc(nghttp2_bufs * bufs, size_t chunk_length) {
  int rv;
  nghttp2_buf_chain * chain;
  if (chunk_length < bufs->offset) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  rv = buf_chain_new(&chain, chunk_length, bufs->mem);
  if (rv != 0) {
    return rv;
  }
  nghttp2_bufs_free(bufs);
  bufs->head = chain;
  bufs->cur = bufs->head;
  do {
    (&bufs->cur->buf)->pos += bufs->offset;
    (&bufs->cur->buf)->last += bufs->offset;
  } while (0);
  bufs->chunk_length = chunk_length;
  bufs->chunk_used = 1;
  return 0;
}

c_fn void nghttp2_bufs_free(nghttp2_bufs * bufs) {
  nghttp2_buf_chain * chain;
  nghttp2_buf_chain * next_chain;
  if (bufs == ((void *)0)) {
    return;
  }
  for (chain = bufs->head; chain; ) {
    next_chain = chain->next;
    buf_chain_del(chain, bufs->mem);
    chain = next_chain;
  }
  bufs->head = ((void *)0);
}

c_fn int nghttp2_bufs_wrap_init(nghttp2_bufs * bufs, uint8_t * begin, size_t len, nghttp2_mem * mem) {
  nghttp2_buf_chain * chain;
  chain = nghttp2_mem_malloc(mem, (sizeof(nghttp2_buf_chain)));
  if (chain == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  chain->next = ((void *)0);
  if (len == 0) {
    nghttp2_buf_init(&chain->buf);
  } else {
    nghttp2_buf_wrap_init(&chain->buf, begin, len);
  }
  *bufs = (nghttp2_bufs){ chain, chain, mem, len, 1, 1, 1, 0 };
  return 0;
}

c_fn int nghttp2_bufs_wrap_init2(nghttp2_bufs * bufs, const nghttp2_vec * vec, size_t veclen, nghttp2_mem * mem) {
  size_t i = 0;
  nghttp2_buf_chain * cur_chain;
  nghttp2_buf_chain * head_chain;
  nghttp2_buf_chain * * dst_chain = &head_chain;
  if (veclen == 0) {
    return nghttp2_bufs_wrap_init(bufs, ((void *)0), 0, mem);
  }
  head_chain = nghttp2_mem_malloc(mem, (sizeof(nghttp2_buf_chain)) * veclen);
  if (head_chain == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  for (i = 0; i < veclen; ++i) {
    cur_chain = &head_chain[i];
    cur_chain->next = ((void *)0);
    if (vec[i].len == 0) {
      nghttp2_buf_init(&cur_chain->buf);
    } else {
      nghttp2_buf_wrap_init(&cur_chain->buf, vec[i].base, vec[i].len);
    }
    *dst_chain = cur_chain;
    dst_chain = &cur_chain->next;
  }
  *bufs = (nghttp2_bufs){ head_chain, head_chain, mem, 0, veclen, veclen, veclen, 0 };
  return 0;
}

c_fn void nghttp2_bufs_wrap_free(nghttp2_bufs * bufs) {
  if (bufs == ((void *)0)) {
    return;
  }
  if (bufs->head) {
    nghttp2_mem_free(bufs->mem, bufs->head);
  }
}

c_fn void nghttp2_bufs_seek_last_present(nghttp2_bufs * bufs) {
  nghttp2_buf_chain * ci;
  for (ci = bufs->cur; ci; ci = ci->next) {
    if (((size_t)((&ci->buf)->last - (&ci->buf)->pos)) == 0) {
      return;
    } else {
      bufs->cur = ci;
    }
  }
}

c_fn size_t nghttp2_bufs_len(nghttp2_bufs * bufs) {
  nghttp2_buf_chain * ci;
  size_t len;
  len = 0;
  for (ci = bufs->head; ci; ci = ci->next) {
    len += ((size_t)((&ci->buf)->last - (&ci->buf)->pos));
  }
  return len;
}

c_fn static int bufs_alloc_chain(nghttp2_bufs * bufs) {
  int rv;
  nghttp2_buf_chain * chain;
  if (bufs->cur->next) {
    bufs->cur = bufs->cur->next;
    return 0;
  }
  if (bufs->max_chunk == bufs->chunk_used) {
    return NGHTTP2_ERR_BUFFER_ERROR;
  }
  rv = buf_chain_new(&chain, bufs->chunk_length, bufs->mem);
  if (rv != 0) {
    return rv;
  }
  do {
  } while (0);
  ++bufs->chunk_used;
  bufs->cur->next = chain;
  bufs->cur = chain;
  do {
    (&bufs->cur->buf)->pos += bufs->offset;
    (&bufs->cur->buf)->last += bufs->offset;
  } while (0);
  return 0;
}

c_fn int nghttp2_bufs_add(nghttp2_bufs * bufs, const void * data, size_t len) {
  int rv;
  size_t nwrite;
  nghttp2_buf * buf;
  const uint8_t * p;
  p = data;
  while (len) {
    buf = &bufs->cur->buf;
    nwrite = nghttp2_min_size(((size_t)((buf)->end - (buf)->last)), len);
    if (nwrite == 0) {
      rv = bufs_alloc_chain(bufs);
      if (rv != 0) {
        return rv;
      }
      continue;
    }
    buf->last = nghttp2_cpymem(buf->last, p, nwrite);
    p += nwrite;
    len -= nwrite;
  }
  return 0;
}

c_fn static int bufs_ensure_addb(nghttp2_bufs * bufs) {
  int rv;
  while (((size_t)((&bufs->cur->buf)->end - (&bufs->cur->buf)->last)) == 0) {
    rv = bufs_alloc_chain(bufs);
    if (rv != 0) {
      return rv;
    }
  }
  return 0;
}

c_fn int nghttp2_bufs_addb(nghttp2_bufs * bufs, uint8_t b) {
  int rv;
  rv = bufs_ensure_addb(bufs);
  if (rv != 0) {
    return rv;
  }
  *bufs->cur->buf.last++ = b;
  return 0;
}

c_fn int nghttp2_bufs_addb_hold(nghttp2_bufs * bufs, uint8_t b) {
  int rv;
  rv = bufs_ensure_addb(bufs);
  if (rv != 0) {
    return rv;
  }
  *bufs->cur->buf.last = b;
  return 0;
}

c_fn int nghttp2_bufs_orb(nghttp2_bufs * bufs, uint8_t b) {
  int rv;
  rv = bufs_ensure_addb(bufs);
  if (rv != 0) {
    return rv;
  }
  *bufs->cur->buf.last++ |= b;
  return 0;
}

c_fn int nghttp2_bufs_orb_hold(nghttp2_bufs * bufs, uint8_t b) {
  int rv;
  rv = bufs_ensure_addb(bufs);
  if (rv != 0) {
    return rv;
  }
  *bufs->cur->buf.last |= b;
  return 0;
}

c_fn nghttp2_ssize nghttp2_bufs_remove(nghttp2_bufs * bufs, uint8_t * * out) {
  size_t len;
  nghttp2_buf_chain * chain;
  nghttp2_buf * buf;
  uint8_t * res;
  nghttp2_buf resbuf;
  len = 0;
  for (chain = bufs->head; chain; chain = chain->next) {
    len += ((size_t)((&chain->buf)->last - (&chain->buf)->pos));
  }
  if (len == 0) {
    res = ((void *)0);
    return 0;
  }
  res = nghttp2_mem_malloc(bufs->mem, len);
  if (res == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_buf_wrap_init(&resbuf, res, len);
  for (chain = bufs->head; chain; chain = chain->next) {
    buf = &chain->buf;
    resbuf.last = nghttp2_cpymem(resbuf.last, buf->pos, ((size_t)((buf)->last - (buf)->pos)));
  }
  *out = res;
  return (nghttp2_ssize)len;
}

c_fn size_t nghttp2_bufs_remove_copy(nghttp2_bufs * bufs, uint8_t * out) {
  size_t len;
  nghttp2_buf_chain * chain;
  nghttp2_buf * buf;
  nghttp2_buf resbuf;
  len = nghttp2_bufs_len(bufs);
  nghttp2_buf_wrap_init(&resbuf, out, len);
  for (chain = bufs->head; chain; chain = chain->next) {
    buf = &chain->buf;
    resbuf.last = nghttp2_cpymem(resbuf.last, buf->pos, ((size_t)((buf)->last - (buf)->pos)));
  }
  return len;
}

c_fn void nghttp2_bufs_reset(nghttp2_bufs * bufs) {
  nghttp2_buf_chain * chain;
  nghttp2_buf_chain * ci;
  size_t k;
  k = bufs->chunk_keep;
  for (ci = bufs->head; ci; ci = ci->next) {
    nghttp2_buf_reset(&ci->buf);
    do {
      (&ci->buf)->pos += bufs->offset;
      (&ci->buf)->last += bufs->offset;
    } while (0);
    if (.-k == 0) {
      break;
    }
  }
  if (ci) {
    chain = ci->next;
    ci->next = ((void *)0);
    for (ci = chain; ci; ) {
      chain = ci->next;
      buf_chain_del(ci, bufs->mem);
      ci = chain;
    }
    bufs->chunk_used = bufs->chunk_keep;
  }
  bufs->cur = bufs->head;
}

c_fn int nghttp2_bufs_advance(nghttp2_bufs * bufs) {
  return bufs_alloc_chain(bufs);
}

c_fn int nghttp2_bufs_next_present(nghttp2_bufs * bufs)
  requires lean(∃ cur next,
    readField? tags m bufs "nghttp2_bufs" "cur" = some cur ∧
    readField? tags m cur "nghttp2_buf_chain" "next" = some next ∧
    (next = Machine.Val.null ∨ ∃ b off foff fty bd blk op ol,
      next = Machine.Val.ptr b off ∧
      fieldLayout? tags (.structTy "nghttp2_buf_chain") "buf" = some (foff, fty) ∧
      readField? tags m (.ptr b (Int64.ofInt (off.toInt + foff))) "nghttp2_buf" "pos" = some (.ptr bd op) ∧
      readField? tags m (.ptr b (Int64.ofInt (off.toInt + foff))) "nghttp2_buf" "last" = some (.ptr bd ol) ∧
      m.blocks bd = some blk ∧
      0 ≤ op.toInt ∧ op.toInt ≤ (blk.size : Int) ∧
      0 ≤ ol.toInt ∧ ol.toInt ≤ (blk.size : Int)));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  nghttp2_buf_chain * chain;
  chain = bufs->cur->next;
  return chain && ((size_t)((&chain->buf)->last - (&chain->buf)->pos));
}

c_tu_end bufTU

end Nghttp2.Lib.Buf
