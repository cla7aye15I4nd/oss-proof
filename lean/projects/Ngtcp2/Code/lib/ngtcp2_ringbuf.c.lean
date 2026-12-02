import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Ringbuf

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_ringbuf.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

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

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_struct ngtcp2_ringbuf {
  uint8_t * buf;
  const ngtcp2_mem * mem;
  size_t mask;
  size_t size;
  size_t first;
  size_t len;
};

c_typedef struct ngtcp2_ringbuf ngtcp2_ringbuf;

c_proto int ngtcp2_ringbuf_init(ngtcp2_ringbuf * rb, size_t nmemb, size_t size, const ngtcp2_mem * mem);

c_proto void ngtcp2_ringbuf_buf_init(ngtcp2_ringbuf * rb, size_t nmemb, size_t size, uint8_t * buf, const ngtcp2_mem * mem);

c_proto void ngtcp2_ringbuf_free(ngtcp2_ringbuf * rb);

c_proto void * ngtcp2_ringbuf_push_front(ngtcp2_ringbuf * rb);

c_proto void * ngtcp2_ringbuf_push_back(ngtcp2_ringbuf * rb);

c_proto void ngtcp2_ringbuf_pop_front(ngtcp2_ringbuf * rb);

c_proto void ngtcp2_ringbuf_pop_back(ngtcp2_ringbuf * rb);

c_proto void ngtcp2_ringbuf_resize(ngtcp2_ringbuf * rb, size_t len);

c_proto void * ngtcp2_ringbuf_get(const ngtcp2_ringbuf * rb, size_t offset);

c_fn static inline size_t ngtcp2_ringbuf_len(const ngtcp2_ringbuf * rb) {
  return rb->len;
}

c_proto int ngtcp2_ringbuf_full(const ngtcp2_ringbuf * rb);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_fn static int ispow2(size_t n) {
  return n && !(n & (n - 1));
}

c_fn int ngtcp2_ringbuf_init(ngtcp2_ringbuf * rb, size_t nmemb, size_t size, const ngtcp2_mem * mem) {
  uint8_t * buf = ngtcp2_mem_malloc(mem, nmemb * size);
  if (buf == ((void *)0)) {
    return -501;
  }
  ngtcp2_ringbuf_buf_init(rb, nmemb, size, buf, mem);
  return 0;
}

c_fn void ngtcp2_ringbuf_buf_init(ngtcp2_ringbuf * rb, size_t nmemb, size_t size, uint8_t * buf, const ngtcp2_mem * mem) {
  ((void)(sizeof(((ispow2(nmemb)) ? 1 : 0))), __c_stmt_expr({ if (ispow2(nmemb)) { } else __assert_fail("ispow2(nmemb)", __FILE__, 54, __PRETTY_FUNCTION__); }));
  rb->buf = buf;
  rb->mem = mem;
  rb->mask = nmemb - 1;
  rb->size = size;
  rb->first = 0;
  rb->len = 0;
}

c_fn void ngtcp2_ringbuf_free(ngtcp2_ringbuf * rb) {
  if (rb == ((void *)0)) {
    return;
  }
  ngtcp2_mem_free(rb->mem, rb->buf);
}

c_fn void * ngtcp2_ringbuf_push_front(ngtcp2_ringbuf * rb) {
  rb->first = (rb->first - 1) & rb->mask;
  if (rb->len < rb->mask + 1) {
    ++rb->len;
  }
  return (void *)&rb->buf[rb->first * rb->size];
}

c_fn void * ngtcp2_ringbuf_push_back(ngtcp2_ringbuf * rb) {
  size_t offset = (rb->first + rb->len) & rb->mask;
  if (rb->len == rb->mask + 1) {
    rb->first = (rb->first + 1) & rb->mask;
  } else {
    ++rb->len;
  }
  return (void *)&rb->buf[offset * rb->size];
}

c_fn void ngtcp2_ringbuf_pop_front(ngtcp2_ringbuf * rb) {
  rb->first = (rb->first + 1) & rb->mask;
  .-rb->len;
}

c_fn void ngtcp2_ringbuf_pop_back(ngtcp2_ringbuf * rb) {
  ((void)(sizeof(((rb->len) ? 1 : 0))), __c_stmt_expr({ if (rb->len) { } else __assert_fail("rb->len", __FILE__, 99, __PRETTY_FUNCTION__); }));
  .-rb->len;
}

c_fn void ngtcp2_ringbuf_resize(ngtcp2_ringbuf * rb, size_t len) {
  ((void)(sizeof(((len <= rb->mask + 1) ? 1 : 0))), __c_stmt_expr({ if (len <= rb->mask + 1) { } else __assert_fail("len <= rb->mask + 1", __FILE__, 104, __PRETTY_FUNCTION__); }));
  rb->len = len;
}

c_fn void * ngtcp2_ringbuf_get(const ngtcp2_ringbuf * rb, size_t offset) {
  ((void)(sizeof(((offset < rb->len) ? 1 : 0))), __c_stmt_expr({ if (offset < rb->len) { } else __assert_fail("offset < rb->len", __FILE__, 109, __PRETTY_FUNCTION__); }));
  offset = (rb->first + offset) & rb->mask;
  return &rb->buf[offset * rb->size];
}

c_fn int ngtcp2_ringbuf_full(const ngtcp2_ringbuf * rb)
  requires struct_valid(rb, lean("ngtcp2_ringbuf"));
  ensures true;
{
  return rb->len == rb->mask + 1;
}

c_tu_end sourceTU

end Ngtcp2.Ringbuf
