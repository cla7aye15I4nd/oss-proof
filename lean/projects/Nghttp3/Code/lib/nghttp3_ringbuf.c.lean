import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Ringbuf

open C99

c_tu_begin ringbufTU "lib/nghttp3_ringbuf.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_typedef void * (*nghttp3_malloc)(size_t, void *);

c_typedef void (*nghttp3_free)(void *, void *);

c_typedef void * (*nghttp3_calloc)(size_t, size_t, void *);

c_typedef void * (*nghttp3_realloc)(void *, size_t, void *);

c_struct nghttp3_mem {
  void * user_data;
  nghttp3_malloc malloc;
  nghttp3_free free;
  nghttp3_calloc calloc;
  nghttp3_realloc realloc;
};

c_typedef struct nghttp3_mem nghttp3_mem;

c_proto void * nghttp3_mem_malloc(const nghttp3_mem * mem, size_t size);

c_proto void nghttp3_mem_free(const nghttp3_mem * mem, void * ptr);

c_struct nghttp3_ringbuf {
  uint8_t * buf;
  const nghttp3_mem * mem;
  size_t nmemb;
  size_t size;
  size_t first;
  size_t len;
};

c_typedef struct nghttp3_ringbuf nghttp3_ringbuf;

c_proto int nghttp3_ringbuf_init(nghttp3_ringbuf * rb, size_t nmemb, size_t size, const nghttp3_mem * mem);

c_proto void nghttp3_ringbuf_free(nghttp3_ringbuf * rb);

c_proto void * nghttp3_ringbuf_push_front(nghttp3_ringbuf * rb);

c_proto void * nghttp3_ringbuf_push_back(nghttp3_ringbuf * rb);

c_proto void nghttp3_ringbuf_pop_front(nghttp3_ringbuf * rb);

c_proto void nghttp3_ringbuf_pop_back(nghttp3_ringbuf * rb);

c_proto void nghttp3_ringbuf_resize(nghttp3_ringbuf * rb, size_t len);

c_proto void * nghttp3_ringbuf_get(nghttp3_ringbuf * rb, size_t offset);

c_fn static inline size_t nghttp3_ringbuf_len(const nghttp3_ringbuf * rb) {
  return rb->len;
}

c_proto int nghttp3_ringbuf_full(const nghttp3_ringbuf * rb);

c_proto int nghttp3_ringbuf_reserve(nghttp3_ringbuf * rb, size_t nmemb);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fn static inline long long nghttp3_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long nghttp3_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int nghttp3_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short nghttp3_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char nghttp3_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char nghttp3_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long nghttp3_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long nghttp3_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int nghttp3_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short nghttp3_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char nghttp3_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long nghttp3_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long nghttp3_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int nghttp3_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short nghttp3_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char nghttp3_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char nghttp3_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long nghttp3_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long nghttp3_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int nghttp3_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short nghttp3_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char nghttp3_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_fn static int ispow2(size_t n) {
  return n && !(n & (n - 1));
}

c_fn int nghttp3_ringbuf_init(nghttp3_ringbuf * rb, size_t nmemb, size_t size, const nghttp3_mem * mem) {
  if (nmemb) {
    ((void)(sizeof(((ispow2(nmemb)) ? 1 : 0))), __c_stmt_expr({ if (ispow2(nmemb)) { } else __assert_fail("ispow2(nmemb)", __FILE__, 44, __PRETTY_FUNCTION__); }));
    rb->buf = nghttp3_mem_malloc(mem, nmemb * size);
    if (rb->buf == ((void *)0)) {
      return -901;
    }
  } else {
    rb->buf = ((void *)0);
  }
  rb->mem = mem;
  rb->nmemb = nmemb;
  rb->size = size;
  rb->first = 0;
  rb->len = 0;
  return 0;
}

c_fn void nghttp3_ringbuf_free(nghttp3_ringbuf * rb) {
  if (rb == ((void *)0)) {
    return;
  }
  nghttp3_mem_free(rb->mem, rb->buf);
}

c_fn void * nghttp3_ringbuf_push_front(nghttp3_ringbuf * rb) {
  rb->first = (rb->first - 1) & (rb->nmemb - 1);
  rb->len = nghttp3_min_unsigned_long_int((rb->nmemb), (rb->len + 1));
  return (void *)&rb->buf[rb->first * rb->size];
}

c_fn void * nghttp3_ringbuf_push_back(nghttp3_ringbuf * rb) {
  size_t offset = (rb->first + rb->len) & (rb->nmemb - 1);
  if (rb->len == rb->nmemb) {
    rb->first = (rb->first + 1) & (rb->nmemb - 1);
  } else {
    ++rb->len;
  }
  return (void *)&rb->buf[offset * rb->size];
}

c_fn void nghttp3_ringbuf_pop_front(nghttp3_ringbuf * rb) {
  rb->first = (rb->first + 1) & (rb->nmemb - 1);
  .-rb->len;
}

c_fn void nghttp3_ringbuf_pop_back(nghttp3_ringbuf * rb) {
  ((void)(sizeof(((rb->len) ? 1 : 0))), __c_stmt_expr({ if (rb->len) { } else __assert_fail("rb->len", __FILE__, 96, __PRETTY_FUNCTION__); }));
  .-rb->len;
}

c_fn void nghttp3_ringbuf_resize(nghttp3_ringbuf * rb, size_t len) {
  ((void)(sizeof(((len <= rb->nmemb) ? 1 : 0))), __c_stmt_expr({ if (len <= rb->nmemb) { } else __assert_fail("len <= rb->nmemb", __FILE__, 101, __PRETTY_FUNCTION__); }));
  rb->len = len;
}

c_fn void * nghttp3_ringbuf_get(nghttp3_ringbuf * rb, size_t offset) {
  ((void)(sizeof(((offset < rb->len) ? 1 : 0))), __c_stmt_expr({ if (offset < rb->len) { } else __assert_fail("offset < rb->len", __FILE__, 106, __PRETTY_FUNCTION__); }));
  offset = (rb->first + offset) & (rb->nmemb - 1);
  return &rb->buf[offset * rb->size];
}

c_fn int nghttp3_ringbuf_full(const nghttp3_ringbuf * rb) {
  return rb->len == rb->nmemb;
}

c_fn int nghttp3_ringbuf_reserve(nghttp3_ringbuf * rb, size_t nmemb) {
  uint8_t * buf;
  if (rb->nmemb >= nmemb) {
    return 0;
  }
  ((void)(sizeof(((ispow2(nmemb)) ? 1 : 0))), __c_stmt_expr({ if (ispow2(nmemb)) { } else __assert_fail("ispow2(nmemb)", __FILE__, 122, __PRETTY_FUNCTION__); }));
  buf = nghttp3_mem_malloc(rb->mem, nmemb * rb->size);
  if (buf == ((void *)0)) {
    return -901;
  }
  if (rb->buf != ((void *)0)) {
    if (rb->first + rb->len <= rb->nmemb) {
      memcpy(buf, rb->buf + rb->first * rb->size, rb->len * rb->size);
      rb->first = 0;
    } else {
      memcpy(buf, rb->buf + rb->first * rb->size, (rb->nmemb - rb->first) * rb->size);
      memcpy(buf + (rb->nmemb - rb->first) * rb->size, rb->buf, (rb->len - (rb->nmemb - rb->first)) * rb->size);
      rb->first = 0;
    }
    nghttp3_mem_free(rb->mem, rb->buf);
  }
  rb->buf = buf;
  rb->nmemb = nmemb;
  return 0;
}

c_tu_end ringbufTU

end Nghttp3.Lib.Ringbuf
