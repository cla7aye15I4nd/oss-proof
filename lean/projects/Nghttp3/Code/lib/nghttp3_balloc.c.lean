import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Balloc

open C99

c_tu_begin ballocTU "lib/nghttp3_balloc.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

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

c_struct nghttp3_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct nghttp3_buf nghttp3_buf;

c_proto void nghttp3_buf_init(nghttp3_buf * buf);

c_proto size_t nghttp3_buf_left(const nghttp3_buf * buf);

c_proto void * nghttp3_mem_malloc(const nghttp3_mem * mem, size_t size);

c_proto void nghttp3_mem_free(const nghttp3_mem * mem, void * ptr);

c_proto void nghttp3_buf_wrap_init(nghttp3_buf * buf, uint8_t * src, size_t len);

c_fwd struct nghttp3_memblock_hd;

c_typedef struct nghttp3_memblock_hd nghttp3_memblock_hd;

c_struct nghttp3_memblock_hd {
  union {
    nghttp3_memblock_hd * next;
    uint64_t pad;
  } ;
};

c_struct nghttp3_balloc {
  const nghttp3_mem * mem;
  size_t blklen;
  nghttp3_memblock_hd * head;
  nghttp3_buf buf;
};

c_typedef struct nghttp3_balloc nghttp3_balloc;

c_proto void nghttp3_balloc_init(nghttp3_balloc * balloc, size_t blklen, const nghttp3_mem * mem);

c_proto void nghttp3_balloc_free(nghttp3_balloc * balloc);

c_proto int nghttp3_balloc_get(nghttp3_balloc * balloc, void * * pbuf, size_t n);

c_proto void nghttp3_balloc_clear(nghttp3_balloc * balloc);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn void nghttp3_balloc_init(nghttp3_balloc * balloc, size_t blklen, const nghttp3_mem * mem) {
  ((void)(sizeof((((blklen & 15U) == 0) ? 1 : 0))), __c_stmt_expr({ if ((blklen & 15U) == 0) { } else __assert_fail("(blklen & 0xFU) == 0", __FILE__, 34, __PRETTY_FUNCTION__); }));
  balloc->mem = mem;
  balloc->blklen = blklen;
  balloc->head = ((void *)0);
  nghttp3_buf_init(&balloc->buf);
}

c_fn void nghttp3_balloc_free(nghttp3_balloc * balloc) {
  if (balloc == ((void *)0)) {
    return;
  }
  nghttp3_balloc_clear(balloc);
}

c_fn void nghttp3_balloc_clear(nghttp3_balloc * balloc) {
  nghttp3_memblock_hd * p;
  nghttp3_memblock_hd * next;
  for (p = balloc->head; p; p = next) {
    next = p->next;
    nghttp3_mem_free(balloc->mem, p);
  }
  balloc->head = ((void *)0);
  nghttp3_buf_init(&balloc->buf);
}

c_fn int nghttp3_balloc_get(nghttp3_balloc * balloc, void * * pbuf, size_t n) {
  uint8_t * p;
  nghttp3_memblock_hd * hd;
  ((void)(sizeof(((n <= balloc->blklen) ? 1 : 0))), __c_stmt_expr({ if (n <= balloc->blklen) { } else __assert_fail("n <= balloc->blklen", __FILE__, 66, __PRETTY_FUNCTION__); }));
  if (nghttp3_buf_left(&balloc->buf) < n) {
    p = nghttp3_mem_malloc(balloc->mem, (sizeof(nghttp3_memblock_hd)) + 15U + balloc->blklen);
    if (p == ((void *)0)) {
      return -901;
    }
    hd = (void *)p;
    hd->next = balloc->head;
    balloc->head = hd;
    nghttp3_buf_wrap_init(&balloc->buf, (uint8_t *)(((uintptr_t)p + (sizeof(nghttp3_memblock_hd)) + 15U) & ~(uintptr_t)15U), balloc->blklen);
  }
  ((void)(sizeof(((((uintptr_t)balloc->buf.last & 15U) == 0) ? 1 : 0))), __c_stmt_expr({ if (((uintptr_t)balloc->buf.last & 15U) == 0) { } else __assert_fail("((uintptr_t)balloc->buf.last & 0xFU) == 0", __FILE__, 85, __PRETTY_FUNCTION__); }));
  *pbuf = balloc->buf.last;
  balloc->buf.last += (n + 15U) & ~(size_t)15U;
  return 0;
}

c_tu_end ballocTU

end Nghttp3.Lib.Balloc
