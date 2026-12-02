import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Balloc

open C99

c_tu_begin sourceTU "lib/ngtcp2_balloc.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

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

c_struct ngtcp2_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct ngtcp2_buf ngtcp2_buf;

c_proto void ngtcp2_buf_init(ngtcp2_buf * buf, uint8_t * begin, size_t len);

c_fn static inline size_t ngtcp2_buf_left(const ngtcp2_buf * buf) {
  return (size_t)(buf->end - buf->last);
}

c_fwd struct ngtcp2_memblock_hd;

c_typedef struct ngtcp2_memblock_hd ngtcp2_memblock_hd;

c_struct ngtcp2_memblock_hd {
  union {
    ngtcp2_memblock_hd * next;
    uint64_t pad;
  } ;
};

c_struct ngtcp2_balloc {
  const ngtcp2_mem * mem;
  size_t blklen;
  ngtcp2_memblock_hd * head;
  ngtcp2_buf buf;
};

c_typedef struct ngtcp2_balloc ngtcp2_balloc;

c_proto void ngtcp2_balloc_init(ngtcp2_balloc * balloc, size_t blklen, const ngtcp2_mem * mem);

c_proto void ngtcp2_balloc_free(ngtcp2_balloc * balloc);

c_proto int ngtcp2_balloc_get(ngtcp2_balloc * balloc, void * * pbuf, size_t n);

c_proto void ngtcp2_balloc_clear(ngtcp2_balloc * balloc);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_fn void ngtcp2_balloc_init(ngtcp2_balloc * balloc, size_t blklen, const ngtcp2_mem * mem) {
  ((void)(sizeof((((blklen & 15U) == 0) ? 1 : 0))), __c_stmt_expr({ if ((blklen & 15U) == 0) { } else __assert_fail("(blklen & 0xFU) == 0", __FILE__, 33, __PRETTY_FUNCTION__); }));
  balloc->mem = mem;
  balloc->blklen = blklen;
  balloc->head = ((void *)0);
  ngtcp2_buf_init(&balloc->buf, (void *)"", 0);
}

c_fn void ngtcp2_balloc_free(ngtcp2_balloc * balloc) {
  if (balloc == ((void *)0)) {
    return;
  }
  ngtcp2_balloc_clear(balloc);
}

c_fn void ngtcp2_balloc_clear(ngtcp2_balloc * balloc) {
  ngtcp2_memblock_hd * p;
  ngtcp2_memblock_hd * next;
  for (p = balloc->head; p; p = next) {
    next = p->next;
    ngtcp2_mem_free(balloc->mem, p);
  }
  balloc->head = ((void *)0);
  ngtcp2_buf_init(&balloc->buf, (void *)"", 0);
}

c_fn int ngtcp2_balloc_get(ngtcp2_balloc * balloc, void * * pbuf, size_t n) {
  uint8_t * p;
  ngtcp2_memblock_hd * hd;
  ((void)(sizeof(((n <= balloc->blklen) ? 1 : 0))), __c_stmt_expr({ if (n <= balloc->blklen) { } else __assert_fail("n <= balloc->blklen", __FILE__, 65, __PRETTY_FUNCTION__); }));
  if (ngtcp2_buf_left(&balloc->buf) < n) {
    p = ngtcp2_mem_malloc(balloc->mem, (sizeof(ngtcp2_memblock_hd)) + 15U + balloc->blklen);
    if (p == ((void *)0)) {
      return -501;
    }
    hd = (void *)p;
    hd->next = balloc->head;
    balloc->head = hd;
    ngtcp2_buf_init(&balloc->buf, (uint8_t *)(((uintptr_t)p + (sizeof(ngtcp2_memblock_hd)) + 15U) & ~(uintptr_t)15U), balloc->blklen);
  }
  ((void)(sizeof(((((uintptr_t)balloc->buf.last & 15U) == 0) ? 1 : 0))), __c_stmt_expr({ if (((uintptr_t)balloc->buf.last & 15U) == 0) { } else __assert_fail("((uintptr_t)balloc->buf.last & 0xFU) == 0", __FILE__, 86, __PRETTY_FUNCTION__); }));
  *pbuf = balloc->buf.last;
  balloc->buf.last += (n + 15U) & ~(size_t)15U;
  return 0;
}

c_tu_end sourceTU

end Ngtcp2.Balloc
