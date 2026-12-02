import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRio.PollBuilder

open C99

c_tu_begin sourceTU "ssl/rio/poll_builder.c"


c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto void OSSL_sleep(uint64_t millis);

c_typedef unsigned long nfds_t;

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_proto extern int poll(struct pollfd * __fds, nfds_t __nfds, int __timeout);

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_sub_time(uint64_t a, uint64_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_time2ticks(OSSL_TIME t) {
  return t.t;
}

c_proto OSSL_TIME ossl_time_now(void);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_zero(void) {
  return ossl_ticks2time(0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_infinite(void) {
  return ossl_ticks2time(~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_compare(OSSL_TIME a, OSSL_TIME b) {
  if (a.t > b.t)
    return 1;
  if (a.t < b.t)
    return -1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_is_infinite(OSSL_TIME t) {
  return ossl_time_compare(t, ossl_time_infinite()) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_subtract(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_sub_time(a.t, b.t, &err);
  return err ? ossl_time_zero() : r;
}

c_struct rio_poll_builder_st {
  struct pollfd * pfd_heap;
  struct pollfd pfds[32];
  size_t pfd_num;
  size_t pfd_alloc;
};

c_typedef struct rio_poll_builder_st RIO_POLL_BUILDER;

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_add_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_sub_size_t(size_t a, size_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mul_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_div_size_t(size_t a, size_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((size_t)~(size_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mod_size_t(size_t a, size_t b, int * err) {
  if (b != 0)
    return a % b;
  *err |= 1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_div_round_up_size_t(size_t a, size_t b, int * errp) {
  size_t x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((size_t)~(size_t)0) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((size_t)~(size_t)0);
  }
  if (a == 0)
    return 0;
  x = safe_mod_size_t(a, b, err);
  return safe_add_size_t(safe_div_size_t(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_muldiv_size_t(size_t a, size_t b, size_t c, int * err) {
  int e2 = 0;
  size_t q;
  size_t r;
  size_t x;
  size_t y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((size_t)~(size_t)0);
  }
  x = safe_mul_size_t(a, b, &e2);
  if (!e2)
    return x / c;
  x = a / c;
  y = a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_size_t(q, x, &e2);
      if (r >= c - y) {
        r -= c - y;
        q = safe_add_size_t(q, 1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_size_t(x, x, &e2);
    if (y >= c - y) {
      y -= c - y;
      x = safe_add_size_t(x, 1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return q;
  overflow:
  *err |= 1;
  return ((size_t)~(size_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_neg_size_t(size_t a, int * err) {
  if (a == 0)
    return a;
  *err |= 1;
  return 1 + ~a;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_abs_size_t(size_t a, int * err) {
  return a;
}

c_fn int ossl_rio_poll_builder_init(RIO_POLL_BUILDER * rpb) {
  rpb->pfd_heap = ((void *)0);
  rpb->pfd_num = 0;
  rpb->pfd_alloc = ((sizeof((rpb->pfds))) / (sizeof(((rpb->pfds)[0]))));
  return 1;
}

c_fn void ossl_rio_poll_builder_cleanup(RIO_POLL_BUILDER * rpb) {
  if (rpb == ((void *)0))
    return;
  CRYPTO_free(rpb->pfd_heap, "ssl/rio/poll_builder.c", 40);
}

c_fn static int rpb_ensure_alloc(RIO_POLL_BUILDER * rpb, size_t alloc) {
  struct pollfd * pfd_heap_new;
  size_t total_size;
  int error = 0;
  if (alloc <= rpb->pfd_alloc)
    return 1;
  total_size = safe_mul_size_t(alloc, (sizeof(struct pollfd)), &error);
  if (error)
    return 0;
  pfd_heap_new = CRYPTO_realloc(rpb->pfd_heap, total_size, "ssl/rio/poll_builder.c", 58);
  if (pfd_heap_new == ((void *)0))
    return 0;
  if (rpb->pfd_heap == ((void *)0)) {
    memcpy(pfd_heap_new, rpb->pfds, (sizeof((rpb->pfds))));
  }
  rpb->pfd_heap = pfd_heap_new;
  rpb->pfd_alloc = alloc;
  return 1;
}

c_fn int ossl_rio_poll_builder_add_fd(RIO_POLL_BUILDER * rpb, int fd, int want_read, int want_write) {
  size_t i;
  struct pollfd * pfds = (rpb->pfd_heap != ((void *)0) ? rpb->pfd_heap : rpb->pfds);
  struct pollfd * pfd;
  if (fd < 0)
    return 0;
  for (i = 0; i < rpb->pfd_num; ++i) {
    pfd = &pfds[i];
    if (pfd->fd == -1 || pfd->fd == fd)
      break;
  }
  if (i >= rpb->pfd_alloc) {
    if (!rpb_ensure_alloc(rpb, rpb->pfd_alloc * 2))
      return 0;
    pfds = rpb->pfd_heap;
  }
  ((void)(0));
  ((void)(0));
  if (i == rpb->pfd_num || pfds[i].fd == -1)
    pfds[i].events = 0;
  pfds[i].fd = fd;
  if (want_read)
    pfds[i].events |= 1;
  if (want_write)
    pfds[i].events |= 4;
  if (i == rpb->pfd_num)
    ++rpb->pfd_num;
  return 1;
}

c_fn static int rio_poll_builder_is_empty(const RIO_POLL_BUILDER * rpb) {
  return rpb->pfd_num == 0;
}

c_fn int ossl_rio_poll_builder_poll(RIO_POLL_BUILDER * rpb, OSSL_TIME deadline) {
  int rc;
  if (rio_poll_builder_is_empty(rpb)) {
    if (ossl_time_is_infinite(deadline))
      return 0;
    OSSL_sleep((ossl_time2ticks(ossl_time_subtract(deadline, ossl_time_now())) / (((uint64_t)1000000000) / 1000)));
    return 1;
  }
  do {
    int timeout_ms;
    if (ossl_time_is_infinite(deadline))
      timeout_ms = -1;
    else
      timeout_ms = (ossl_time2ticks(ossl_time_subtract(deadline, ossl_time_now())) / (((uint64_t)1000000000) / 1000));
    rc = poll(rpb->pfd_heap != ((void *)0) ? rpb->pfd_heap : rpb->pfds, rpb->pfd_num, timeout_ms);
  } while (rc == -1 && ((*__errno_location()) == 4));
  return rc < 0 ? 0 : 1;
}

c_tu_end sourceTU

end OpenSSL.SslRio.PollBuilder
