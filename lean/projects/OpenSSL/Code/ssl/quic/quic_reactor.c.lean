import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicReactor

open C99

c_tu_begin sourceTU "ssl/quic/quic_reactor.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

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

c_typedef unsigned long nfds_t;

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_proto extern int poll(struct pollfd * __fds, nfds_t __nfds, int __timeout);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_fwd struct quic_reactor_st;

c_typedef struct quic_reactor_st QUIC_REACTOR;

c_fwd struct quic_tick_result_st;

c_typedef struct quic_tick_result_st QUIC_TICK_RESULT;

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

c_proto CRYPTO_CONDVAR * ossl_crypto_condvar_new(void);

c_proto void ossl_crypto_condvar_wait(CRYPTO_CONDVAR * cv, CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_condvar_broadcast(CRYPTO_CONDVAR * cv);

c_proto void ossl_crypto_condvar_free(CRYPTO_CONDVAR * * cv);

c_struct rio_notifier_st {
  int rfd;
  int wfd;
};

c_typedef struct rio_notifier_st RIO_NOTIFIER;

c_proto int ossl_rio_notifier_init(RIO_NOTIFIER * nfy);

c_proto void ossl_rio_notifier_cleanup(RIO_NOTIFIER * nfy);

c_proto int ossl_rio_notifier_signal(RIO_NOTIFIER * nfy);

c_proto int ossl_rio_notifier_unsignal(RIO_NOTIFIER * nfy);

c_pp "__attribute__((unused))"
c_fn static inline int ossl_rio_notifier_as_fd(RIO_NOTIFIER * nfy) {
  return nfy->rfd;
}

c_struct bio_poll_descriptor_st {
  uint32_t type;
  union {
    int fd;
    void * custom;
    uintptr_t custom_ui;
    SSL * ssl;
  } value;
};

c_typedef struct bio_poll_descriptor_st BIO_POLL_DESCRIPTOR;

c_struct quic_tick_result_st {
  OSSL_TIME tick_deadline;
  char net_read_desired;
  char net_write_desired;
  char notify_other_threads;
};

c_struct quic_reactor_st {
  BIO_POLL_DESCRIPTOR poll_r;
  BIO_POLL_DESCRIPTOR poll_w;
  OSSL_TIME tick_deadline;
  void (*tick_cb)(QUIC_TICK_RESULT *, void *, uint32_t);
  void * tick_cb_arg;
  CRYPTO_MUTEX * mutex;
  RIO_NOTIFIER notifier;
  CRYPTO_CONDVAR * notifier_cv;
  size_t cur_blocking_waiters;
  unsigned int net_read_desired : 1;
  unsigned int net_write_desired : 1;
  unsigned int can_poll_r : 1;
  unsigned int can_poll_w : 1;
  unsigned int have_notifier : 1;
  unsigned int signalled_notifier : 1;
  uint64_t notify_generation;
};

c_proto const BIO_POLL_DESCRIPTOR * ossl_quic_reactor_get_poll_r(const QUIC_REACTOR * rtor);

c_proto const BIO_POLL_DESCRIPTOR * ossl_quic_reactor_get_poll_w(const QUIC_REACTOR * rtor);

c_proto int ossl_quic_reactor_can_support_poll_descriptor(const QUIC_REACTOR * rtor, const BIO_POLL_DESCRIPTOR * d);

c_proto int ossl_quic_reactor_net_read_desired(QUIC_REACTOR * rtor);

c_proto int ossl_quic_reactor_net_write_desired(QUIC_REACTOR * rtor);

c_proto OSSL_TIME ossl_quic_reactor_get_tick_deadline(QUIC_REACTOR * rtor);

c_proto int ossl_quic_reactor_tick(QUIC_REACTOR * rtor, uint32_t flags);

c_proto void ossl_quic_reactor_enter_blocking_section(QUIC_REACTOR * rtor);

c_proto void ossl_quic_reactor_leave_blocking_section(QUIC_REACTOR * rtor);

c_proto int ossl_quic_reactor_deregister_blocking_section(QUIC_REACTOR * rtor, uint64_t * gen);

c_proto static void rtor_notify_other_threads(QUIC_REACTOR * rtor);

c_fn int ossl_quic_reactor_init(QUIC_REACTOR * rtor, void (*tick_cb)(QUIC_TICK_RESULT *, void *, uint32_t), void * tick_cb_arg, CRYPTO_MUTEX * mutex, OSSL_TIME initial_tick_deadline, uint64_t flags) {
  rtor->poll_r.type = 0;
  rtor->poll_w.type = 0;
  rtor->net_read_desired = 0;
  rtor->net_write_desired = 0;
  rtor->can_poll_r = 0;
  rtor->can_poll_w = 0;
  rtor->tick_deadline = initial_tick_deadline;
  rtor->tick_cb = tick_cb;
  rtor->tick_cb_arg = tick_cb_arg;
  rtor->mutex = mutex;
  rtor->cur_blocking_waiters = 0;
  rtor->notify_generation = 0;
  if ((flags & (1U << 0)) != 0) {
    if (!ossl_rio_notifier_init(&rtor->notifier))
      return 0;
    if ((rtor->notifier_cv = ossl_crypto_condvar_new()) == ((void *)0)) {
      ossl_rio_notifier_cleanup(&rtor->notifier);
      return 0;
    }
    rtor->have_notifier = 1;
  } else {
    rtor->have_notifier = 0;
  }
  return 1;
}

c_fn void ossl_quic_reactor_cleanup(QUIC_REACTOR * rtor) {
  if (rtor == ((void *)0))
    return;
  if (rtor->have_notifier) {
    ossl_rio_notifier_cleanup(&rtor->notifier);
    rtor->have_notifier = 0;
    ossl_crypto_condvar_free(&rtor->notifier_cv);
  }
}

c_fn void ossl_quic_reactor_set_poll_r(QUIC_REACTOR * rtor, const BIO_POLL_DESCRIPTOR * r) {
  if (r == ((void *)0))
    rtor->poll_r.type = 0;
  else
    rtor->poll_r = *r;
  rtor->can_poll_r = ossl_quic_reactor_can_support_poll_descriptor(rtor, &rtor->poll_r);
}

c_fn void ossl_quic_reactor_set_poll_w(QUIC_REACTOR * rtor, const BIO_POLL_DESCRIPTOR * w) {
  if (w == ((void *)0))
    rtor->poll_w.type = 0;
  else
    rtor->poll_w = *w;
  rtor->can_poll_w = ossl_quic_reactor_can_support_poll_descriptor(rtor, &rtor->poll_w);
}

c_fn const BIO_POLL_DESCRIPTOR * ossl_quic_reactor_get_poll_r(const QUIC_REACTOR * rtor) {
  return &rtor->poll_r;
}

c_fn const BIO_POLL_DESCRIPTOR * ossl_quic_reactor_get_poll_w(const QUIC_REACTOR * rtor) {
  return &rtor->poll_w;
}

c_fn int ossl_quic_reactor_can_support_poll_descriptor(const QUIC_REACTOR * rtor, const BIO_POLL_DESCRIPTOR * d) {
  return d->type == 1;
}

c_fn int ossl_quic_reactor_can_poll_r(const QUIC_REACTOR * rtor) {
  return rtor->can_poll_r;
}

c_fn int ossl_quic_reactor_can_poll_w(const QUIC_REACTOR * rtor) {
  return rtor->can_poll_w;
}

c_fn int ossl_quic_reactor_net_read_desired(QUIC_REACTOR * rtor) {
  return rtor->net_read_desired;
}

c_fn int ossl_quic_reactor_net_write_desired(QUIC_REACTOR * rtor) {
  return rtor->net_write_desired;
}

c_fn OSSL_TIME ossl_quic_reactor_get_tick_deadline(QUIC_REACTOR * rtor) {
  return rtor->tick_deadline;
}

c_fn int ossl_quic_reactor_tick(QUIC_REACTOR * rtor, uint32_t flags) {
  QUIC_TICK_RESULT res = { { 0 } };
  rtor->tick_cb(&res, rtor->tick_cb_arg, flags);
  rtor->net_read_desired = res.net_read_desired;
  rtor->net_write_desired = res.net_write_desired;
  rtor->tick_deadline = res.tick_deadline;
  if (res.notify_other_threads)
    rtor_notify_other_threads(rtor);
  return 1;
}

c_fn RIO_NOTIFIER * ossl_quic_reactor_get0_notifier(QUIC_REACTOR * rtor) {
  return rtor->have_notifier ? &rtor->notifier : ((void *)0);
}

c_fn static int poll_two_fds(int rfd, int rfd_want_read, int wfd, int wfd_want_write, int notify_rfd, OSSL_TIME deadline, CRYPTO_MUTEX * mutex) {
  int pres;
  int timeout_ms;
  OSSL_TIME now;
  OSSL_TIME timeout;
  struct pollfd pfds[3] = { { 0 } };
  size_t npfd = 0;
  if (rfd == wfd) {
    pfds[npfd].fd = rfd;
    pfds[npfd].events = (rfd_want_read ? 1 : 0) | (wfd_want_write ? 4 : 0);
    if (rfd >= 0 && pfds[npfd].events != 0)
      ++npfd;
  } else {
    pfds[npfd].fd = rfd;
    pfds[npfd].events = (rfd_want_read ? 1 : 0);
    if (rfd >= 0 && pfds[npfd].events != 0)
      ++npfd;
    pfds[npfd].fd = wfd;
    pfds[npfd].events = (wfd_want_write ? 4 : 0);
    if (wfd >= 0 && pfds[npfd].events != 0)
      ++npfd;
  }
  if (notify_rfd >= 0) {
    pfds[npfd].fd = notify_rfd;
    pfds[npfd].events = 1;
    ++npfd;
  }
  if (!__builtin_expect(!!((npfd != 0 || !ossl_time_is_infinite(deadline)) != 0), 1))
    return 0;
  if (mutex != ((void *)0))
    ossl_crypto_mutex_unlock(mutex);
  do {
    if (ossl_time_is_infinite(deadline)) {
      timeout_ms = -1;
    } else {
      now = ossl_time_now();
      timeout = ossl_time_subtract(deadline, now);
      timeout_ms = (ossl_time2ticks(timeout) / (((uint64_t)1000000000) / 1000));
    }
    pres = poll(pfds, npfd, timeout_ms);
  } while (pres == -1 && ((*__errno_location()) == 4));
  if (mutex != ((void *)0))
    ossl_crypto_mutex_lock(mutex);
  return pres < 0 ? 0 : 1;
}

c_fn static int poll_descriptor_to_fd(const BIO_POLL_DESCRIPTOR * d, int * fd) {
  if (d == ((void *)0) || d->type == 0) {
    *fd = (-1);
    return 1;
  }
  if (d->type != 1 || d->value.fd == (-1))
    return 0;
  *fd = d->value.fd;
  return 1;
}

c_fn static int poll_two_descriptors(const BIO_POLL_DESCRIPTOR * r, int r_want_read, const BIO_POLL_DESCRIPTOR * w, int w_want_write, int notify_rfd, OSSL_TIME deadline, CRYPTO_MUTEX * mutex) {
  int rfd;
  int wfd;
  if (!poll_descriptor_to_fd(r, &rfd) || !poll_descriptor_to_fd(w, &wfd))
    return 0;
  return poll_two_fds(rfd, r_want_read, wfd, w_want_write, notify_rfd, deadline, mutex);
}

c_fn static void rtor_notify_other_threads(QUIC_REACTOR * rtor) {
  if (!rtor->have_notifier)
    return;
  if (rtor->cur_blocking_waiters == 0)
    return;
  if (!rtor->signalled_notifier) {
    ossl_rio_notifier_signal(&rtor->notifier);
    rtor->signalled_notifier = 1;
  }
  while (rtor->signalled_notifier)
    ossl_crypto_condvar_wait(rtor->notifier_cv, rtor->mutex);
}

c_fn int ossl_quic_reactor_block_until_pred(QUIC_REACTOR * rtor, int (*pred)(void *), void * pred_arg, uint32_t flags) {
  int res;
  int net_read_desired;
  int net_write_desired;
  int notifier_fd;
  OSSL_TIME tick_deadline;
  notifier_fd = (rtor->have_notifier ? ossl_rio_notifier_as_fd(&rtor->notifier) : (-1));
  for (; ; ) {
    if ((flags & (1U << 0)) != 0)
      flags &= ~(1U << 0);
    else
      ossl_quic_reactor_tick(rtor, 0);
    if ((res = pred(pred_arg)) != 0)
      return res;
    net_read_desired = ossl_quic_reactor_net_read_desired(rtor);
    net_write_desired = ossl_quic_reactor_net_write_desired(rtor);
    tick_deadline = ossl_quic_reactor_get_tick_deadline(rtor);
    if (!net_read_desired && !net_write_desired && ossl_time_is_infinite(tick_deadline))
      return 0;
    ossl_quic_reactor_enter_blocking_section(rtor);
    res = poll_two_descriptors(ossl_quic_reactor_get_poll_r(rtor), net_read_desired, ossl_quic_reactor_get_poll_w(rtor), net_write_desired, notifier_fd, tick_deadline, rtor->mutex);
    ossl_quic_reactor_leave_blocking_section(rtor);
    if (!res)
      return 0;
  }
  return res;
}

c_fn void ossl_quic_reactor_enter_blocking_section(QUIC_REACTOR * rtor) {
  ++rtor->cur_blocking_waiters;
}

c_fn int ossl_quic_reactor_deregister_blocking_section(QUIC_REACTOR * rtor, uint64_t * gen) {
  ((void)(0));
  .-rtor->cur_blocking_waiters;
  if (rtor->have_notifier && rtor->signalled_notifier && rtor->cur_blocking_waiters == 0) {
    ossl_rio_notifier_unsignal(&rtor->notifier);
    rtor->signalled_notifier = 0;
    ++rtor->notify_generation;
    ossl_crypto_condvar_broadcast(rtor->notifier_cv);
  }
  if (rtor->have_notifier && rtor->signalled_notifier) {
    *gen = rtor->notify_generation;
    return 1;
  }
  return 0;
}

c_fn static void rtor_wait_for_notifier_clear_locked(QUIC_REACTOR * rtor, uint64_t gen) {
  if (rtor->have_notifier)
    while (rtor->signalled_notifier && rtor->notify_generation == gen)
      ossl_crypto_condvar_wait(rtor->notifier_cv, rtor->mutex);
}

c_fn void ossl_quic_reactor_wait_for_notifier_clear(QUIC_REACTOR * rtor, uint64_t gen) {
  ossl_crypto_mutex_lock(rtor->mutex);
  rtor_wait_for_notifier_clear_locked(rtor, gen);
  ossl_crypto_mutex_unlock(rtor->mutex);
}

c_fn void ossl_quic_reactor_leave_blocking_section(QUIC_REACTOR * rtor) {
  uint64_t gen;
  if (ossl_quic_reactor_deregister_blocking_section(rtor, &gen))
    rtor_wait_for_notifier_clear_locked(rtor, gen);
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicReactor
