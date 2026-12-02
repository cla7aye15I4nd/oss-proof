import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.DgramDemux

open C99

c_tu_begin sourceTU "ssl/dgram_demux.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __ssize_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __ssize_t ssize_t;

c_typedef unsigned long size_t;

c_typedef ssize_t ossl_ssize_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto int BIO_recvmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_err_is_non_fatal(unsigned int errcode);

c_proto int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src);

c_proto void BIO_ADDR_clear(BIO_ADDR * ap);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_zero(void) {
  return ossl_ticks2time(0);
}

c_fwd struct dgram_demux_st;

c_typedef struct dgram_demux_st DGRAM_DEMUX;

c_fwd struct dgram_urxe_st;

c_typedef struct dgram_urxe_st DGRAM_URXE;

c_struct dgram_urxe_st {
  struct {
    DGRAM_URXE * next;
    DGRAM_URXE * prev;
  } ossl_list_urxe;
  size_t data_len;
  size_t alloc_len;
  uint64_t processed;
  uint64_t hpr_removed;
  uint64_t datagram_id;
  BIO_ADDR peer;
  BIO_ADDR local;
  OSSL_TIME time;
  char deferred;
  char demux_state;
};

c_fwd struct ossl_list_st_urxe;

c_typedef struct ossl_list_st_urxe OSSL_LIST_urxe;

c_struct ossl_list_st_urxe {
  DGRAM_URXE * alpha;
  DGRAM_URXE * omega;
  size_t num_elems;
};

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_urxe_init_elem(DGRAM_URXE * elem) {
  memset(&elem->ossl_list_urxe, 0, (sizeof((elem->ossl_list_urxe))));
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_urxe_num(const OSSL_LIST_urxe * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline DGRAM_URXE * ossl_list_urxe_head(const OSSL_LIST_urxe * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline DGRAM_URXE * ossl_list_urxe_next(const DGRAM_URXE * elem) {
  ((void)(0));
  return elem->ossl_list_urxe.next;
}

c_pp "__attribute__((unused))"
c_fn static inline DGRAM_URXE * ossl_list_urxe_prev(const DGRAM_URXE * elem) {
  ((void)(0));
  return elem->ossl_list_urxe.prev;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_urxe_remove(OSSL_LIST_urxe * list, DGRAM_URXE * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_urxe.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_urxe.prev;
  if (elem->ossl_list_urxe.prev != ((void *)0))
    elem->ossl_list_urxe.prev->ossl_list_urxe.next = elem->ossl_list_urxe.next;
  if (elem->ossl_list_urxe.next != ((void *)0))
    elem->ossl_list_urxe.next->ossl_list_urxe.prev = elem->ossl_list_urxe.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_urxe, 0, (sizeof((elem->ossl_list_urxe))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_urxe_insert_head(OSSL_LIST_urxe * list, DGRAM_URXE * elem) {
  ((void)(0));
  if (list->alpha != ((void *)0))
    list->alpha->ossl_list_urxe.prev = elem;
  elem->ossl_list_urxe.next = list->alpha;
  elem->ossl_list_urxe.prev = ((void *)0);
  list->alpha = elem;
  if (list->omega == ((void *)0))
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_urxe_insert_tail(OSSL_LIST_urxe * list, DGRAM_URXE * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_urxe.next = elem;
  elem->ossl_list_urxe.prev = list->omega;
  elem->ossl_list_urxe.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_urxe_insert_after(OSSL_LIST_urxe * list, DGRAM_URXE * e, DGRAM_URXE * elem) {
  ((void)(0));
  elem->ossl_list_urxe.prev = e;
  elem->ossl_list_urxe.next = e->ossl_list_urxe.next;
  if (e->ossl_list_urxe.next != ((void *)0))
    e->ossl_list_urxe.next->ossl_list_urxe.prev = elem;
  e->ossl_list_urxe.next = elem;
  if (list->omega == e)
    list->omega = elem;
  list->num_elems++;
}

c_typedef OSSL_LIST_urxe DGRAM_URXE_LIST;

c_typedef_fn void ossl_dgram_demux_cb_fn(DGRAM_URXE *, void *);

c_proto void ossl_dgram_demux_set_bio(DGRAM_DEMUX * demux, BIO * net_bio);

c_proto int ossl_dgram_demux_set_mtu(DGRAM_DEMUX * demux, unsigned int mtu);

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * ossl_dgram_urxe_data(const DGRAM_URXE * e) {
  return (unsigned char *)&e[1];
}

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_proto CRYPTO_MUTEX * ossl_crypto_mutex_new(void);

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_free(CRYPTO_MUTEX * * mutex);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_struct dgram_demux_st {
  BIO * net_bio;
  size_t mtu;
  uint64_t next_datagram_id;
  OSSL_TIME (*now)(void *);
  void * now_arg;
  ossl_dgram_demux_cb_fn * default_cb;
  void * default_cb_arg;
  DGRAM_URXE_LIST urx_free;
  DGRAM_URXE_LIST urx_pending;
  char use_local_addr;
  char require_mutex;
  size_t max_free_urxe;
  CRYPTO_MUTEX * mutex;
};

c_fn void ossl_dgram_urxe_remove(DGRAM_URXE_LIST * l, DGRAM_URXE * e) {
  ossl_list_urxe_remove(l, e);
}

c_fn void ossl_dgram_urxe_insert_head(DGRAM_URXE_LIST * l, DGRAM_URXE * e) {
  ossl_list_urxe_insert_head(l, e);
}

c_fn void ossl_dgram_urxe_insert_tail(DGRAM_URXE_LIST * l, DGRAM_URXE * e) {
  ossl_list_urxe_insert_tail(l, e);
}

c_fn DGRAM_DEMUX * ossl_dgram_demux_new(BIO * net_bio, int threadsafe, OSSL_TIME (*now)(void *), void * now_arg) {
  DGRAM_DEMUX * demux;
  demux = CRYPTO_zalloc((sizeof(DGRAM_DEMUX)), "ssl/dgram_demux.c", 98);
  if (demux == ((void *)0))
    return ((void *)0);
  if (threadsafe) {
    demux->require_mutex = 1;
    demux->mutex = ossl_crypto_mutex_new();
    if (demux->mutex == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/dgram_demux.c", 107, __func__), ERR_set_error)((20), ((15 | (2 << 18L))), ((void *)0));
      CRYPTO_free(demux, "ssl/dgram_demux.c", 108);
      return ((void *)0);
    }
  }
  demux->mtu = 1500;
  demux->now = now;
  demux->now_arg = now_arg;
  ossl_dgram_demux_set_bio(demux, net_bio);
  return demux;
}

c_fn static void dgram_demux_free_urxl(DGRAM_URXE_LIST * l) {
  DGRAM_URXE * e;
  DGRAM_URXE * enext;
  for (e = ossl_list_urxe_head(l); e != ((void *)0); e = enext) {
    enext = ossl_list_urxe_next(e);
    ossl_list_urxe_remove(l, e);
    CRYPTO_free(e, "ssl/dgram_demux.c", 131);
  }
}

c_fn void ossl_dgram_demux_free(DGRAM_DEMUX * demux) {
  if (demux == ((void *)0))
    return;
  dgram_demux_free_urxl(&demux->urx_free);
  dgram_demux_free_urxl(&demux->urx_pending);
  if (demux->require_mutex)
    ossl_crypto_mutex_free(&demux->mutex);
  CRYPTO_free(demux, "ssl/dgram_demux.c", 147);
}

c_fn void ossl_dgram_demux_set_bio(DGRAM_DEMUX * demux, BIO * net_bio) {
  unsigned int mtu;
  demux->net_bio = net_bio;
  if (net_bio != ((void *)0)) {
    mtu = (unsigned int)BIO_ctrl((net_bio), 41, 0, ((void *)0));
    if (mtu >= 1200)
      ossl_dgram_demux_set_mtu(demux, mtu);
    if ((int)BIO_ctrl((net_bio), 82, 0, ((void *)0)) && (int)BIO_ctrl((net_bio), 84, (1), ((void *)0)))
      demux->use_local_addr = 1;
  }
}

c_fn int ossl_dgram_demux_set_mtu(DGRAM_DEMUX * demux, unsigned int mtu) {
  if (mtu < 1200)
    return 0;
  if (demux->require_mutex)
    ossl_crypto_mutex_lock(demux->mutex);
  demux->mtu = mtu;
  if (demux->require_mutex)
    ossl_crypto_mutex_unlock(demux->mutex);
  return 1;
}

c_fn void ossl_dgram_demux_set_max_free_urxe(DGRAM_DEMUX * demux, size_t max_free) {
  if (demux->require_mutex)
    ossl_crypto_mutex_lock(demux->mutex);
  demux->max_free_urxe = max_free;
  if (demux->require_mutex)
    ossl_crypto_mutex_unlock(demux->mutex);
}

c_fn size_t ossl_dgram_demux_get_free_list_len(DGRAM_DEMUX * demux) {
  size_t n;
  if (demux->require_mutex)
    ossl_crypto_mutex_lock(demux->mutex);
  n = ossl_list_urxe_num(&demux->urx_free);
  if (demux->require_mutex)
    ossl_crypto_mutex_unlock(demux->mutex);
  return n;
}

c_fn void ossl_dgram_demux_set_default_handler(DGRAM_DEMUX * demux, ossl_dgram_demux_cb_fn * cb, void * cb_arg) {
  demux->default_cb = cb;
  demux->default_cb_arg = cb_arg;
}

c_fn static DGRAM_URXE * dgram_demux_alloc_urxe(size_t alloc_len) {
  DGRAM_URXE * e;
  if (alloc_len >= (18446744073709551615UL) - (sizeof(DGRAM_URXE)))
    return ((void *)0);
  e = CRYPTO_zalloc((sizeof(DGRAM_URXE)) + alloc_len, "ssl/dgram_demux.c", 225);
  if (e == ((void *)0))
    return ((void *)0);
  ossl_list_urxe_init_elem(e);
  e->alloc_len = alloc_len;
  e->data_len = 0;
  return e;
}

c_fn static DGRAM_URXE * dgram_demux_resize_urxe(DGRAM_DEMUX * demux, DGRAM_URXE * e, size_t new_alloc_len) {
  DGRAM_URXE * e2;
  DGRAM_URXE * prev;
  if (!__builtin_expect(!!((e->demux_state == 0) != 0), 1))
    return ((void *)0);
  prev = ossl_list_urxe_prev(e);
  ossl_list_urxe_remove(&demux->urx_free, e);
  if (new_alloc_len >= (18446744073709551615UL) - (sizeof(DGRAM_URXE)))
    goto rollback;
  e2 = CRYPTO_realloc(e, (sizeof(DGRAM_URXE)) + new_alloc_len, "ssl/dgram_demux.c", 250);
  if (e2 == ((void *)0))
    goto rollback;
  if (prev == ((void *)0))
    ossl_list_urxe_insert_head(&demux->urx_free, e2);
  else
    ossl_list_urxe_insert_after(&demux->urx_free, prev, e2);
  e2->alloc_len = new_alloc_len;
  return e2;
  rollback:
  if (prev == ((void *)0))
    ossl_list_urxe_insert_head(&demux->urx_free, e);
  else
    ossl_list_urxe_insert_after(&demux->urx_free, prev, e);
  return ((void *)0);
}

c_fn static DGRAM_URXE * dgram_demux_reserve_urxe(DGRAM_DEMUX * demux, DGRAM_URXE * e, size_t alloc_len) {
  return e->alloc_len < alloc_len ? dgram_demux_resize_urxe(demux, e, alloc_len) : e;
}

c_fn static int dgram_demux_ensure_free_urxe(DGRAM_DEMUX * demux, size_t min_num_free) {
  DGRAM_URXE * e;
  while (ossl_list_urxe_num(&demux->urx_free) < min_num_free) {
    e = dgram_demux_alloc_urxe(demux->mtu);
    if (e == ((void *)0))
      return 0;
    ossl_list_urxe_insert_tail(&demux->urx_free, e);
    e->demux_state = 0;
  }
  return 1;
}

c_fn static int dgram_demux_recv(DGRAM_DEMUX * demux) {
  BIO_MSG msg[32];
  size_t rd;
  size_t i;
  DGRAM_URXE * urxe = ossl_list_urxe_head(&demux->urx_free);
  DGRAM_URXE * unext;
  OSSL_TIME now;
  ((void)(0));
  ((void)(0));
  if (demux->net_bio == ((void *)0))
    return (-1);
  for (i = 0; i < (ossl_ssize_t)((sizeof((msg))) / (sizeof(((msg)[0])))); ++i, urxe = ossl_list_urxe_next(urxe)) {
    if (urxe == ((void *)0)) {
      if (!__builtin_expect(!!((i > 0) != 0), 1))
        return (-2);
      break;
    }
    urxe = dgram_demux_reserve_urxe(demux, urxe, demux->mtu);
    if (urxe == ((void *)0))
      return (-2);
    memset(&msg[i], 0, (sizeof(BIO_MSG)));
    msg[i].data = ossl_dgram_urxe_data(urxe);
    msg[i].data_len = urxe->alloc_len;
    msg[i].peer = &urxe->peer;
    BIO_ADDR_clear(&urxe->peer);
    if (demux->use_local_addr)
      msg[i].local = &urxe->local;
    else
      BIO_ADDR_clear(&urxe->local);
  }
  ERR_set_mark();
  if (!BIO_recvmmsg(demux->net_bio, msg, (sizeof(BIO_MSG)), i, 0, &rd)) {
    if (BIO_err_is_non_fatal(ERR_peek_last_error())) {
      ERR_pop_to_mark();
      return (-1);
    } else {
      ERR_clear_last_mark();
      return (-2);
    }
  }
  ERR_clear_last_mark();
  now = demux->now != ((void *)0) ? demux->now(demux->now_arg) : ossl_time_zero();
  urxe = ossl_list_urxe_head(&demux->urx_free);
  for (i = 0; i < rd; ++i, urxe = unext) {
    unext = ossl_list_urxe_next(urxe);
    urxe->data_len = msg[i].data_len;
    urxe->time = now;
    urxe->datagram_id = demux->next_datagram_id++;
    ossl_list_urxe_remove(&demux->urx_free, urxe);
    ossl_list_urxe_insert_tail(&demux->urx_pending, urxe);
    urxe->demux_state = 1;
  }
  return 1;
}

c_fn static int dgram_demux_process_pending_urxe(DGRAM_DEMUX * demux, DGRAM_URXE * e) {
  if (!__builtin_expect(!!((e == ossl_list_urxe_head(&demux->urx_pending)) != 0), 1))
    return 0;
  ((void)(0));
  ossl_list_urxe_remove(&demux->urx_pending, e);
  if (demux->default_cb != ((void *)0)) {
    e->demux_state = 2;
    if (demux->require_mutex)
      ossl_crypto_mutex_unlock(demux->mutex);
    demux->default_cb(e, demux->default_cb_arg);
    if (demux->require_mutex)
      ossl_crypto_mutex_lock(demux->mutex);
  } else {
    ossl_list_urxe_insert_tail(&demux->urx_free, e);
    e->demux_state = 0;
  }
  return 1;
}

c_fn static int dgram_demux_process_pending_urxl(DGRAM_DEMUX * demux) {
  DGRAM_URXE * e;
  int ret;
  while ((e = ossl_list_urxe_head(&demux->urx_pending)) != ((void *)0))
    if ((ret = dgram_demux_process_pending_urxe(demux, e)) <= 0)
      return ret;
  return 1;
}

c_fn int ossl_dgram_demux_pump(DGRAM_DEMUX * demux) {
  int ret;
  if (demux->require_mutex)
    ossl_crypto_mutex_lock(demux->mutex);
  if (ossl_list_urxe_head(&demux->urx_pending) == ((void *)0)) {
    if (!dgram_demux_ensure_free_urxe(demux, 32)) {
      ret = (-2);
      goto end;
    }
    ret = dgram_demux_recv(demux);
    if (ret != 1)
      goto end;
    ((void)(0));
  }
  if (dgram_demux_process_pending_urxl(demux) <= 0) {
    ret = (-2);
    goto end;
  }
  ret = 1;
  end:
  if (demux->require_mutex)
    ossl_crypto_mutex_unlock(demux->mutex);
  return ret;
}

c_fn int ossl_dgram_demux_inject(DGRAM_DEMUX * demux, const unsigned char * buf, size_t buf_len, const BIO_ADDR * peer, const BIO_ADDR * local) {
  int ret = 0;
  DGRAM_URXE * urxe;
  if (demux->require_mutex)
    ossl_crypto_mutex_lock(demux->mutex);
  if (!dgram_demux_ensure_free_urxe(demux, 1))
    goto end;
  urxe = ossl_list_urxe_head(&demux->urx_free);
  ((void)(0));
  urxe = dgram_demux_reserve_urxe(demux, urxe, buf_len);
  if (urxe == ((void *)0))
    goto end;
  memcpy(ossl_dgram_urxe_data(urxe), buf, buf_len);
  urxe->data_len = buf_len;
  if (peer != ((void *)0))
    BIO_ADDR_copy(&urxe->peer, peer);
  else
    BIO_ADDR_clear(&urxe->peer);
  if (local != ((void *)0))
    BIO_ADDR_copy(&urxe->local, local);
  else
    BIO_ADDR_clear(&urxe->local);
  urxe->time = demux->now != ((void *)0) ? demux->now(demux->now_arg) : ossl_time_zero();
  ossl_list_urxe_remove(&demux->urx_free, urxe);
  urxe->datagram_id = demux->next_datagram_id++;
  ossl_list_urxe_insert_tail(&demux->urx_pending, urxe);
  urxe->demux_state = 1;
  ret = dgram_demux_process_pending_urxl(demux) > 0;
  end:
  if (demux->require_mutex)
    ossl_crypto_mutex_unlock(demux->mutex);
  return ret;
}

c_fn void ossl_dgram_demux_release_urxe(DGRAM_DEMUX * demux, DGRAM_URXE * e) {
  int cache;
  ((void)(0));
  ((void)(0));
  if (demux->require_mutex)
    ossl_crypto_mutex_lock(demux->mutex);
  cache = demux->max_free_urxe == 0 || ossl_list_urxe_num(&demux->urx_free) < demux->max_free_urxe;
  if (cache) {
    ossl_list_urxe_insert_tail(&demux->urx_free, e);
    e->demux_state = 0;
  }
  if (demux->require_mutex)
    ossl_crypto_mutex_unlock(demux->mutex);
  if (!cache)
    CRYPTO_free(e, "ssl/dgram_demux.c", 562);
}

c_fn void ossl_dgram_demux_reinject_urxe(DGRAM_DEMUX * demux, DGRAM_URXE * e) {
  ((void)(0));
  ((void)(0));
  if (demux->require_mutex)
    ossl_crypto_mutex_lock(demux->mutex);
  ossl_list_urxe_insert_head(&demux->urx_pending, e);
  e->demux_state = 1;
  if (demux->require_mutex)
    ossl_crypto_mutex_unlock(demux->mutex);
}

c_fn int ossl_dgram_demux_has_pending(const DGRAM_DEMUX * demux) {
  return ossl_list_urxe_head(&demux->urx_pending) != ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.Ssl.DgramDemux
