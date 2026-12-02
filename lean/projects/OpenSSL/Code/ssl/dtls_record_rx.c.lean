import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.DtlsRecordRx

open C99

c_tu_begin sourceTU "ssl/dtls_record_rx.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_proto CRYPTO_MUTEX * ossl_crypto_mutex_new(void);

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_free(CRYPTO_MUTEX * * mutex);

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
c_fn static inline void ossl_list_urxe_init(OSSL_LIST_urxe * list) {
  memset(list, 0, (sizeof((*list))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_urxe_is_empty(const OSSL_LIST_urxe * list) {
  return list->num_elems == 0;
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

c_typedef OSSL_LIST_urxe DGRAM_URXE_LIST;

c_proto void ossl_dgram_demux_release_urxe(DGRAM_DEMUX * demux, DGRAM_URXE * e);

c_struct dtls_rx_st {
  DGRAM_DEMUX * demux;
  DGRAM_URXE_LIST urxe_pending;
  CRYPTO_MUTEX * mutex;
};

c_typedef struct dtls_rx_st DTLS_RX;

c_proto void ossl_dtls_rx_release_urxe(DTLS_RX * rx, DGRAM_URXE * e);

c_fn DTLS_RX * ossl_dtls_rx_new(DGRAM_DEMUX * demux) {
  DTLS_RX * rx = CRYPTO_malloc((sizeof((*rx))), "ssl/dtls_record_rx.c", 20);
  if (rx == ((void *)0))
    return ((void *)0);
  rx->demux = demux;
  ossl_list_urxe_init(&rx->urxe_pending);
  rx->mutex = ossl_crypto_mutex_new();
  if (rx->mutex == ((void *)0)) {
    CRYPTO_free(rx, "ssl/dtls_record_rx.c", 30);
    return ((void *)0);
  }
  return rx;
}

c_fn void ossl_dtls_rx_free(DTLS_RX * rx) {
  DGRAM_URXE * urxe;
  DGRAM_URXE * urxe_next;
  if (rx == ((void *)0))
    return;
  for (urxe = ossl_list_urxe_head(&rx->urxe_pending); urxe != ((void *)0); urxe = urxe_next) {
    urxe_next = ossl_list_urxe_next(urxe);
    ossl_list_urxe_remove(&rx->urxe_pending, urxe);
    ossl_dgram_demux_release_urxe(rx->demux, urxe);
  }
  rx->demux = ((void *)0);
  ossl_crypto_mutex_free(&rx->mutex);
  CRYPTO_free(rx, "ssl/dtls_record_rx.c", 62);
}

c_fn void ossl_dtls_rx_inject_urxe(DTLS_RX * rx, DGRAM_URXE * e) {
  DGRAM_URXE * oldest = ((void *)0);
  ossl_crypto_mutex_lock(rx->mutex);
  if (ossl_list_urxe_num(&rx->urxe_pending) >= 128)
    oldest = ossl_list_urxe_head(&rx->urxe_pending);
  if (oldest != ((void *)0))
    ossl_list_urxe_remove(&rx->urxe_pending, oldest);
  ossl_list_urxe_insert_tail(&rx->urxe_pending, e);
  ossl_crypto_mutex_unlock(rx->mutex);
  if (oldest != ((void *)0))
    ossl_dtls_rx_release_urxe(rx, oldest);
}

c_fn void ossl_dtls_rx_release_urxe(DTLS_RX * rx, DGRAM_URXE * e) {
  ossl_dgram_demux_release_urxe(rx->demux, e);
}

c_fn DGRAM_URXE * ossl_dtls_read_datagram(DTLS_RX * rx) {
  DGRAM_URXE * e;
  ossl_crypto_mutex_lock(rx->mutex);
  if (ossl_list_urxe_is_empty(&rx->urxe_pending)) {
    ossl_crypto_mutex_unlock(rx->mutex);
    return ((void *)0);
  }
  e = ossl_list_urxe_head(&rx->urxe_pending);
  ossl_list_urxe_remove(&rx->urxe_pending, e);
  e->demux_state = 2;
  ossl_crypto_mutex_unlock(rx->mutex);
  return e;
}

c_tu_end sourceTU

end OpenSSL.Ssl.DtlsRecordRx
