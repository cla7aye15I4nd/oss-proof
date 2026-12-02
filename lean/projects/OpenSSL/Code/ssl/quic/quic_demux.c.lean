import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicDemux

open C99

c_tu_begin sourceTU "ssl/quic/quic_demux.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_fwd struct quic_demux_st;

c_typedef struct quic_demux_st QUIC_DEMUX;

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

c_typedef_fn void ossl_dgram_demux_cb_fn(DGRAM_URXE *, void *);

c_proto DGRAM_DEMUX * ossl_dgram_demux_new(BIO * net_bio, int threadsafe, OSSL_TIME (*now)(void *), void * now_arg);

c_proto void ossl_dgram_demux_free(DGRAM_DEMUX * demux);

c_proto void ossl_dgram_demux_set_bio(DGRAM_DEMUX * demux, BIO * net_bio);

c_proto int ossl_dgram_demux_set_mtu(DGRAM_DEMUX * demux, unsigned int mtu);

c_proto void ossl_dgram_demux_set_default_handler(DGRAM_DEMUX * demux, ossl_dgram_demux_cb_fn * cb, void * cb_arg);

c_proto void ossl_dgram_demux_release_urxe(DGRAM_DEMUX * demux, DGRAM_URXE * e);

c_proto void ossl_dgram_demux_reinject_urxe(DGRAM_DEMUX * demux, DGRAM_URXE * e);

c_proto int ossl_dgram_demux_pump(DGRAM_DEMUX * demux);

c_proto int ossl_dgram_demux_inject(DGRAM_DEMUX * demux, const unsigned char * buf, size_t buf_len, const BIO_ADDR * peer, const BIO_ADDR * local);

c_proto int ossl_dgram_demux_has_pending(const DGRAM_DEMUX * demux);

c_typedef DGRAM_URXE QUIC_URXE;

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * ossl_quic_urxe_data(const QUIC_URXE * e) {
  return (unsigned char *)&e[1];
}

c_typedef_fn void ossl_quic_demux_cb_fn(QUIC_URXE *, void *, const QUIC_CONN_ID *);

c_proto int ossl_quic_wire_get_pkt_hdr_dst_conn_id(const unsigned char * buf, size_t buf_len, size_t short_conn_id_len, QUIC_CONN_ID * dst_conn_id);

c_struct quic_demux_st {
  DGRAM_DEMUX * dgram_demux;
  size_t short_conn_id_len;
  ossl_quic_demux_cb_fn * default_cb;
  void * default_cb_arg;
};

c_fn static void quic_demux_dgram_cb(DGRAM_URXE * e, void * arg) {
  QUIC_DEMUX * demux = arg;
  if (demux->default_cb != ((void *)0)) {
    QUIC_CONN_ID dst_conn_id;
    int dst_conn_id_ok;
    dst_conn_id_ok = ossl_quic_wire_get_pkt_hdr_dst_conn_id(ossl_quic_urxe_data(e), e->data_len, demux->short_conn_id_len, &dst_conn_id);
    demux->default_cb(e, demux->default_cb_arg, dst_conn_id_ok ? &dst_conn_id : ((void *)0));
  } else {
    ossl_dgram_demux_release_urxe(demux->dgram_demux, e);
  }
}

c_fn QUIC_DEMUX * ossl_quic_demux_new(BIO * net_bio, size_t short_conn_id_len, OSSL_TIME (*now)(void *), void * now_arg) {
  QUIC_DEMUX * demux;
  demux = CRYPTO_zalloc((sizeof(QUIC_DEMUX)), "ssl/quic/quic_demux.c", 80);
  if (demux == ((void *)0))
    return ((void *)0);
  demux->short_conn_id_len = short_conn_id_len;
  demux->dgram_demux = ossl_dgram_demux_new(net_bio, 0, now, now_arg);
  if (demux->dgram_demux == ((void *)0)) {
    CRYPTO_free(demux, "ssl/quic/quic_demux.c", 89);
    return ((void *)0);
  }
  ossl_dgram_demux_set_default_handler(demux->dgram_demux, quic_demux_dgram_cb, demux);
  return demux;
}

c_fn void ossl_quic_demux_free(QUIC_DEMUX * demux) {
  if (demux == ((void *)0))
    return;
  ossl_dgram_demux_free(demux->dgram_demux);
  CRYPTO_free(demux, "ssl/quic/quic_demux.c", 110);
}

c_fn void ossl_quic_demux_set_bio(QUIC_DEMUX * demux, BIO * net_bio) {
  ossl_dgram_demux_set_bio(demux->dgram_demux, net_bio);
}

c_fn int ossl_quic_demux_set_mtu(QUIC_DEMUX * demux, unsigned int mtu) {
  return ossl_dgram_demux_set_mtu(demux->dgram_demux, mtu);
}

c_fn void ossl_quic_demux_set_default_handler(QUIC_DEMUX * demux, ossl_quic_demux_cb_fn * cb, void * cb_arg) {
  demux->default_cb = cb;
  demux->default_cb_arg = cb_arg;
}

c_fn int ossl_quic_demux_pump(QUIC_DEMUX * demux) {
  int ret;
  ret = ossl_dgram_demux_pump(demux->dgram_demux);
  switch (ret) {
  case 1:
    return 1;
  case (-1):
    return (-1);
  case (-2):
  default:
    return (-2);
  }
}

c_fn int ossl_quic_demux_inject(QUIC_DEMUX * demux, const unsigned char * buf, size_t buf_len, const BIO_ADDR * peer, const BIO_ADDR * local) {
  return ossl_dgram_demux_inject(demux->dgram_demux, buf, buf_len, peer, local);
}

c_fn void ossl_quic_demux_release_urxe(QUIC_DEMUX * demux, QUIC_URXE * e) {
  ossl_dgram_demux_release_urxe(demux->dgram_demux, e);
}

c_fn void ossl_quic_demux_reinject_urxe(QUIC_DEMUX * demux, QUIC_URXE * e) {
  ossl_dgram_demux_reinject_urxe(demux->dgram_demux, e);
}

c_fn int ossl_quic_demux_has_pending(const QUIC_DEMUX * demux) {
  return ossl_dgram_demux_has_pending(demux->dgram_demux);
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicDemux
