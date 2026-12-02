import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BioSock2

open C99

c_tu_begin sourceTU "crypto/bio/bio_sock2.c"

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned int __socklen_t;

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __socklen_t socklen_t;

c_proto extern int close(int __fd);

c_enum __socket_type {
  SOCK_STREAM = 1,
  SOCK_DGRAM = 2,
  SOCK_RAW = 3,
  SOCK_RDM = 4,
  SOCK_SEQPACKET = 5,
  SOCK_DCCP = 6,
  SOCK_PACKET = 10,
  SOCK_CLOEXEC = 524288,
  SOCK_NONBLOCK = 2048
};

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

c_pp "extern int bind(int, const struct sockaddr *, socklen_t) __attribute__((nothrow));"
c_proto extern int bind(int __fd, const struct sockaddr * __addr, socklen_t __len);

c_proto extern int connect(int __fd, const struct sockaddr * __addr, socklen_t __len);

c_pp "extern int getsockopt(int, int, int, void *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockopt(int __fd, int __level, int __optname, void * __optval, socklen_t * __optlen);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

c_pp "extern int listen(int, int) __attribute__((nothrow));"
c_proto extern int listen(int __fd, int __n);

c_proto extern int accept(int __fd, struct sockaddr * __addr, socklen_t * __addr_len);

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_enum {
  IPPROTO_IP = 0,
  IPPROTO_ICMP = 1,
  IPPROTO_IGMP = 2,
  IPPROTO_IPIP = 4,
  IPPROTO_TCP = 6,
  IPPROTO_EGP = 8,
  IPPROTO_PUP = 12,
  IPPROTO_UDP = 17,
  IPPROTO_IDP = 22,
  IPPROTO_TP = 29,
  IPPROTO_DCCP = 33,
  IPPROTO_IPV6 = 41,
  IPPROTO_RSVP = 46,
  IPPROTO_GRE = 47,
  IPPROTO_ESP = 50,
  IPPROTO_AH = 51,
  IPPROTO_MTP = 92,
  IPPROTO_BEETPH = 94,
  IPPROTO_ENCAP = 98,
  IPPROTO_PIM = 103,
  IPPROTO_COMP = 108,
  IPPROTO_L2TP = 115,
  IPPROTO_SCTP = 132,
  IPPROTO_UDPLITE = 136,
  IPPROTO_MPLS = 137,
  IPPROTO_ETHERNET = 143,
  IPPROTO_RAW = 255,
  IPPROTO_SMC = 256,
  IPPROTO_MPTCP = 262,
  IPPROTO_MAX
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

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_sock_should_retry(int i);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_proto int BIO_socket_nbio(int fd, int mode);

c_proto int BIO_sock_init(void);

c_proto int BIO_bind(int sock, const BIO_ADDR * addr, int options);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const struct sockaddr * BIO_ADDR_sockaddr(const BIO_ADDR * ap);

c_proto struct sockaddr * BIO_ADDR_sockaddr_noconst(BIO_ADDR * ap);

c_proto socklen_t BIO_ADDR_sockaddr_size(const BIO_ADDR * ap);

c_fn int BIO_socket(int domain, int socktype, int protocol, int options) {
  int sock = -1;
  if (BIO_sock_init() != 1)
    return (-1);
  sock = socket(domain, socktype, protocol);
  if (sock == -1) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 51, __func__), ERR_set_error)(2, (*__errno_location()), "calling socket()");
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 53, __func__), ERR_set_error)((32), (118), ((void *)0));
    return (-1);
  }
  return sock;
}

c_fn int BIO_connect(int sock, const BIO_ADDR * addr, int options) {
  const int on = 1;
  if (sock == -1) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 86, __func__), ERR_set_error)((32), (135), ((void *)0));
    return 0;
  }
  if (!BIO_socket_nbio(sock, (options & 8) != 0))
    return 0;
  if (options & 4) {
    if (setsockopt(sock, 1, 9, (const void *)&on, (sizeof((on)))) != 0) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 97, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 99, __func__), ERR_set_error)((32), (137), ((void *)0));
      return 0;
    }
  }
  if (options & 16) {
    if (setsockopt(sock, IPPROTO_TCP, 1, (const void *)&on, (sizeof((on)))) != 0) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 108, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 110, __func__), ERR_set_error)((32), (138), ((void *)0));
      return 0;
    }
  }
  if (options & 32) {
  }
  if (connect(sock, BIO_ADDR_sockaddr(addr), BIO_ADDR_sockaddr_size(addr)) == -1) {
    if (!BIO_sock_should_retry(-1)) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 183, __func__), ERR_set_error)(2, (*__errno_location()), "calling connect()");
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 185, __func__), ERR_set_error)((32), (103), ((void *)0));
    }
    return 0;
  }
  return 1;
}

c_fn int BIO_bind(int sock, const BIO_ADDR * addr, int options) {
  int on = 1;
  if (sock == -1) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 215, __func__), ERR_set_error)((32), (135), ((void *)0));
    return 0;
  }
  if (options & 1) {
    if (setsockopt(sock, 1, 2, (const void *)&on, (sizeof((on)))) != 0) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 228, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 230, __func__), ERR_set_error)((32), (139), ((void *)0));
      return 0;
    }
  }
  if (bind(sock, BIO_ADDR_sockaddr(addr), BIO_ADDR_sockaddr_size(addr)) != 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 237, __func__), ERR_set_error)(2, (*__errno_location()), "calling bind()");
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 239, __func__), ERR_set_error)((32), (117), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int BIO_listen(int sock, const BIO_ADDR * addr, int options) {
  int on = 1;
  int socktype;
  socklen_t socktype_len = (sizeof((socktype)));
  if (sock == -1) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 291, __func__), ERR_set_error)((32), (135), ((void *)0));
    return 0;
  }
  if (getsockopt(sock, 1, 3, (void *)&socktype, &socktype_len) != 0 || socktype_len != (sizeof((socktype)))) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 299, __func__), ERR_set_error)(2, (*__errno_location()), "calling getsockopt()");
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 301, __func__), ERR_set_error)((32), (134), ((void *)0));
    return 0;
  }
  if (!BIO_socket_nbio(sock, (options & 8) != 0))
    return 0;
  if (options & 4) {
    if (setsockopt(sock, 1, 9, (const void *)&on, (sizeof((on)))) != 0) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 312, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 314, __func__), ERR_set_error)((32), (137), ((void *)0));
      return 0;
    }
  }
  if (options & 16) {
    if (setsockopt(sock, IPPROTO_TCP, 1, (const void *)&on, (sizeof((on)))) != 0) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 323, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 325, __func__), ERR_set_error)((32), (138), ((void *)0));
      return 0;
    }
  }
  if (BIO_ADDR_family(addr) == 10) {
    on = options & 2 ? 1 : 0;
    if (setsockopt(sock, IPPROTO_IPV6, 26, (const void *)&on, (sizeof((on)))) != 0) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 341, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 343, __func__), ERR_set_error)((32), (136), ((void *)0));
      return 0;
    }
  }
  if (!BIO_bind(sock, addr, options))
    return 0;
  if (socktype != SOCK_DGRAM && listen(sock, 4096) == -1) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 353, __func__), ERR_set_error)(2, (*__errno_location()), "calling listen()");
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 355, __func__), ERR_set_error)((32), (119), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int BIO_accept_ex(int accept_sock, BIO_ADDR * addr_, int options) {
  socklen_t len;
  int accepted_sock;
  BIO_ADDR locaddr;
  BIO_ADDR * addr = addr_ == ((void *)0) ? &locaddr : addr_;
  len = (sizeof((*addr)));
  accepted_sock = accept(accept_sock, BIO_ADDR_sockaddr_noconst(addr), &len);
  if (accepted_sock == -1) {
    if (!BIO_sock_should_retry(accepted_sock)) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 430, __func__), ERR_set_error)(2, (*__errno_location()), "calling accept()");
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock2.c", 432, __func__), ERR_set_error)((32), (100), ((void *)0));
    }
    return (-1);
  }
  if (!BIO_socket_nbio(accepted_sock, (options & 8) != 0)) {
    close(accepted_sock);
    return (-1);
  }
  return accepted_sock;
}

c_fn int BIO_closesocket(int sock) {
  if (sock < 0 || close(sock) < 0)
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BioSock2
