import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BioSock

open C99

c_tu_begin sourceTU "crypto/bio/bio_sock.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef unsigned int __socklen_t;

c_typedef __time_t time_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef __socklen_t socklen_t;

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

c_pp "extern int getsockname(int, struct sockaddr *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockname(int __fd, struct sockaddr * __addr, socklen_t * __len);

c_pp "extern int getsockopt(int, int, int, void *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockopt(int __fd, int __level, int __optname, void * __optval, socklen_t * __optlen);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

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

c_struct hostent {
  char * h_name;
  char * * h_aliases;
  int h_addrtype;
  int h_length;
  char * * h_addr_list;
};

c_proto extern struct hostent * gethostbyname(const char * __name);

c_struct addrinfo {
  int ai_flags;
  int ai_family;
  int ai_socktype;
  int ai_protocol;
  socklen_t ai_addrlen;
  struct sockaddr * ai_addr;
  char * ai_canonname;
  struct addrinfo * ai_next;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_typedef unsigned long nfds_t;

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_proto extern int poll(struct pollfd * __fds, nfds_t __nfds, int __timeout);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern int ioctl(int, unsigned long, ...) __attribute__((nothrow));"
c_proto extern int ioctl(int __fd, unsigned long __request, ...);

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_typedef union bio_addr_st BIO_ADDR;

c_typedef struct addrinfo BIO_ADDRINFO;

c_proto int BIO_sock_should_retry(int i);

c_proto int BIO_ADDR_rawaddress(const BIO_ADDR * ap, void * p, size_t * l);

c_proto unsigned short BIO_ADDR_rawport(const BIO_ADDR * ap);

c_proto char * BIO_ADDR_hostname_string(const BIO_ADDR * ap, int numeric);

c_proto char * BIO_ADDR_service_string(const BIO_ADDR * ap, int numeric);

c_proto int BIO_ADDRINFO_family(const BIO_ADDRINFO * bai);

c_proto int BIO_ADDRINFO_socktype(const BIO_ADDRINFO * bai);

c_proto int BIO_ADDRINFO_protocol(const BIO_ADDRINFO * bai);

c_proto const BIO_ADDR * BIO_ADDRINFO_address(const BIO_ADDRINFO * bai);

c_proto void BIO_ADDRINFO_free(BIO_ADDRINFO * bai);

c_enum BIO_hostserv_priorities { BIO_PARSE_PRIO_HOST, BIO_PARSE_PRIO_SERV };

c_proto int BIO_parse_hostserv(const char * hostserv, char * * host, char * * service, enum BIO_hostserv_priorities hostserv_prio);

c_enum BIO_lookup_type { BIO_LOOKUP_CLIENT, BIO_LOOKUP_SERVER };

c_proto int BIO_lookup(const char * host, const char * service, enum BIO_lookup_type lookup_type, int family, int socktype, BIO_ADDRINFO * * res);

c_proto int BIO_socket_ioctl(int fd, long type, void * arg);

c_proto int BIO_sock_init(void);

c_union BIO_sock_info_u {
  BIO_ADDR * addr;
};

c_enum BIO_sock_info_type { BIO_SOCK_INFO_ADDRESS };

c_proto int BIO_socket(int domain, int socktype, int protocol, int options);

c_proto int BIO_listen(int sock, const BIO_ADDR * addr, int options);

c_proto int BIO_accept_ex(int accept_sock, BIO_ADDR * addr, int options);

c_proto int BIO_closesocket(int sock);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_add_error_data(int num, ...);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_proto struct sockaddr * BIO_ADDR_sockaddr_noconst(BIO_ADDR * ap);

c_fn int BIO_get_host_ip(const char * str, unsigned char * ip) {
  BIO_ADDRINFO * res = ((void *)0);
  int ret = 0;
  if (BIO_sock_init() != 1)
    return 0;
  if (BIO_lookup(str, ((void *)0), BIO_LOOKUP_CLIENT, 2, SOCK_STREAM, &res)) {
    size_t l;
    if (BIO_ADDRINFO_family(res) != 2) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 57, __func__), ERR_set_error)((32), (107), ((void *)0));
    } else
      if (BIO_ADDR_rawaddress(BIO_ADDRINFO_address(res), ((void *)0), &l)) {
        if (__builtin_expect(!!((l == 4) != 0), 1))
          ret = BIO_ADDR_rawaddress(BIO_ADDRINFO_address(res), ip, &l);
      }
    BIO_ADDRINFO_free(res);
  } else {
    ERR_add_error_data(2, "host=", str);
  }
  return ret;
}

c_fn int BIO_get_port(const char * str, unsigned short * port_ptr) {
  BIO_ADDRINFO * res = ((void *)0);
  int ret = 0;
  if (str == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 80, __func__), ERR_set_error)((32), (113), ((void *)0));
    return 0;
  }
  if (BIO_sock_init() != 1)
    return 0;
  if (BIO_lookup(((void *)0), str, BIO_LOOKUP_CLIENT, 2, SOCK_STREAM, &res)) {
    if (BIO_ADDRINFO_family(res) != 2) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 89, __func__), ERR_set_error)((32), (141), ((void *)0));
    } else {
      *port_ptr = __bswap_16(BIO_ADDR_rawport(BIO_ADDRINFO_address(res)));
      ret = 1;
    }
    BIO_ADDRINFO_free(res);
  } else {
    ERR_add_error_data(2, "host=", str);
  }
  return ret;
}

c_fn int BIO_sock_error(int sock) {
  int j = 0;
  int i;
  socklen_t size = (sizeof((j)));
  i = getsockopt(sock, 1, 4, (void *)&j, &size);
  if (i < 0)
    return (*__errno_location());
  else
    return j;
}

c_fn struct hostent * BIO_gethostbyname(const char * name) {
  return gethostbyname(name);
}

c_fn int BIO_sock_init(void) {
  return 1;
}

c_fn void bio_sock_cleanup_int(void) {
}

c_fn int BIO_socket_ioctl(int fd, long type, void * arg) {
  int i;
  i = ioctl(fd, type, arg);
  if (i < 0)
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 248, __func__), ERR_set_error)(2, (*__errno_location()), "calling ioctlsocket()");
  return i;
}

c_fn int BIO_get_accept_socket(char * host, int bind_mode) {
  int s = (-1);
  char * h = ((void *)0);
  char * p = ((void *)0);
  BIO_ADDRINFO * res = ((void *)0);
  if (!BIO_parse_hostserv(host, &h, &p, BIO_PARSE_PRIO_SERV))
    return (-1);
  if (BIO_sock_init() != 1)
    goto err;
  if (BIO_lookup(h, p, BIO_LOOKUP_SERVER, 0, SOCK_STREAM, &res) == 0)
    goto err;
  if ((s = BIO_socket(BIO_ADDRINFO_family(res), BIO_ADDRINFO_socktype(res), BIO_ADDRINFO_protocol(res), 0)) == (-1)) {
    s = (-1);
    goto err;
  }
  if (!BIO_listen(s, BIO_ADDRINFO_address(res), bind_mode ? 1 : 0)) {
    BIO_closesocket(s);
    s = (-1);
  }
  err:
  BIO_ADDRINFO_free(res);
  CRYPTO_free(h, "crypto/bio/bio_sock.c", 284);
  CRYPTO_free(p, "crypto/bio/bio_sock.c", 285);
  return s;
}

c_fn int BIO_accept(int sock, char * * ip_port) {
  BIO_ADDR res;
  int ret = -1;
  ret = BIO_accept_ex(sock, &res, 0);
  if (ret == (int)(-1)) {
    if (BIO_sock_should_retry(ret)) {
      ret = -2;
      goto end;
    }
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 301, __func__), ERR_set_error)(2, (*__errno_location()), "calling accept()");
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 303, __func__), ERR_set_error)((32), (100), ((void *)0));
    goto end;
  }
  if (ip_port != ((void *)0)) {
    char * host = BIO_ADDR_hostname_string(&res, 1);
    char * port = BIO_ADDR_service_string(&res, 1);
    if (host == ((void *)0) || port == ((void *)0) || ossl_asprintf(ip_port, "%s:%s", host, port) < 0) {
      *ip_port = ((void *)0);
      (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 314, __func__), ERR_set_error)((32), ((32 | (2 << 18L))), ((void *)0));
      BIO_closesocket(ret);
      ret = (int)(-1);
    }
    CRYPTO_free(host, "crypto/bio/bio_sock.c", 318);
    CRYPTO_free(port, "crypto/bio/bio_sock.c", 319);
  }
  end:
  return ret;
}

c_fn int BIO_set_tcp_ndelay(int s, int on) {
  int ret = 0;
  int opt;
  opt = 6;
  ret = setsockopt(s, opt, 1, (char *)&on, (sizeof((on))));
  return (ret == 0);
}

c_fn int BIO_socket_nbio(int s, int mode) {
  int ret = -1;
  int l;
  l = mode;
  l = mode;
  ret = BIO_socket_ioctl(s, 21537, &l);
  return (ret == 0);
}

c_fn int BIO_sock_info(int sock, enum BIO_sock_info_type type, union BIO_sock_info_u * info) {
  switch (type) {
  case BIO_SOCK_INFO_ADDRESS:
    {
      socklen_t addr_len;
      int ret = 0;
      addr_len = (sizeof((*info->addr)));
      ret = getsockname(sock, BIO_ADDR_sockaddr_noconst(info->addr), &addr_len);
      if (ret == -1) {
        (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 403, __func__), ERR_set_error)(2, (*__errno_location()), "calling getsockname()");
        (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 405, __func__), ERR_set_error)((32), (132), ((void *)0));
        return 0;
      }
      if ((size_t)addr_len > (sizeof((*info->addr)))) {
        (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 409, __func__), ERR_set_error)((32), (133), ((void *)0));
        return 0;
      }
    }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/bio/bio_sock.c", 414, __func__), ERR_set_error)((32), (140), ((void *)0));
  return 0;
  }
  return 1;
}

c_fn int BIO_socket_wait(int fd, int for_read, time_t max_time) {
  struct pollfd confds;
  time_t now;
  if (fd < 0)
    return -1;
  if (max_time == 0)
    return 1;
  now = time(((void *)0));
  if (max_time < now)
    return 0;
  confds.fd = fd;
  confds.events = for_read ? 1 : 4;
  return poll(&confds, 1, (int)(max_time - now) * 1000);
}

c_fn int BIO_socket_ready(int fd, int for_read) {
  struct pollfd confds;
  if (fd < 0)
    return -1;
  confds.fd = fd;
  confds.events = for_read ? 1 : 4;
  confds.revents = 0;
  return poll(&confds, 1, 0);
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BioSock
