import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BioAddr

open C99

c_tu_begin sourceTU "crypto/bio/bio_addr.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned int __socklen_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_typedef int pthread_once_t;

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtol\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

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

c_pp "extern int * __h_errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __h_errno_location(void);

c_struct hostent {
  char * h_name;
  char * * h_aliases;
  int h_addrtype;
  int h_length;
  char * * h_addr_list;
};

c_proto extern struct hostent * gethostbyname(const char * __name);

c_struct servent {
  char * s_name;
  char * * s_aliases;
  int s_port;
  char * s_proto;
};

c_proto extern struct servent * getservbyname(const char * __name, const char * __proto);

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

c_proto extern int getaddrinfo(const char * __name, const char * __service, const struct addrinfo * __req, struct addrinfo * * __pai);

c_pp "extern void freeaddrinfo(struct addrinfo *) __attribute__((nothrow));"
c_proto extern void freeaddrinfo(struct addrinfo * __ai);

c_pp "extern const char * gai_strerror(int) __attribute__((nothrow));"
c_proto extern const char * gai_strerror(int __ecode);

c_proto extern int getnameinfo(const struct sockaddr * __sa, socklen_t __salen, char * __host, socklen_t __hostlen, char * __serv, socklen_t __servlen, int __flags);

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_pp "extern char * inet_ntoa(struct in_addr) __attribute__((nothrow));"
c_proto extern char * inet_ntoa(struct in_addr __in);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_typedef union bio_addr_st BIO_ADDR;

c_typedef struct addrinfo BIO_ADDRINFO;

c_proto BIO_ADDR * BIO_ADDR_new(void);

c_proto int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src);

c_proto int BIO_ADDR_rawmake(BIO_ADDR * ap, int family, const void * where, size_t wherelen, unsigned short port);

c_proto void BIO_ADDR_free(BIO_ADDR * arg0);

c_proto void BIO_ADDR_clear(BIO_ADDR * ap);

c_proto unsigned short BIO_ADDR_rawport(const BIO_ADDR * ap);

c_proto void BIO_ADDRINFO_free(BIO_ADDRINFO * bai);

c_enum BIO_hostserv_priorities { BIO_PARSE_PRIO_HOST, BIO_PARSE_PRIO_SERV };

c_enum BIO_lookup_type { BIO_LOOKUP_CLIENT, BIO_LOOKUP_SERVER };

c_proto int BIO_lookup_ex(const char * host, const char * service, int lookup_type, int family, int socktype, int protocol, BIO_ADDRINFO * * res);

c_proto int BIO_sock_init(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern CRYPTO_RWLOCK * bio_lookup_lock;

c_proto int BIO_ADDR_make(BIO_ADDR * ap, const struct sockaddr * sa);

c_proto const struct sockaddr * BIO_ADDR_sockaddr(const BIO_ADDR * ap);

c_proto struct sockaddr * BIO_ADDR_sockaddr_noconst(BIO_ADDR * ap);

c_proto socklen_t BIO_ADDR_sockaddr_size(const BIO_ADDR * ap);

c_global CRYPTO_RWLOCK * bio_lookup_lock;

c_global static CRYPTO_ONCE bio_lookup_init = 0;

c_fn BIO_ADDR * BIO_ADDR_new(void) {
  BIO_ADDR * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/bio/bio_addr.c", 59);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->sa.sa_family = 0;
  return ret;
}

c_fn void BIO_ADDR_free(BIO_ADDR * ap) {
  CRYPTO_free(ap, "crypto/bio/bio_addr.c", 70);
}

c_fn int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src) {
  if (dst == ((void *)0) || src == ((void *)0))
    return 0;
  if (src->sa.sa_family == 0) {
    BIO_ADDR_clear(dst);
    return 1;
  }
  return BIO_ADDR_make(dst, &src->sa);
}

c_fn BIO_ADDR * BIO_ADDR_dup(const BIO_ADDR * ap) {
  BIO_ADDR * ret = ((void *)0);
  if (ap != ((void *)0)) {
    ret = BIO_ADDR_new();
    if (ret != ((void *)0) && !BIO_ADDR_copy(ret, ap)) {
      BIO_ADDR_free(ret);
      ret = ((void *)0);
    }
  }
  return ret;
}

c_fn void BIO_ADDR_clear(BIO_ADDR * ap) {
  memset(ap, 0, (sizeof((*ap))));
  ap->sa.sa_family = 0;
}

c_fn int BIO_ADDR_make(BIO_ADDR * ap, const struct sockaddr * sa) {
  memset(ap, 0, (sizeof(BIO_ADDR)));
  if (sa->sa_family == 2) {
    memcpy(&(ap->s_in), sa, (sizeof(struct sockaddr_in)));
    return 1;
  }
  if (sa->sa_family == 10) {
    memcpy(&(ap->s_in6), sa, (sizeof(struct sockaddr_in6)));
    return 1;
  }
  if (sa->sa_family == 1) {
    memcpy(&(ap->s_un), sa, (sizeof(struct sockaddr_un)));
    return 1;
  }
  return 0;
}

c_fn int BIO_ADDR_rawmake(BIO_ADDR * ap, int family, const void * where, size_t wherelen, unsigned short port) {
  if (family == 1) {
    if (wherelen + 1 > (sizeof((ap->s_un.sun_path))))
      return 0;
    memset(&ap->s_un, 0, (sizeof((ap->s_un))));
    ap->s_un.sun_family = family;
    strncpy(ap->s_un.sun_path, where, (sizeof((ap->s_un.sun_path))) - 1);
    return 1;
  }
  if (family == 2) {
    if (wherelen != (sizeof(struct in_addr)))
      return 0;
    memset(&ap->s_in, 0, (sizeof((ap->s_in))));
    ap->s_in.sin_family = family;
    ap->s_in.sin_port = port;
    memcpy(&ap->s_in.sin_addr, where, (sizeof(struct in_addr)));
    return 1;
  }
  if (family == 10) {
    if (wherelen != (sizeof(struct in6_addr)))
      return 0;
    memset(&ap->s_in6, 0, (sizeof((ap->s_in6))));
    ap->s_in6.sin6_family = family;
    ap->s_in6.sin6_port = port;
    memcpy(&ap->s_in6.sin6_addr, where, (sizeof(struct in6_addr)));
    return 1;
  }
  return 0;
}

c_fn int BIO_ADDR_family(const BIO_ADDR * ap) {
  return ap->sa.sa_family;
}

c_fn int BIO_ADDR_rawaddress(const BIO_ADDR * ap, void * p, size_t * l) {
  size_t len = 0;
  const void * addrptr = ((void *)0);
  if (ap->sa.sa_family == 2) {
    len = (sizeof((ap->s_in.sin_addr)));
    addrptr = &ap->s_in.sin_addr;
  } else
    if (ap->sa.sa_family == 10) {
      len = (sizeof((ap->s_in6.sin6_addr)));
      addrptr = &ap->s_in6.sin6_addr;
    } else
      if (ap->sa.sa_family == 1) {
        len = strlen(ap->s_un.sun_path);
        addrptr = &ap->s_un.sun_path;
      }
  if (addrptr == ((void *)0))
    return 0;
  if (p != ((void *)0)) {
    memcpy(p, addrptr, len);
  }
  if (l != ((void *)0))
    *l = len;
  return 1;
}

c_fn unsigned short BIO_ADDR_rawport(const BIO_ADDR * ap) {
  if (ap->sa.sa_family == 2)
    return ap->s_in.sin_port;
  if (ap->sa.sa_family == 10)
    return ap->s_in6.sin6_port;
  return 0;
}

c_fn static int addr_strings(const BIO_ADDR * ap, int numeric, char * * hostname, char * * service) {
  if (BIO_sock_init() != 1)
    return 0;
  if (1) {
    int ret = 0;
    char host[1025] = "";
    char serv[32] = "";
    int flags = 0;
    if (numeric)
      flags |= 1 | 2;
    if ((ret = getnameinfo(BIO_ADDR_sockaddr(ap), BIO_ADDR_sockaddr_size(ap), host, (sizeof((host))), serv, (sizeof((serv))), flags)) != 0) {
      if (ret == -11) {
        (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 256, __func__), ERR_set_error)(2, (*__errno_location()), "calling getnameinfo()");
      } else {
        (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 261, __func__), ERR_set_error)(32, (2 | (2 << 18L)), gai_strerror(ret));
      }
      return 0;
    }
    if (serv[0] == '\x00') {
      snprintf(serv, (sizeof((serv))), "%d", __bswap_16(BIO_ADDR_rawport(ap)));
    }
    if (hostname != ((void *)0))
      *hostname = CRYPTO_strdup(host, "crypto/bio/bio_addr.c", 278);
    if (service != ((void *)0))
      *service = CRYPTO_strdup(serv, "crypto/bio/bio_addr.c", 280);
  } else {
    if (hostname != ((void *)0))
      *hostname = CRYPTO_strdup(inet_ntoa(ap->s_in.sin_addr), "crypto/bio/bio_addr.c", 284);
    if (service != ((void *)0)) {
      char serv[6];
      snprintf(serv, (sizeof((serv))), "%d", __bswap_16(ap->s_in.sin_port));
      *service = CRYPTO_strdup(serv, "crypto/bio/bio_addr.c", 288);
    }
  }
  if ((hostname != ((void *)0) && *hostname == ((void *)0)) || (service != ((void *)0) && *service == ((void *)0))) {
    if (hostname != ((void *)0)) {
      CRYPTO_free(*hostname, "crypto/bio/bio_addr.c", 295);
      *hostname = ((void *)0);
    }
    if (service != ((void *)0)) {
      CRYPTO_free(*service, "crypto/bio/bio_addr.c", 299);
      *service = ((void *)0);
    }
    return 0;
  }
  return 1;
}

c_fn char * BIO_ADDR_hostname_string(const BIO_ADDR * ap, int numeric) {
  char * hostname = ((void *)0);
  if (addr_strings(ap, numeric, &hostname, ((void *)0)))
    return hostname;
  return ((void *)0);
}

c_fn char * BIO_ADDR_service_string(const BIO_ADDR * ap, int numeric) {
  char * service = ((void *)0);
  if (addr_strings(ap, numeric, ((void *)0), &service))
    return service;
  return ((void *)0);
}

c_fn char * BIO_ADDR_path_string(const BIO_ADDR * ap) {
  if (ap->sa.sa_family == 1)
    return CRYPTO_strdup(ap->s_un.sun_path, "crypto/bio/bio_addr.c", 332);
  return ((void *)0);
}

c_fn const struct sockaddr * BIO_ADDR_sockaddr(const BIO_ADDR * ap) {
  return &(ap->sa);
}

c_fn struct sockaddr * BIO_ADDR_sockaddr_noconst(BIO_ADDR * ap) {
  return &(ap->sa);
}

c_fn socklen_t BIO_ADDR_sockaddr_size(const BIO_ADDR * ap) {
  if (ap->sa.sa_family == 2)
    return (sizeof((ap->s_in)));
  if (ap->sa.sa_family == 10)
    return (sizeof((ap->s_in6)));
  if (ap->sa.sa_family == 1)
    return (sizeof((ap->s_un)));
  return (sizeof((*ap)));
}

c_fn const BIO_ADDRINFO * BIO_ADDRINFO_next(const BIO_ADDRINFO * bai) {
  if (bai != ((void *)0))
    return bai->ai_next;
  return ((void *)0);
}

c_fn int BIO_ADDRINFO_family(const BIO_ADDRINFO * bai) {
  if (bai != ((void *)0))
    return bai->ai_family;
  return 0;
}

c_fn int BIO_ADDRINFO_socktype(const BIO_ADDRINFO * bai) {
  if (bai != ((void *)0))
    return bai->ai_socktype;
  return 0;
}

c_fn int BIO_ADDRINFO_protocol(const BIO_ADDRINFO * bai) {
  if (bai != ((void *)0)) {
    if (bai->ai_protocol != 0)
      return bai->ai_protocol;
    if (bai->ai_family == 1)
      return 0;
    switch (bai->ai_socktype) {
    case SOCK_STREAM:
      return IPPROTO_TCP;
    case SOCK_DGRAM:
      return IPPROTO_UDP;
    default:
      break;
    }
  }
  return 0;
}

c_fn socklen_t BIO_ADDRINFO_sockaddr_size(const BIO_ADDRINFO * bai) {
  if (bai != ((void *)0))
    return (socklen_t)bai->ai_addrlen;
  return 0;
}

c_fn const struct sockaddr * BIO_ADDRINFO_sockaddr(const BIO_ADDRINFO * bai) {
  if (bai != ((void *)0))
    return bai->ai_addr;
  return ((void *)0);
}

c_fn const BIO_ADDR * BIO_ADDRINFO_address(const BIO_ADDRINFO * bai) {
  if (bai != ((void *)0))
    return (BIO_ADDR *)bai->ai_addr;
  return ((void *)0);
}

c_fn void BIO_ADDRINFO_free(BIO_ADDRINFO * bai) {
  if (bai == ((void *)0))
    return;
  if (bai->ai_family != 1) {
    freeaddrinfo(bai);
    return;
  }
  while (bai != ((void *)0)) {
    BIO_ADDRINFO * next = bai->ai_next;
    CRYPTO_free(bai->ai_addr, "crypto/bio/bio_addr.c", 480);
    CRYPTO_free(bai, "crypto/bio/bio_addr.c", 481);
    bai = next;
  }
}

c_fn int BIO_parse_hostserv(const char * hostserv, char * * host, char * * service, enum BIO_hostserv_priorities hostserv_prio) {
  const char * h = ((void *)0);
  size_t hl = 0;
  const char * p = ((void *)0);
  size_t pl = 0;
  if (*hostserv == '[') {
    if ((p = (const char *)(strchr(hostserv, ']'))) == ((void *)0))
      goto spec_err;
    h = hostserv + 1;
    hl = p - h;
    p++;
    if (*p == '\x00')
      p = ((void *)0);
    else
      if (*p != ':')
        goto spec_err;
      else {
        p++;
        pl = strlen(p);
      }
  } else {
    const char * p2 = (const char *)(strrchr(hostserv, ':'));
    p = (const char *)(strchr(hostserv, ':'));
    if (p != p2)
      goto amb_err;
    if (p != ((void *)0)) {
      h = hostserv;
      hl = p - h;
      p++;
      pl = strlen(p);
    } else
      if (hostserv_prio == BIO_PARSE_PRIO_HOST) {
        h = hostserv;
        hl = strlen(h);
      } else {
        p = hostserv;
        pl = strlen(p);
      }
  }
  if (p != ((void *)0) && (const char *)(strchr(p, ':')))
    goto spec_err;
  if (h != ((void *)0) && host != ((void *)0)) {
    if (hl == 0 || (hl == 1 && h[0] == '*')) {
      *host = ((void *)0);
    } else {
      *host = CRYPTO_strndup(h, hl, "crypto/bio/bio_addr.c", 572);
      if (*host == ((void *)0))
        return 0;
    }
  }
  if (p != ((void *)0) && service != ((void *)0)) {
    if (pl == 0 || (pl == 1 && p[0] == '*')) {
      *service = ((void *)0);
    } else {
      *service = CRYPTO_strndup(p, pl, "crypto/bio/bio_addr.c", 582);
      if (*service == ((void *)0)) {
        if (h != ((void *)0) && host != ((void *)0)) {
          CRYPTO_free(*host, "crypto/bio/bio_addr.c", 585);
          *host = ((void *)0);
        }
        return 0;
      }
    }
  }
  return 1;
  amb_err:
  (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 595, __func__), ERR_set_error)((32), (129), ((void *)0));
  return 0;
  spec_err:
  (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 598, __func__), ERR_set_error)((32), (130), ((void *)0));
  return 0;
}

c_fn static int addrinfo_wrap(int family, int socktype, const void * where, size_t wherelen, unsigned short port, BIO_ADDRINFO * * bai) {
  if ((*bai = CRYPTO_zalloc((sizeof((**bai))), "crypto/bio/bio_addr.c", 616)) == ((void *)0))
    return 0;
  (*bai)->ai_family = family;
  (*bai)->ai_socktype = socktype;
  if (socktype == SOCK_STREAM)
    (*bai)->ai_protocol = IPPROTO_TCP;
  if (socktype == SOCK_DGRAM)
    (*bai)->ai_protocol = IPPROTO_UDP;
  if (family == 1)
    (*bai)->ai_protocol = 0;
  {
    BIO_ADDR * addr = BIO_ADDR_new();
    if (addr != ((void *)0)) {
      if (!BIO_ADDR_rawmake(addr, family, where, wherelen, port)) {
        BIO_ADDR_free(addr);
        BIO_ADDRINFO_free(*bai);
        *bai = ((void *)0);
        return 0;
      }
      (*bai)->ai_addr = BIO_ADDR_sockaddr_noconst(addr);
    }
  }
  (*bai)->ai_next = ((void *)0);
  if ((*bai)->ai_addr == ((void *)0)) {
    BIO_ADDRINFO_free(*bai);
    *bai = ((void *)0);
    return 0;
  }
  return 1;
}

c_proto static int do_bio_lookup_init(void);

c_global static int do_bio_lookup_init_ossl_ret_ = 0;

c_fn static void do_bio_lookup_init_ossl_(void) {
  do_bio_lookup_init_ossl_ret_ = do_bio_lookup_init();
}

c_fn static int do_bio_lookup_init(void) {
  bio_lookup_lock = CRYPTO_THREAD_lock_new();
  return bio_lookup_lock != ((void *)0);
}

c_fn int BIO_lookup(const char * host, const char * service, enum BIO_lookup_type lookup_type, int family, int socktype, BIO_ADDRINFO * * res) {
  return BIO_lookup_ex(host, service, lookup_type, family, socktype, 0, res);
}

c_fn int BIO_lookup_ex(const char * host, const char * service, int lookup_type, int family, int socktype, int protocol, BIO_ADDRINFO * * res) {
  int ret = 0;
  switch (family) {
  case 2:
  case 10:
  case 1:
  case 0:
    break;
  default:
    (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 708, __func__), ERR_set_error)((32), (131), ((void *)0));
  return 0;
  }
  if (family == 1) {
    if (addrinfo_wrap(family, socktype, host, strlen(host), 0, res))
      return 1;
    else
      (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 717, __func__), ERR_set_error)((32), ((32 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (BIO_sock_init() != 1)
    return 0;
  if (1) {
    int gai_ret = 0;
    int old_ret = 0;
    struct addrinfo hints;
    memset(&hints, 0, (sizeof((hints))));
    hints.ai_family = family;
    hints.ai_socktype = socktype;
    hints.ai_protocol = protocol;
    if (host != ((void *)0) && family == 0)
      hints.ai_flags |= 32;
    if (lookup_type == BIO_LOOKUP_SERVER)
      hints.ai_flags |= 1;
    retry:
    switch ((gai_ret = getaddrinfo(host, service, &hints, res))) {
    case -11:
      (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 754, __func__), ERR_set_error)(2, (*__errno_location()), "calling getaddrinfo()");
    (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 756, __func__), ERR_set_error)((32), ((2 | (2 << 18L))), ((void *)0));
    break;
    case -10:
      (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 761, __func__), ERR_set_error)(32, (2 | (2 << 18L)), gai_strerror(old_ret ? old_ret : gai_ret));
    break;
    case 0:
      ret = 1;
    break;
    default:
      if (hints.ai_flags & 32) {
        hints.ai_flags &= ~32;
        hints.ai_flags |= 4;
        old_ret = gai_ret;
        goto retry;
      }
    (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 777, __func__), ERR_set_error)(32, (2 | (2 << 18L)), gai_strerror(old_ret ? old_ret : gai_ret));
    break;
    }
  } else {
    const struct hostent * he;
    static in_addr_t he_fallback_address;
    static const char * he_fallback_addresses[2] = { (char *)&he_fallback_address, ((void *)0) };
    static const struct hostent he_fallback = { ((void *)0), ((void *)0), 2, (sizeof((he_fallback_address))), (char * *)&he_fallback_addresses };
    struct servent * se;
    struct servent se_fallback = { ((void *)0), ((void *)0), 0, ((void *)0) };
    if (!(CRYPTO_THREAD_run_once(&bio_lookup_init, do_bio_lookup_init_ossl_) ? do_bio_lookup_init_ossl_ret_ : 0)) {
      (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 823, __func__), ERR_set_error)((32), ((15 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (!CRYPTO_THREAD_write_lock(bio_lookup_lock))
      return 0;
    he_fallback_address = ((in_addr_t)0);
    if (host == ((void *)0)) {
      he = &he_fallback;
      switch (lookup_type) {
      case BIO_LOOKUP_CLIENT:
        he_fallback_address = ((in_addr_t)2130706433);
      break;
      case BIO_LOOKUP_SERVER:
        he_fallback_address = ((in_addr_t)0);
      break;
      default:
        ((void)(0));
      (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 843, __func__), ERR_set_error)((32), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      ret = 0;
      goto err;
      }
    } else {
      he = gethostbyname(host);
      if (he == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 868, __func__), ERR_set_error)(2, 1000 + (*__h_errno_location()), "calling gethostbyname()");
        ret = 0;
        goto err;
      }
    }
    if (service == ((void *)0)) {
      se_fallback.s_port = 0;
      se_fallback.s_proto = ((void *)0);
      se = &se_fallback;
    } else {
      char * endp = ((void *)0);
      long portnum = strtol(service, &endp, 10);
      char * proto = ((void *)0);
      switch (socktype) {
      case SOCK_STREAM:
        proto = "tcp";
      break;
      case SOCK_DGRAM:
        proto = "udp";
      break;
      }
      if (endp != service && *endp == '\x00' && portnum > 0 && portnum < 65536) {
        se_fallback.s_port = __bswap_16((unsigned short)portnum);
        se_fallback.s_proto = proto;
        se = &se_fallback;
      } else
        if (endp == service) {
          se = getservbyname(service, proto);
          if (se == ((void *)0)) {
            (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 919, __func__), ERR_set_error)(2, (*__errno_location()), "calling getservbyname()");
            goto err;
          }
        } else {
          (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 924, __func__), ERR_set_error)((32), (130), ((void *)0));
          goto err;
        }
    }
    *res = ((void *)0);
    {
      char * * addrlistp;
      size_t addresses;
      BIO_ADDRINFO * tmp_bai = ((void *)0);
      for (addrlistp = he->h_addr_list; *addrlistp != ((void *)0); addrlistp++)
        ;
      for (addresses = addrlistp - he->h_addr_list; addrlistp.-, addresses.- > 0; ) {
        if (!addrinfo_wrap(he->h_addrtype, socktype, *addrlistp, he->h_length, se->s_port, &tmp_bai))
          goto addrinfo_wrap_err;
        tmp_bai->ai_next = *res;
        *res = tmp_bai;
        continue;
        addrinfo_wrap_err:
        BIO_ADDRINFO_free(*res);
        *res = ((void *)0);
        (ERR_new(), ERR_set_debug("crypto/bio/bio_addr.c", 966, __func__), ERR_set_error)((32), ((32 | (2 << 18L))), ((void *)0));
        ret = 0;
        goto err;
      }
      ret = 1;
    }
    err:
    CRYPTO_THREAD_unlock(bio_lookup_lock);
  }
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BioAddr
