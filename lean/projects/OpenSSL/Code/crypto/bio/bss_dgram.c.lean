import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBio.BssDgram

open C99

c_tu_begin sourceTU "crypto/bio/bss_dgram.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef long __ssize_t;

c_typedef long __syscall_slong_t;

c_typedef unsigned int __socklen_t;

c_typedef __ssize_t ssize_t;

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef __time_t time_t;

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef __socklen_t socklen_t;

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "struct __attribute__((may_alias)) sockaddr_storage;"
c_struct sockaddr_storage {
  sa_family_t ss_family;
  char __ss_padding[118];
  unsigned long __ss_align;
};

c_enum {
  MSG_OOB = 1,
  MSG_PEEK = 2,
  MSG_DONTROUTE = 4,
  MSG_TRYHARD = 4,
  MSG_CTRUNC = 8,
  MSG_PROXY = 16,
  MSG_TRUNC = 32,
  MSG_DONTWAIT = 64,
  MSG_EOR = 128,
  MSG_WAITALL = 256,
  MSG_FIN = 512,
  MSG_SYN = 1024,
  MSG_CONFIRM = 2048,
  MSG_RST = 4096,
  MSG_ERRQUEUE = 8192,
  MSG_NOSIGNAL = 16384,
  MSG_MORE = 32768,
  MSG_WAITFORONE = 65536,
  MSG_BATCH = 262144,
  MSG_SOCK_DEVMEM = 33554432,
  MSG_ZEROCOPY = 67108864,
  MSG_FASTOPEN = 536870912,
  MSG_CMSG_CLOEXEC = 1073741824
};

c_struct msghdr {
  void * msg_name;
  socklen_t msg_namelen;
  struct iovec * msg_iov;
  size_t msg_iovlen;
  void * msg_control;
  size_t msg_controllen;
  int msg_flags;
};

c_struct cmsghdr {
  size_t cmsg_len;
  int cmsg_level;
  int cmsg_type;
  unsigned char __cmsg_data[];
};

c_pp "extern struct cmsghdr * __cmsg_nxthdr(struct msghdr *, struct cmsghdr *) __attribute__((nothrow));"
c_proto extern struct cmsghdr * __cmsg_nxthdr(struct msghdr * __mhdr, struct cmsghdr * __cmsg);

c_pp "extern inline struct cmsghdr * __cmsg_nxthdr(struct msghdr *, struct cmsghdr *) __attribute__((gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) struct cmsghdr * __cmsg_nxthdr(struct msghdr * __mhdr, struct cmsghdr * __cmsg) {"
c_pp "  unsigned char * __msg_control_ptr = (unsigned char *)__mhdr->msg_control;"
c_pp "  unsigned char * __cmsg_ptr = (unsigned char *)__cmsg;"
c_pp "  size_t __size_needed = (sizeof(struct cmsghdr)) + (((sizeof(size_t)) - ((__cmsg->cmsg_len) & ((sizeof(size_t)) - 1))) & ((sizeof(size_t)) - 1));"
c_pp "  if ((size_t)__cmsg->cmsg_len < (sizeof(struct cmsghdr)))"
c_pp "    return (struct cmsghdr *)0;"
c_pp "  if (((size_t)(__msg_control_ptr + __mhdr->msg_controllen - __cmsg_ptr) < __size_needed) || ((size_t)(__msg_control_ptr + __mhdr->msg_controllen - __cmsg_ptr - __size_needed) < __cmsg->cmsg_len))"
c_pp "    return (struct cmsghdr *)0;"
c_pp "  __cmsg = (struct cmsghdr *)((unsigned char *)__cmsg + (((__cmsg->cmsg_len) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)));"
c_pp "  return __cmsg;"
c_pp "}"

c_typedef union {
  struct sockaddr * restrict __sockaddr__;
  struct sockaddr_at * restrict __sockaddr_at__;
  struct sockaddr_ax25 * restrict __sockaddr_ax25__;
  struct sockaddr_dl * restrict __sockaddr_dl__;
  struct sockaddr_eon * restrict __sockaddr_eon__;
  struct sockaddr_in * restrict __sockaddr_in__;
  struct sockaddr_in6 * restrict __sockaddr_in6__;
  struct sockaddr_inarp * restrict __sockaddr_inarp__;
  struct sockaddr_ipx * restrict __sockaddr_ipx__;
  struct sockaddr_iso * restrict __sockaddr_iso__;
  struct sockaddr_ns * restrict __sockaddr_ns__;
  struct sockaddr_un * restrict __sockaddr_un__;
  struct sockaddr_x25 * restrict __sockaddr_x25__;
} __SOCKADDR_ARG;

c_typedef union {
  const struct sockaddr * restrict __sockaddr__;
  const struct sockaddr_at * restrict __sockaddr_at__;
  const struct sockaddr_ax25 * restrict __sockaddr_ax25__;
  const struct sockaddr_dl * restrict __sockaddr_dl__;
  const struct sockaddr_eon * restrict __sockaddr_eon__;
  const struct sockaddr_in * restrict __sockaddr_in__;
  const struct sockaddr_in6 * restrict __sockaddr_in6__;
  const struct sockaddr_inarp * restrict __sockaddr_inarp__;
  const struct sockaddr_ipx * restrict __sockaddr_ipx__;
  const struct sockaddr_iso * restrict __sockaddr_iso__;
  const struct sockaddr_ns * restrict __sockaddr_ns__;
  const struct sockaddr_un * restrict __sockaddr_un__;
  const struct sockaddr_x25 * restrict __sockaddr_x25__;
} __CONST_SOCKADDR_ARG;

c_struct mmsghdr {
  struct msghdr msg_hdr;
  unsigned int msg_len;
};

c_pp "extern int getsockname(int, __SOCKADDR_ARG, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockname(int __fd, __SOCKADDR_ARG __addr, socklen_t * __len);

c_pp "extern int getpeername(int, __SOCKADDR_ARG, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getpeername(int __fd, __SOCKADDR_ARG __addr, socklen_t * __len);

c_proto extern ssize_t sendto(int __fd, const void * __buf, size_t __n, int __flags, __CONST_SOCKADDR_ARG __addr, socklen_t __addr_len);

c_proto extern ssize_t recvfrom(int __fd, void * __buf, size_t __n, int __flags, __SOCKADDR_ARG __addr, socklen_t * __addr_len);

c_proto extern int sendmmsg(int __fd, struct mmsghdr * __vmessages, unsigned int __vlen, int __flags);

c_proto extern int recvmmsg(int __fd, struct mmsghdr * __vmessages, unsigned int __vlen, int __flags, struct timespec * __tmo);

c_pp "extern int getsockopt(int, int, int, void *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockopt(int __fd, int __level, int __optname, void * __optval, socklen_t * __optlen);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_struct in_pktinfo {
  int ipi_ifindex;
  struct in_addr ipi_spec_dst;
  struct in_addr ipi_addr;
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

c_struct in6_pktinfo {
  struct in6_addr ipi6_addr;
  unsigned int ipi6_ifindex;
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

c_proto void BIO_set_flags(BIO * b, int flags);

c_proto void BIO_clear_flags(BIO * b, int flags);

c_typedef long (*BIO_callback_fn)(BIO *, int, const char *, int, long, long);

c_typedef long (*BIO_callback_fn_ex)(BIO *, int, const char *, size_t, int, long, int, size_t *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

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

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto long BIO_int_ctrl(BIO * bp, int cmd, long larg, int iarg);

c_proto const BIO_METHOD * BIO_s_datagram(void);

c_proto int BIO_dgram_non_fatal_error(int error);

c_proto void BIO_ADDR_clear(BIO_ADDR * ap);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_proto int BIO_ADDR_rawaddress(const BIO_ADDR * ap, void * p, size_t * l);

c_proto int BIO_socket_nbio(int fd, int mode);

c_proto int BIO_closesocket(int sock);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

c_proto int bwrite_conv(BIO * bio, const char * data, size_t datal, size_t * written);

c_proto int bread_conv(BIO * bio, char * data, size_t datal, size_t * read);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_time(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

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
c_fn static inline struct timeval ossl_time_to_timeval(OSSL_TIME t) {
  struct timeval tv;
  int err = 0;
  t.t = safe_add_time(t.t, ((((uint64_t)1000000000) / 1000) / 1000) - 1, &err);
  if (err)
    t = ossl_time_infinite();
  tv.tv_sec = (time_t)(t.t / ((uint64_t)1000000000));
  tv.tv_usec = (t.t % ((uint64_t)1000000000)) / ((((uint64_t)1000000000) / 1000) / 1000);
  return tv;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_from_timeval(struct timeval tv) {
  OSSL_TIME t;
  if (tv.tv_sec < 0)
    return ossl_time_zero();
  t.t = tv.tv_sec * ((uint64_t)1000000000) + tv.tv_usec * ((((uint64_t)1000000000) / 1000) / 1000);
  return t;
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
c_fn static inline int ossl_time_is_zero(OSSL_TIME t) {
  return ossl_time_compare(t, ossl_time_zero()) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_subtract(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_sub_time(a.t, b.t, &err);
  return err ? ossl_time_zero() : r;
}

c_struct bio_st {
  OSSL_LIB_CTX * libctx;
  const BIO_METHOD * method;
  BIO_callback_fn callback;
  BIO_callback_fn_ex callback_ex;
  char * cb_arg;
  int init;
  int shutdown;
  int flags;
  int retry_reason;
  int num;
  void * ptr;
  struct bio_st * next_bio;
  struct bio_st * prev_bio;
  CRYPTO_REF_COUNT references;
  uint64_t num_read;
  uint64_t num_write;
  CRYPTO_EX_DATA ex_data;
};

c_struct bio_dgram_data_st {
  BIO_ADDR peer;
  BIO_ADDR local_addr;
  unsigned int connected;
  unsigned int _errno;
  unsigned int mtu;
  OSSL_TIME next_timeout;
  OSSL_TIME socket_timeout;
  unsigned int peekmode;
  char local_addr_enabled;
};

c_typedef struct bio_dgram_data_st bio_dgram_data;

c_proto int BIO_ADDR_make(BIO_ADDR * ap, const struct sockaddr * sa);

c_proto const struct sockaddr * BIO_ADDR_sockaddr(const BIO_ADDR * ap);

c_proto struct sockaddr * BIO_ADDR_sockaddr_noconst(BIO_ADDR * ap);

c_proto socklen_t BIO_ADDR_sockaddr_size(const BIO_ADDR * ap);

c_proto static int dgram_write(BIO * h, const char * buf, int num);

c_proto static int dgram_read(BIO * h, char * buf, int size);

c_proto static int dgram_puts(BIO * h, const char * str);

c_proto static long dgram_ctrl(BIO * h, int cmd, long arg1, void * arg2);

c_proto static int dgram_new(BIO * h);

c_proto static int dgram_free(BIO * data);

c_proto static int dgram_clear(BIO * bio);

c_proto static int dgram_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * num_processed);

c_proto static int dgram_recvmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * num_processed);

c_proto static int BIO_dgram_should_retry(int s);

c_global static const BIO_METHOD methods_dgramp = {
  (21 | 1024 | 256), "datagram socket", bwrite_conv, dgram_write, bread_conv, dgram_read, dgram_puts, ((void *)0),
  dgram_ctrl, dgram_new, dgram_free, ((void *)0), dgram_sendmmsg, dgram_recvmmsg
};

c_fn const BIO_METHOD * BIO_s_datagram(void) {
  return &methods_dgramp;
}

c_fn BIO * BIO_new_dgram(int fd, int close_flag) {
  BIO * ret;
  ret = BIO_new(BIO_s_datagram());
  if (ret == ((void *)0))
    return ((void *)0);
  BIO_int_ctrl(ret, 104, close_flag, fd);
  return ret;
}

c_fn static int dgram_new(BIO * bi) {
  bio_dgram_data * data = CRYPTO_zalloc((sizeof((*data))), "crypto/bio/bss_dgram.c", 260);
  if (data == ((void *)0))
    return 0;
  bi->ptr = data;
  return 1;
}

c_fn static int dgram_free(BIO * a) {
  bio_dgram_data * data;
  if (a == ((void *)0))
    return 0;
  if (!dgram_clear(a))
    return 0;
  data = (bio_dgram_data *)a->ptr;
  CRYPTO_free(data, "crypto/bio/bss_dgram.c", 278);
  return 1;
}

c_fn static int dgram_clear(BIO * a) {
  if (a == ((void *)0))
    return 0;
  if (a->shutdown) {
    if (a->init) {
      BIO_closesocket(a->num);
    }
    a->init = 0;
    a->flags = 0;
  }
  return 1;
}

c_fn static void dgram_adjust_rcv_timeout(BIO * b) {
  bio_dgram_data * data = (bio_dgram_data *)b->ptr;
  OSSL_TIME timeleft;
  if (!ossl_time_is_zero(data->next_timeout)) {
    struct timeval tv;
    socklen_t sz = (sizeof((tv)));
    if (getsockopt(b->num, 1, 20, &tv, &sz) < 0)
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 322, __func__), ERR_set_error)(2, (*__errno_location()), "calling getsockopt()");
    else
      data->socket_timeout = ossl_time_from_timeval(tv);
    timeleft = ossl_time_subtract(data->next_timeout, ossl_time_now());
    if (ossl_time_compare(timeleft, ossl_ticks2time(((((uint64_t)1000000000) / 1000) / 1000))) < 0)
      timeleft = ossl_ticks2time(((((uint64_t)1000000000) / 1000) / 1000));
    if (ossl_time_is_zero(data->socket_timeout) || ossl_time_compare(data->socket_timeout, timeleft) >= 0) {
      tv = ossl_time_to_timeval(timeleft);
      if (setsockopt(b->num, 1, 20, &tv, (sizeof((tv)))) < 0)
        (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 351, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
    }
  }
}

c_fn static void dgram_update_local_addr(BIO * b) {
  bio_dgram_data * data = (bio_dgram_data *)b->ptr;
  socklen_t addr_len = (sizeof((data->local_addr)));
  if (getsockname(b->num, (__SOCKADDR_ARG){ .__sockaddr__ = &data->local_addr.sa }, &addr_len) < 0)
    BIO_ADDR_clear(&data->local_addr);
}

c_fn static int dgram_get_sock_family(BIO * b) {
  bio_dgram_data * data = (bio_dgram_data *)b->ptr;
  return data->local_addr.sa.sa_family;
}

c_fn static void dgram_reset_rcv_timeout(BIO * b) {
  bio_dgram_data * data = (bio_dgram_data *)b->ptr;
  if (!ossl_time_is_zero(data->next_timeout)) {
    struct timeval tv = ossl_time_to_timeval(data->socket_timeout);
    if (setsockopt(b->num, 1, 20, &tv, (sizeof((tv)))) < 0)
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 399, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
  }
}

c_fn static int dgram_read(BIO * b, char * out, int outl) {
  int ret = 0;
  bio_dgram_data * data = (bio_dgram_data *)b->ptr;
  int flags = 0;
  BIO_ADDR peer;
  socklen_t len = (sizeof((peer)));
  if (out != ((void *)0) && outl > 0) {
    (*__errno_location()) = 0;
    BIO_ADDR_clear(&peer);
    dgram_adjust_rcv_timeout(b);
    if (data->peekmode)
      flags = MSG_PEEK;
    ret = recvfrom(b->num, out, outl, flags, (__SOCKADDR_ARG){ .__sockaddr__ = BIO_ADDR_sockaddr_noconst(&peer) }, &len);
    if (!data->connected && ret >= 0)
      BIO_ctrl(b, 44, 0, &peer);
    BIO_clear_flags(b, ((1 | 2 | 4) | 8));
    if (ret < 0) {
      if (BIO_dgram_should_retry(ret)) {
        BIO_set_flags(b, (1 | 8));
        data->_errno = (*__errno_location());
      }
    }
    dgram_reset_rcv_timeout(b);
  }
  return ret;
}

c_fn static int dgram_write(BIO * b, const char * in, int inl) {
  int ret;
  bio_dgram_data * data = (bio_dgram_data *)b->ptr;
  (*__errno_location()) = 0;
  if (data->connected)
    ret = write((b->num), (in), (inl));
  else {
    int peerlen = BIO_ADDR_sockaddr_size(&data->peer);
    ret = sendto(b->num, in, inl, 0, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = BIO_ADDR_sockaddr(&data->peer) }, peerlen);
  }
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (ret <= 0) {
    if (BIO_dgram_should_retry(ret)) {
      BIO_set_flags(b, (2 | 8));
      data->_errno = (*__errno_location());
    }
  }
  return ret;
}

c_fn static long dgram_get_mtu_overhead(BIO_ADDR * addr) {
  long ret;
  switch (BIO_ADDR_family(addr)) {
  case 2:
    ret = 28;
  break;
  case 10:
    {
      struct in6_addr tmp_addr;
      if (BIO_ADDR_rawaddress(addr, &tmp_addr, ((void *)0)) && (__c_stmt_expr({ const struct in6_addr * __a = (const struct in6_addr *)(&tmp_addr); __a->__in6_u.__u6_addr32[0] == 0 && __a->__in6_u.__u6_addr32[1] == 0 && __a->__in6_u.__u6_addr32[2] == __bswap_32(65535); })))
        ret = 28;
      else
        ret = 48;
    }
  break;
  default:
    ret = 28;
  break;
  }
  return ret;
}

c_fn static int enable_local_addr(BIO * b, int enable) {
  int af = dgram_get_sock_family(b);
  if (af == 2) {
    if (setsockopt(b->num, IPPROTO_IP, 8, (void *)&enable, (sizeof((enable)))) < 0)
      return 0;
    return 1;
  }
  if (af == 10) {
    if (setsockopt(b->num, IPPROTO_IPV6, 49, &enable, (sizeof((enable)))) < 0)
      return 0;
    return 1;
  }
  return 0;
}

c_fn static long dgram_ctrl(BIO * b, int cmd, long num, void * ptr) {
  long ret = 1;
  int * ip;
  bio_dgram_data * data = ((void *)0);
  int sockopt_val = 0;
  int d_errno;
  socklen_t sockopt_len;
  socklen_t addr_len;
  BIO_ADDR addr;
  struct sockaddr_storage ss;
  socklen_t ss_len = (sizeof((ss)));
  data = (bio_dgram_data *)b->ptr;
  switch (cmd) {
  case 1:
    num = 0;
  ret = 0;
  break;
  case 3:
    ret = 0;
  break;
  case 104:
    dgram_clear(b);
  b->num = *((int *)ptr);
  b->shutdown = (int)num;
  b->init = 1;
  dgram_update_local_addr(b);
  if (getpeername(b->num, (__SOCKADDR_ARG){ .__sockaddr__ = (struct sockaddr *)&ss }, &ss_len) == 0) {
    BIO_ADDR_make(&data->peer, BIO_ADDR_sockaddr((BIO_ADDR *)&ss));
    data->connected = 1;
  }
  if (data->local_addr_enabled) {
    if (enable_local_addr(b, 1) < 1)
      data->local_addr_enabled = 0;
  }
  break;
  case 105:
    if (b->init) {
      ip = (int *)ptr;
      if (ip != ((void *)0))
        *ip = b->num;
      ret = b->num;
    } else
      ret = -1;
  break;
  case 8:
    ret = b->shutdown;
  break;
  case 9:
    b->shutdown = (int)num;
  break;
  case 10:
  case 13:
    ret = 0;
  break;
  case 12:
  case 11:
    ret = 1;
  break;
  case 31:
    BIO_ADDR_make(&data->peer, BIO_ADDR_sockaddr((BIO_ADDR *)ptr));
  break;
  case 39:
    addr_len = (socklen_t)(sizeof((addr)));
  BIO_ADDR_clear(&addr);
  if (getsockname(b->num, (__SOCKADDR_ARG){ .__sockaddr__ = &addr.sa }, &addr_len) < 0) {
    ret = 0;
    break;
  }
  switch (addr.sa.sa_family) {
  case 2:
    sockopt_val = 2;
  if ((ret = setsockopt(b->num, IPPROTO_IP, 10, &sockopt_val, (sizeof((sockopt_val))))) < 0)
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 634, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
  break;
  case 10:
    sockopt_val = 2;
  if ((ret = setsockopt(b->num, IPPROTO_IPV6, 23, &sockopt_val, (sizeof((sockopt_val))))) < 0)
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 643, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
  break;
  default:
    ret = -1;
  break;
  }
  break;
  case 40:
    addr_len = (socklen_t)(sizeof((addr)));
  BIO_ADDR_clear(&addr);
  if (getsockname(b->num, (__SOCKADDR_ARG){ .__sockaddr__ = &addr.sa }, &addr_len) < 0) {
    ret = 0;
    break;
  }
  sockopt_len = (sizeof((sockopt_val)));
  switch (addr.sa.sa_family) {
  case 2:
    if ((ret = getsockopt(b->num, IPPROTO_IP, 14, (void *)&sockopt_val, &sockopt_len)) < 0 || sockopt_val < 0) {
      ret = 0;
    } else {
      data->mtu = sockopt_val - dgram_get_mtu_overhead(&addr);
      ret = data->mtu;
    }
  break;
  case 10:
    if ((ret = getsockopt(b->num, IPPROTO_IPV6, 24, (void *)&sockopt_val, &sockopt_len)) < 0 || sockopt_val < 0) {
      ret = 0;
    } else {
      data->mtu = sockopt_val - dgram_get_mtu_overhead(&addr);
      ret = data->mtu;
    }
  break;
  default:
    ret = 0;
  break;
  }
  break;
  case 47:
    ret = -dgram_get_mtu_overhead(&data->peer);
  switch (BIO_ADDR_family(&data->peer)) {
  case 2:
    ret += 576;
  break;
  case 10:
    {
      struct in6_addr tmp_addr;
      if (BIO_ADDR_rawaddress(&data->peer, &tmp_addr, ((void *)0)) && (__c_stmt_expr({ const struct in6_addr * __a = (const struct in6_addr *)(&tmp_addr); __a->__in6_u.__u6_addr32[0] == 0 && __a->__in6_u.__u6_addr32[1] == 0 && __a->__in6_u.__u6_addr32[2] == __bswap_32(65535); })))
        ret += 576;
      else
        ret += 1280;
    }
  break;
  default:
    ret += 576;
  break;
  }
  break;
  case 41:
    return data->mtu;
  case 42:
    data->mtu = num;
  ret = num;
  break;
  case 32:
    if (ptr != ((void *)0)) {
      data->connected = 1;
      BIO_ADDR_make(&data->peer, BIO_ADDR_sockaddr((BIO_ADDR *)ptr));
    } else {
      data->connected = 0;
      BIO_ADDR_clear(&data->peer);
    }
  break;
  case 46:
    ret = BIO_ADDR_sockaddr_size(&data->peer);
  if (num == 0 || num > ret)
    num = ret;
  memcpy(ptr, &data->peer, (ret = num));
  break;
  case 44:
    BIO_ADDR_make(&data->peer, BIO_ADDR_sockaddr((BIO_ADDR *)ptr));
  break;
  case 93:
    {
      BIO_ADDR xaddr = { .sa = { 0 } };
      BIO_ADDR * p = &data->peer;
      socklen_t xaddr_len = (sizeof((xaddr)));
      if (BIO_ADDR_family(p) == 0) {
        if (getpeername(b->num, (__SOCKADDR_ARG){ .__sockaddr__ = (void *)&xaddr.sa }, &xaddr_len) == 0 && BIO_ADDR_family(&xaddr) != 0) {
          p = &xaddr;
        } else {
          ret = 0;
          break;
        }
      }
      ret = BIO_ADDR_sockaddr_size(p);
      if (num == 0 || num > ret)
        num = ret;
      memcpy(ptr, p, (ret = num));
    }
  break;
  case 102:
    if (!BIO_socket_nbio(b->num, num != 0))
      ret = 0;
  break;
  case 45:
    data->next_timeout = ossl_time_from_timeval(*(struct timeval *)ptr);
  break;
  case 33:
    if ((ret = setsockopt(b->num, 1, 20, ptr, (sizeof(struct timeval)))) < 0)
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 790, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
  break;
  case 34:
    {
      socklen_t sz = (sizeof(struct timeval));
      if ((ret = getsockopt(b->num, 1, 20, ptr, &sz)) < 0) {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 817, __func__), ERR_set_error)(2, (*__errno_location()), "calling getsockopt()");
      } else
        if (!__builtin_expect(!!(((size_t)sz == (sizeof(struct timeval))) != 0), 1)) {
          (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 820, __func__), ERR_set_error)(32, (259 | ((1 << 18L) | (2 << 18L))), "Unexpected getsockopt(SO_RCVTIMEO) return size");
          ret = -1;
        } else {
          ret = (int)sz;
        }
    }
  break;
  case 35:
    if ((ret = setsockopt(b->num, 1, 21, ptr, (sizeof(struct timeval)))) < 0)
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 846, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
  break;
  case 36:
    {
      socklen_t sz = (sizeof(struct timeval));
      if ((ret = getsockopt(b->num, 1, 21, ptr, &sz)) < 0) {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 873, __func__), ERR_set_error)(2, (*__errno_location()), "calling getsockopt()");
      } else
        if (!__builtin_expect(!!(((size_t)sz == (sizeof(struct timeval))) != 0), 1)) {
          (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 876, __func__), ERR_set_error)(32, (259 | ((1 << 18L) | (2 << 18L))), "Unexpected getsockopt(SO_SNDTIMEO) return size");
          ret = -1;
        } else {
          ret = (int)sz;
        }
    }
  break;
  case 38:
  case 37:
    d_errno = (data->_errno == 11);
  if (d_errno) {
    ret = 1;
    data->_errno = 0;
  } else
    ret = 0;
  break;
  case 43:
    if (data->_errno == 90) {
      ret = 1;
      data->_errno = 0;
    } else
      ret = 0;
  break;
  case 48:
    switch (data->peer.sa.sa_family) {
    case 2:
      sockopt_val = num ? 3 : 0;
    if ((ret = setsockopt(b->num, IPPROTO_IP, 10, &sockopt_val, (sizeof((sockopt_val))))) < 0)
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 923, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
    break;
    case 10:
      sockopt_val = num ? 1 : 0;
    if ((ret = setsockopt(b->num, IPPROTO_IPV6, 62, (const void *)&sockopt_val, (sizeof((sockopt_val))))) < 0)
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 945, __func__), ERR_set_error)(2, (*__errno_location()), "calling setsockopt()");
    break;
    default:
      ret = -1;
    break;
    }
  break;
  case 49:
    ret = dgram_get_mtu_overhead(&data->peer);
  break;
  case 50:
  case 71:
    data->peekmode = (unsigned int)num;
  break;
  case 82:
    ret = 1;
  break;
  case 84:
    num = num > 0;
  if (num != data->local_addr_enabled) {
    if (enable_local_addr(b, num) < 1) {
      ret = 0;
      break;
    }
    data->local_addr_enabled = (char)num;
  }
  break;
  case 83:
    *(int *)ptr = data->local_addr_enabled;
  break;
  case 85:
    ret = (long)((1U << 1) | (1U << 0) | (1U << 3) | (1U << 2));
  break;
  case 91:
  case 92:
    {
      BIO_POLL_DESCRIPTOR * pd = ptr;
      pd->type = 1;
      pd->value.fd = b->num;
    }
  break;
  default:
    ret = 0;
  break;
  }
  if (ret < 0)
    ret = -1;
  return ret;
}

c_fn static int dgram_puts(BIO * bp, const char * str) {
  int ret;
  size_t n = strlen(str);
  if (n > 2147483647)
    return -1;
  ret = dgram_write(bp, str, (int)n);
  return ret;
}

c_fn static void translate_msg(BIO * b, struct msghdr * mh, struct iovec * iov, unsigned char * control, BIO_MSG * msg) {
  bio_dgram_data * data;
  iov->iov_base = msg->data;
  iov->iov_len = msg->data_len;
  data = (bio_dgram_data *)b->ptr;
  if (data->connected == 0) {
    mh->msg_name = msg->peer != ((void *)0) ? &msg->peer->sa : ((void *)0);
    if (msg->peer != ((void *)0) && dgram_get_sock_family(b) == 2)
      mh->msg_namelen = (sizeof(struct sockaddr_in));
    else
      if (msg->peer != ((void *)0) && dgram_get_sock_family(b) == 10)
        mh->msg_namelen = (sizeof(struct sockaddr_in6));
      else
        mh->msg_namelen = 0;
  } else {
    mh->msg_name = ((void *)0);
    mh->msg_namelen = 0;
  }
  mh->msg_iov = iov;
  mh->msg_iovlen = 1;
  mh->msg_control = msg->local != ((void *)0) ? control : ((void *)0);
  mh->msg_controllen = msg->local != ((void *)0) ? (((((((sizeof(struct in6_pktinfo))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)))) > ((((((((sizeof(struct in_pktinfo))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)))) > (0) ? ((((((sizeof(struct in_pktinfo))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)))) : (0))) ? ((((((sizeof(struct in6_pktinfo))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)))) : ((((((((sizeof(struct in_pktinfo))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)))) > (0) ? ((((((sizeof(struct in_pktinfo))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)))) : (0)))) : 0;
  mh->msg_flags = 0;
}

c_fn static int extract_local(BIO * b, struct msghdr * mh, BIO_ADDR * local) {
  struct cmsghdr * cmsg;
  int af = dgram_get_sock_family(b);
  for (cmsg = ((size_t)(mh)->msg_controllen >= (sizeof(struct cmsghdr)) ? (struct cmsghdr *)(mh)->msg_control : (struct cmsghdr *)0); cmsg != ((void *)0); cmsg = __cmsg_nxthdr(mh, cmsg)) {
    if (af == 2) {
      if (cmsg->cmsg_level != IPPROTO_IP)
        continue;
      if (cmsg->cmsg_type != 8)
        continue;
      local->s_in.sin_addr = ((struct in_pktinfo *)((cmsg)->__cmsg_data))->ipi_addr;
      {
        bio_dgram_data * data = b->ptr;
        local->s_in.sin_family = 2;
        local->s_in.sin_port = data->local_addr.s_in.sin_port;
      }
      return 1;
    } else
      if (af == 10) {
        if (cmsg->cmsg_level != IPPROTO_IPV6)
          continue;
        if (cmsg->cmsg_type != 50)
          continue;
        {
          bio_dgram_data * data = b->ptr;
          local->s_in6.sin6_addr = ((struct in6_pktinfo *)((cmsg)->__cmsg_data))->ipi6_addr;
          local->s_in6.sin6_family = 10;
          local->s_in6.sin6_port = data->local_addr.s_in6.sin6_port;
          local->s_in6.sin6_scope_id = data->local_addr.s_in6.sin6_scope_id;
          local->s_in6.sin6_flowinfo = 0;
        }
        return 1;
      }
  }
  return 0;
}

c_fn static int pack_local(BIO * b, struct msghdr * mh, const BIO_ADDR * local) {
  int af = dgram_get_sock_family(b);
  struct cmsghdr * cmsg;
  bio_dgram_data * data = b->ptr;
  if (af == 2) {
    struct in_pktinfo * info;
    cmsg = (struct cmsghdr *)mh->msg_control;
    cmsg->cmsg_len = (((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((sizeof(struct in_pktinfo))));
    cmsg->cmsg_level = IPPROTO_IP;
    cmsg->cmsg_type = 8;
    info = (struct in_pktinfo *)((cmsg)->__cmsg_data);
    info->ipi_spec_dst = local->s_in.sin_addr;
    info->ipi_addr.s_addr = 0;
    info->ipi_ifindex = 0;
    if (local->s_in.sin_port != 0 && data->local_addr.s_in.sin_port != local->s_in.sin_port) {
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 1215, __func__), ERR_set_error)((32), (150), ((void *)0));
      return 0;
    }
    mh->msg_controllen = (((((sizeof(struct in_pktinfo))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)));
    return 1;
  } else
    if (af == 10) {
      struct in6_pktinfo * info;
      cmsg = (struct cmsghdr *)mh->msg_control;
      cmsg->cmsg_len = (((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((sizeof(struct in6_pktinfo))));
      cmsg->cmsg_level = IPPROTO_IPV6;
      cmsg->cmsg_type = 50;
      info = (struct in6_pktinfo *)((cmsg)->__cmsg_data);
      info->ipi6_addr = local->s_in6.sin6_addr;
      info->ipi6_ifindex = 0;
      if (local->s_in6.sin6_port != 0 && data->local_addr.s_in6.sin6_port != local->s_in6.sin6_port) {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 1285, __func__), ERR_set_error)((32), (150), ((void *)0));
        return 0;
      }
      if (local->s_in6.sin6_scope_id != 0 && data->local_addr.s_in6.sin6_scope_id != local->s_in6.sin6_scope_id) {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 1291, __func__), ERR_set_error)((32), (150), ((void *)0));
        return 0;
      }
      mh->msg_controllen = (((((sizeof(struct in6_pktinfo))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)) + ((((sizeof(struct cmsghdr))) + (sizeof(size_t)) - 1) & (size_t)~((sizeof(size_t)) - 1)));
      return 1;
    }
  return 0;
}

c_fn static int translate_flags(uint64_t flags) {
  return 0;
}

c_fn static int dgram_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * num_processed) {
  int ret;
  int sysflags;
  bio_dgram_data * data = (bio_dgram_data *)b->ptr;
  size_t i;
  struct mmsghdr mh[64];
  struct iovec iov[64];
  unsigned char control[64][40] = { { 0 } };
  int have_local_enabled = data->local_addr_enabled;
  if (num_msg == 0) {
    *num_processed = 0;
    return 1;
  }
  if (num_msg > 9223372036854775807L)
    num_msg = 9223372036854775807L;
  sysflags = translate_flags(flags);
  if (num_msg > 64)
    num_msg = 64;
  for (i = 0; i < num_msg; ++i) {
    translate_msg(b, &mh[i].msg_hdr, &iov[i], control[i], &(*(BIO_MSG *)((char *)(msg) + (i) * (stride))));
    if ((*(BIO_MSG *)((char *)(msg) + (i) * (stride))).local != ((void *)0)) {
      if (!have_local_enabled) {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 1386, __func__), ERR_set_error)((32), (111), ((void *)0));
        *num_processed = 0;
        return 0;
      }
      if (pack_local(b, &mh[i].msg_hdr, (*(BIO_MSG *)((char *)(msg) + (i) * (stride))).local) < 1) {
        (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 1394, __func__), ERR_set_error)((32), (111), ((void *)0));
        *num_processed = 0;
        return 0;
      }
    }
  }
  ret = sendmmsg(b->num, mh, num_msg, sysflags);
  if (ret < 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 1404, __func__), ERR_set_error)((2), ((*__errno_location())), ((void *)0));
    *num_processed = 0;
    return 0;
  }
  for (i = 0; i < (size_t)ret; ++i) {
    (*(BIO_MSG *)((char *)(msg) + (i) * (stride))).data_len = mh[i].msg_len;
    (*(BIO_MSG *)((char *)(msg) + (i) * (stride))).flags = 0;
  }
  *num_processed = (size_t)ret;
  return 1;
}

c_fn static int dgram_recvmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * num_processed) {
  int ret;
  int sysflags;
  bio_dgram_data * data = (bio_dgram_data *)b->ptr;
  size_t i;
  struct mmsghdr mh[64];
  struct iovec iov[64];
  unsigned char control[64][40];
  int have_local_enabled = data->local_addr_enabled;
  if (num_msg == 0) {
    *num_processed = 0;
    return 1;
  }
  if (num_msg > 9223372036854775807L)
    num_msg = 9223372036854775807L;
  sysflags = translate_flags(flags);
  if (num_msg > 64)
    num_msg = 64;
  for (i = 0; i < num_msg; ++i) {
    translate_msg(b, &mh[i].msg_hdr, &iov[i], control[i], &(*(BIO_MSG *)((char *)(msg) + (i) * (stride))));
    if ((*(BIO_MSG *)((char *)(msg) + (i) * (stride))).local != ((void *)0) && !have_local_enabled) {
      (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 1588, __func__), ERR_set_error)((32), (111), ((void *)0));
      *num_processed = 0;
      return 0;
    }
  }
  ret = recvmmsg(b->num, mh, num_msg, sysflags, ((void *)0));
  if (ret < 0) {
    (ERR_new(), ERR_set_debug("crypto/bio/bss_dgram.c", 1597, __func__), ERR_set_error)((2), ((*__errno_location())), ((void *)0));
    *num_processed = 0;
    return 0;
  }
  for (i = 0; i < (size_t)ret; ++i) {
    (*(BIO_MSG *)((char *)(msg) + (i) * (stride))).data_len = mh[i].msg_len;
    (*(BIO_MSG *)((char *)(msg) + (i) * (stride))).flags = 0;
    if ((*(BIO_MSG *)((char *)(msg) + (i) * (stride))).local != ((void *)0))
      if (extract_local(b, &mh[i].msg_hdr, (*(BIO_MSG *)((char *)(msg) + (i) * (stride))).local) < 1)
        BIO_ADDR_clear((*(BIO_MSG *)((char *)(msg) + (i) * (stride))).local);
  }
  *num_processed = (size_t)ret;
  return 1;
}

c_fn static int BIO_dgram_should_retry(int i) {
  int err;
  if ((i == 0) || (i == -1)) {
    err = (*__errno_location());
    return BIO_dgram_non_fatal_error(err);
  }
  return 0;
}

c_fn int BIO_dgram_non_fatal_error(int err) {
  switch (err) {
  case 11:
  case 4:
  case 71:
  case 115:
  case 114:
    return 1;
  default:
    break;
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoBio.BssDgram
