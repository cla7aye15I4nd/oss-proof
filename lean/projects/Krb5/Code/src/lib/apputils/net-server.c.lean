import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibApputils.NetServer

open C99

c_tu_begin sourceTU "src/lib/apputils/net-server.c"


c_typedef unsigned short __u_short;

c_typedef unsigned int __u_int;

c_typedef unsigned long __u_long;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef int __pid_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef char * __caddr_t;

c_typedef unsigned int __socklen_t;

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __u_long u_long;

c_typedef __ssize_t ssize_t;

c_typedef __caddr_t caddr_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_typedef long __fd_mask;

c_typedef struct {
  __fd_mask fds_bits[16];
} fd_set;

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern char * strtok_r(char *restrict, const char *restrict, char **restrict) __attribute__((nothrow, nonnull(2, 3)));"
c_proto extern char * strtok_r(char * __s, const char * __delim, char * * __save_ptr);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_pp "extern size_t strlcpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern size_t strlcpy(char * __dest, const char * __src, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtol\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __asm__(\"__isoc23_strtoul\") __attribute__((nonnull(1), nothrow, nonnull(1)));"

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

c_pp "extern char * getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * getenv(const char * __name);

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __socklen_t socklen_t;

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_pp "extern __pid_t getpid(void) __attribute__((nothrow));"
c_proto extern __pid_t getpid(void);

c_pp "extern int unlink(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int unlink(const char * __name);

c_typedef char k5_os_nothread_mutex;

c_fn static inline int k5_os_nothread_mutex_finish_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_destroy(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_lock(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_unlock(k5_os_nothread_mutex * m) {
  return 0;
}

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

c_proto int k5_os_mutex_lock(k5_os_mutex * m);

c_proto int k5_os_mutex_unlock(k5_os_mutex * m);

c_typedef k5_os_mutex k5_mutex_t;

c_fn static inline int k5_mutex_init(k5_mutex_t * m) {
  return k5_os_mutex_init(m);
}

c_fn static inline int k5_mutex_finish_init(k5_mutex_t * m) {
  return (0);
}

c_fn static inline void k5_mutex_lock(k5_mutex_t * m) {
  int r = k5_os_mutex_lock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_lock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_struct c2lean_cast_1 {
  uint16_t i;
} c_packed;

c_fn static inline void store_16_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (__bswap_16(val)));
}

c_struct c2lean_cast_2 {
  uint32_t i;
} c_packed;

c_fn static inline void store_32_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (__bswap_32(val)));
}

c_struct c2lean_cast_3 {
  uint64_t i;
} c_packed;

c_fn static inline void store_64_be(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (__bswap_64(val)));
}

c_fn static inline unsigned short load_16_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_16((((const struct c2lean_cast_1 *)(p))->i));
}

c_fn static inline unsigned int load_32_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_32((((const struct c2lean_cast_2 *)(p))->i));
}

c_fn static inline uint64_t load_64_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_64((((const struct c2lean_cast_3 *)(p))->i));
}

c_fn static inline void store_16_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (val));
}

c_fn static inline void store_32_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (val));
}

c_fn static inline void store_64_le(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (val));
}

c_fn static inline unsigned short load_16_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_1 *)(p))->i);
}

c_fn static inline unsigned int load_32_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_2 *)(p))->i);
}

c_fn static inline uint64_t load_64_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_3 *)(p))->i);
}

c_fn static inline void store_16_n(unsigned int val, void * vp) {
  uint16_t n = val;
  memcpy(vp, &n, 2);
}

c_fn static inline void store_32_n(unsigned int val, void * vp) {
  uint32_t n = val;
  memcpy(vp, &n, 4);
}

c_fn static inline void store_64_n(uint64_t val, void * vp) {
  uint64_t n = val;
  memcpy(vp, &n, 8);
}

c_fn static inline unsigned short load_16_n(const void * p) {
  uint16_t n;
  memcpy(&n, p, 2);
  return n;
}

c_fn static inline unsigned int load_32_n(const void * p) {
  uint32_t n;
  memcpy(&n, p, 4);
  return n;
}

c_fn static inline uint64_t load_64_n(const void * p) {
  uint64_t n;
  memcpy(&n, p, 8);
  return n;
}

c_fn static inline uint64_t k5_htonll(uint64_t val) {
  return __bswap_64(val);
}

c_fn static inline uint64_t k5_ntohll(uint64_t val) {
  return k5_htonll(val);
}

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef unsigned int krb5_boolean;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_flags;

c_typedef krb5_int32 krb5_timestamp;

c_typedef krb5_int32 krb5_deltat;

c_typedef krb5_int32 krb5_error_code;

c_typedef krb5_error_code krb5_magic;

c_struct _krb5_data {
  krb5_magic magic;
  unsigned int length;
  char * data;
};

c_typedef struct _krb5_data krb5_data;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_typedef krb5_int32 krb5_prompt_type;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef long errcode_t;

c_proto extern void com_err(const char * arg0, errcode_t arg1, const char * arg2, ...);

c_proto extern const char * error_message(errcode_t arg0);

c_typedef struct _profile_t * profile_t;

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

c_struct linger {
  int l_onoff;
  int l_linger;
};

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

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

c_pp "extern int bind(int, __CONST_SOCKADDR_ARG, socklen_t) __attribute__((nothrow));"
c_proto extern int bind(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_pp "extern int getsockname(int, __SOCKADDR_ARG, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockname(int __fd, __SOCKADDR_ARG __addr, socklen_t * __len);

c_proto extern int connect(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_pp "extern int getpeername(int, __SOCKADDR_ARG, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getpeername(int __fd, __SOCKADDR_ARG __addr, socklen_t * __len);

c_proto extern ssize_t sendmsg(int __fd, const struct msghdr * __message, int __flags);

c_pp "extern int getsockopt(int, int, int, void *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockopt(int __fd, int __level, int __optname, void * __optval, socklen_t * __optlen);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

c_pp "extern int listen(int, int) __attribute__((nothrow));"
c_proto extern int listen(int __fd, int __n);

c_proto extern int accept(int __fd, __SOCKADDR_ARG __addr, socklen_t * __addr_len);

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

c_typedef struct iovec sg_buf;

c_fn static inline int socket_connect(int fd, const struct sockaddr * addr, socklen_t addrlen) {
  int st;
  st = connect(fd, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = addr }, addrlen);
  if (st == -1)
    return st;
  return st;
}

c_fn static inline ssize_t socket_sendmsg(int fd, sg_buf * iov, int iovcnt) {
  struct msghdr msg;
  int flags = 0;
  flags |= MSG_NOSIGNAL;
  memset(&msg, 0, (sizeof((msg))));
  msg.msg_iov = iov;
  msg.msg_iovlen = iovcnt;
  return sendmsg(fd, &msg, flags);
}

c_fn static inline const struct sockaddr_in * sa2sin(const struct sockaddr * sa) {
  return (const struct sockaddr_in *)(void *)sa;
}

c_fn static inline const struct sockaddr_in6 * sa2sin6(const struct sockaddr * sa) {
  return (const struct sockaddr_in6 *)(void *)sa;
}

c_fn static inline struct sockaddr * ss2sa(struct sockaddr_storage * ss) {
  return (struct sockaddr *)ss;
}

c_fn static inline struct sockaddr_in * ss2sin(struct sockaddr_storage * ss) {
  return (struct sockaddr_in *)ss;
}

c_fn static inline struct sockaddr_in6 * ss2sin6(struct sockaddr_storage * ss) {
  return (struct sockaddr_in6 *)ss;
}

c_fn static inline const struct sockaddr_un * sa2sun(const struct sockaddr * sa) {
  return (const struct sockaddr_un *)(void *)sa;
}

c_fn static inline struct sockaddr_un * ss2sun(struct sockaddr_storage * ss) {
  return (struct sockaddr_un *)ss;
}

c_fn static inline void sa_setport(struct sockaddr * sa, uint16_t port) {
  if (sa->sa_family == 2)
    ((struct sockaddr_in *)sa2sin(sa))->sin_port = __bswap_16(port);
  else
    if (sa->sa_family == 10)
      ((struct sockaddr_in6 *)sa2sin6(sa))->sin6_port = __bswap_16(port);
}

c_fn static inline uint16_t sa_getport(const struct sockaddr * sa) {
  if (sa->sa_family == 2)
    return __bswap_16(sa2sin(sa)->sin_port);
  else
    if (sa->sa_family == 10)
      return __bswap_16(sa2sin6(sa)->sin6_port);
    else
      return 0;
}

c_fn static inline int sa_is_inet(const struct sockaddr * sa) {
  return sa->sa_family == 2 || sa->sa_family == 10;
}

c_fn static inline int sa_is_wildcard(const struct sockaddr * sa) {
  if (sa->sa_family == 10)
    return (__c_stmt_expr({ const struct in6_addr * __a = (const struct in6_addr *)(&sa2sin6(sa)->sin6_addr); __a->__in6_u.__u6_addr32[0] == 0 && __a->__in6_u.__u6_addr32[1] == 0 && __a->__in6_u.__u6_addr32[2] == 0 && __a->__in6_u.__u6_addr32[3] == 0; }));
  else
    if (sa->sa_family == 2)
      return sa2sin(sa)->sin_addr.s_addr == ((in_addr_t)0);
  return 0;
}

c_fn static inline socklen_t sa_socklen(const struct sockaddr * sa) {
  if (sa->sa_family == 10)
    return (sizeof(struct sockaddr_in6));
  else
    if (sa->sa_family == 2)
      return (sizeof(struct sockaddr_in));
    else
      if (sa->sa_family == 1)
        return (sizeof(struct sockaddr_un));
      else
        abort();
}

c_fn static inline _Bool sa_equal(const struct sockaddr * a, const struct sockaddr * b) {
  if (a == ((void *)0) || b == ((void *)0) || a->sa_family != b->sa_family)
    return 0;
  if (a->sa_family == 2) {
    const struct sockaddr_in * x = sa2sin(a);
    const struct sockaddr_in * y = sa2sin(b);
    if (x->sin_port != y->sin_port)
      return 0;
    return memcmp(&x->sin_addr, &y->sin_addr, (sizeof((x->sin_addr)))) == 0;
  } else
    if (a->sa_family == 10) {
      const struct sockaddr_in6 * x = sa2sin6(a);
      const struct sockaddr_in6 * y = sa2sin6(b);
      if (x->sin6_port != y->sin6_port)
        return 0;
      return memcmp(&x->sin6_addr, &y->sin6_addr, (sizeof((x->sin6_addr)))) == 0;
    } else
      if (a->sa_family == 1) {
        const struct sockaddr_un * x = sa2sun(a);
        const struct sockaddr_un * y = sa2sun(b);
        return strcmp(x->sun_path, y->sun_path) == 0;
      }
  return 0;
}

c_struct errinfo {
  long code;
  char * msg;
};

c_enum k5buftype { K5BUF_ERROR, K5BUF_FIXED, K5BUF_DYNAMIC, K5BUF_DYNAMIC_ZAP };

c_struct k5buf {
  enum k5buftype buftype;
  void * data;
  size_t space;
  size_t len;
};

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_fn static inline void k5_buf_add_byte(struct k5buf * buf, uint8_t val) {
  k5_buf_add_len(buf, &val, 1);
}

c_fn static inline void k5_buf_add_uint16_be(struct k5buf * buf, uint16_t val) {
  void * p = k5_buf_get_space(buf, 2);
  if (p != ((void *)0))
    store_16_be(val, p);
}

c_fn static inline void k5_buf_add_uint16_le(struct k5buf * buf, uint16_t val) {
  void * p = k5_buf_get_space(buf, 2);
  if (p != ((void *)0))
    store_16_le(val, p);
}

c_fn static inline void k5_buf_add_uint32_be(struct k5buf * buf, uint32_t val) {
  void * p = k5_buf_get_space(buf, 4);
  if (p != ((void *)0))
    store_32_be(val, p);
}

c_fn static inline void k5_buf_add_uint32_le(struct k5buf * buf, uint32_t val) {
  void * p = k5_buf_get_space(buf, 4);
  if (p != ((void *)0))
    store_32_le(val, p);
}

c_fn static inline void k5_buf_add_uint64_be(struct k5buf * buf, uint64_t val) {
  void * p = k5_buf_get_space(buf, 8);
  if (p != ((void *)0))
    store_64_be(val, p);
}

c_fn static inline void k5_buf_add_uint64_le(struct k5buf * buf, uint64_t val) {
  void * p = k5_buf_get_space(buf, 8);
  if (p != ((void *)0))
    store_64_le(val, p);
}

c_fn static inline void zapfree(void * ptr, size_t len) {
  if (ptr != ((void *)0)) {
    explicit_bzero(ptr, len);
    free(ptr);
  }
}

c_fn static inline void zapfreestr(void * str) {
  if (str != ((void *)0)) {
    explicit_bzero(str, strlen((char *)str));
    free(str);
  }
}

c_fn static inline void zapfreedata(krb5_data * data) {
  if (data != ((void *)0)) {
    zapfree(data->data, data->length);
    free(data);
  }
}

c_struct _krb5_os_context {
  krb5_magic magic;
  krb5_int32 time_offset;
  krb5_int32 usec_offset;
  krb5_int32 os_flags;
  char * default_ccname;
};

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_fwd struct plugin_mapping;

c_struct plugin_interface {
  struct plugin_mapping * * modules;
  krb5_boolean configured;
};

c_enum dns_canonhost { CANONHOST_FALSE = 0, CANONHOST_TRUE = 1, CANONHOST_FALLBACK = 2 };

c_fwd struct _kdb5_dal_handle;

c_typedef struct _kdb5_dal_handle kdb5_dal_handle;

c_fwd struct _kdb_log_context;

c_fwd struct krb5_preauth_context_st;

c_typedef struct krb5_preauth_context_st * krb5_preauth_context;

c_fwd struct ccselect_module_handle;

c_fwd struct localauth_module_handle;

c_fwd struct hostrealm_module_handle;

c_fwd struct k5_tls_vtable_st;

c_struct _krb5_context {
  krb5_magic magic;
  krb5_enctype * tgs_etypes;
  struct _krb5_os_context os_context;
  char * default_realm;
  profile_t profile;
  kdb5_dal_handle * dal_handle;
  krb5_deltat clockskew;
  krb5_deltat req_timeout;
  krb5_flags kdc_default_options;
  krb5_flags library_options;
  krb5_boolean profile_secure;
  int fcc_default_format;
  krb5_prompt_type * prompt_types;
  int udp_pref_limit;
  krb5_boolean use_conf_ktypes;
  struct plugin_dir_handle libkrb5_plugins;
  krb5_preauth_context preauth_context;
  struct ccselect_module_handle * * ccselect_handles;
  struct localauth_module_handle * * localauth_handles;
  struct hostrealm_module_handle * * hostrealm_handles;
  struct k5_tls_vtable_st * tls;
  struct errinfo err;
  char * err_fmt;
  struct _kdb_log_context * kdblog_context;
  krb5_boolean allow_weak_crypto;
  krb5_boolean allow_des3;
  krb5_boolean allow_rc4;
  krb5_boolean ignore_acceptor_hostname;
  krb5_boolean enforce_ok_as_delegate;
  enum dns_canonhost dns_canonicalize_hostname;
  krb5_trace_callback trace_callback;
  void * trace_callback_data;
  krb5_pre_send_fn kdc_send_hook;
  void * kdc_send_hook_data;
  krb5_post_recv_fn kdc_recv_hook;
  void * kdc_recv_hook_data;
  struct plugin_interface plugins[13];
  char * plugin_base_dir;
};

c_proto krb5_error_code k5_parse_host_string(const char * address, int default_port, char * * host_out, int * port_out);

c_fn static inline int data_eq(krb5_data d1, krb5_data d2) {
  return (d1.length == d2.length && (d1.length == 0 || !memcmp(d1.data, d2.data, d1.length)));
}

c_fn static inline int data_eq_string(krb5_data d, const char * s) {
  return (d.length == strlen(s) && (d.length == 0 || !memcmp(d.data, s, d.length)));
}

c_fn static inline krb5_data make_data(void * data, unsigned int len) {
  krb5_data d;
  d.magic = (-1760647422L);
  d.data = (char *)data;
  d.length = len;
  return d;
}

c_fn static inline krb5_data empty_data(void) {
  return make_data(((void *)0), 0);
}

c_fn static inline krb5_data string2data(char * str) {
  return make_data(str, strlen(str));
}

c_fn static inline krb5_error_code alloc_data(krb5_data * data, unsigned int len) {
  char * ptr = (char *)calloc((len > 0) ? len : 1, 1);
  if (ptr == ((void *)0))
    return 12;
  data->magic = (-1760647422L);
  data->data = ptr;
  data->length = len;
  return 0;
}

c_fn static inline int authdata_eq(krb5_authdata a1, krb5_authdata a2) {
  return (a1.ad_type == a2.ad_type && a1.length == a2.length && (a1.length == 0 || !memcmp(a1.contents, a2.contents, a1.length)));
}

c_fn static inline void * k5calloc(size_t nmemb, size_t size, krb5_error_code * code) {
  void * ptr;
  ptr = calloc(nmemb ? nmemb : 1, size ? size : 1);
  *code = (ptr == ((void *)0)) ? 12 : 0;
  return ptr;
}

c_fn static inline void * k5alloc(size_t size, krb5_error_code * code) {
  return k5calloc(1, size, code);
}

c_fn static inline void * k5memdup(const void * in, size_t len, krb5_error_code * code) {
  void * ptr = k5alloc(len, code);
  if (ptr != ((void *)0) && len > 0)
    memcpy(ptr, in, len);
  return ptr;
}

c_fn static inline void * k5memdup0(const void * in, size_t len, krb5_error_code * code) {
  void * ptr = k5alloc(len + 1, code);
  if (ptr != ((void *)0) && len > 0)
    memcpy(ptr, in, len);
  return ptr;
}

c_fn static inline void k5memcpy(void * dest, const void * src, size_t len) {
  if (len > 0)
    memcpy(dest, src, len);
}

c_fn static inline void k5memmove(void * dest, const void * src, size_t len) {
  if (len > 0)
    memmove(dest, src, len);
}

c_fn static inline time_t ts2tt(krb5_timestamp timestamp) {
  return (time_t)(uint32_t)timestamp;
}

c_fn static inline krb5_deltat ts_delta(krb5_timestamp a, krb5_timestamp b) {
  return (krb5_deltat)((uint32_t)a - (uint32_t)b);
}

c_fn static inline uint32_t ts_interval(krb5_timestamp start, krb5_timestamp end) {
  if ((uint32_t)start > (uint32_t)end)
    return 0;
  return (uint32_t)end - (uint32_t)start;
}

c_fn static inline krb5_timestamp ts_incr(krb5_timestamp ts, krb5_deltat delta) {
  return (krb5_timestamp)((uint32_t)ts + (uint32_t)delta);
}

c_fn static inline krb5_boolean ts_after(krb5_timestamp a, krb5_timestamp b) {
  return (uint32_t)a > (uint32_t)b;
}

c_fn static inline krb5_boolean ts_within(krb5_timestamp a, krb5_timestamp b, krb5_deltat d) {
  return !ts_after(a, ts_incr(b, d)) && !ts_after(b, ts_incr(a, d));
}

c_proto void k5_print_addr(const struct sockaddr * sa, char * buf, size_t len);

c_proto void k5_print_addr_port(const struct sockaddr * sa, char * buf, size_t len);

c_proto int krb5_klog_syslog(int arg0, const char * arg1, ...);

c_proto void krb5_klog_reopen(krb5_context arg0);

c_pp "extern int ioctl(int, unsigned long, ...) __attribute__((nothrow));"
c_proto extern int ioctl(int __fd, unsigned long __request, ...);

c_typedef uint32_t rpcprog_t;

c_typedef uint32_t rpcvers_t;

c_typedef uint32_t rpcproc_t;

c_typedef int32_t rpc_inline_t;

c_typedef int bool_t;

c_typedef int enum_t;

c_enum xdr_op { XDR_ENCODE = 0, XDR_DECODE = 1, XDR_FREE = 2 };

c_fwd struct xdr_ops;

c_fwd struct XDR;

c_struct xdr_ops {
  bool_t (*x_getlong)(struct XDR *, long *);
  bool_t (*x_putlong)(struct XDR *, long *);
  bool_t (*x_getbytes)(struct XDR *, caddr_t, u_int);
  bool_t (*x_putbytes)(struct XDR *, caddr_t, u_int);
  u_int (*x_getpostn)(struct XDR *);
  bool_t (*x_setpostn)(struct XDR *, u_int);
  rpc_inline_t * (*x_inline)(struct XDR *, int);
  void (*x_destroy)(struct XDR *);
};

c_struct XDR {
  enum xdr_op x_op;
  struct xdr_ops * x_ops;
  caddr_t x_public;
  void * x_private;
  caddr_t x_base;
  int x_handy;
};

c_typedef struct XDR XDR;

c_typedef bool_t (*xdrproc_t)(XDR *, void *);

c_enum auth_stat {
  AUTH_OK = 0,
  AUTH_BADCRED = 1,
  AUTH_REJECTEDCRED = 2,
  AUTH_BADVERF = 3,
  AUTH_REJECTEDVERF = 4,
  AUTH_TOOWEAK = 5,
  AUTH_INVALIDRESP = 6,
  AUTH_FAILED = 7,
  RPCSEC_GSS_CREDPROBLEM = 13,
  RPCSEC_GSS_CTXPROBLEM = 14
};

c_struct opaque_auth {
  enum_t oa_flavor;
  caddr_t oa_base;
  u_int oa_length;
};

c_fwd struct rpc_msg;

c_enum msg_type { CALL = 0, REPLY = 1 };

c_enum reply_stat { MSG_ACCEPTED = 0, MSG_DENIED = 1 };

c_enum accept_stat {
  SUCCESS = 0,
  PROG_UNAVAIL = 1,
  PROG_MISMATCH = 2,
  PROC_UNAVAIL = 3,
  GARBAGE_ARGS = 4,
  SYSTEM_ERR = 5
};

c_enum reject_stat { RPC_MISMATCH = 0, AUTH_ERROR = 1 };

c_struct accepted_reply {
  struct opaque_auth ar_verf;
  enum accept_stat ar_stat;
  union {
    struct {
      rpcvers_t low;
      rpcvers_t high;
    } AR_versions;
    struct {
      caddr_t where;
      xdrproc_t proc;
    } AR_results;
  } ru;
};

c_struct rejected_reply {
  enum reject_stat rj_stat;
  union {
    struct {
      rpcvers_t low;
      rpcvers_t high;
    } RJ_versions;
    enum auth_stat RJ_why;
  } ru;
};

c_struct reply_body {
  enum reply_stat rp_stat;
  union {
    struct accepted_reply RP_ar;
    struct rejected_reply RP_dr;
  } ru;
};

c_struct call_body {
  rpcvers_t cb_rpcvers;
  rpcprog_t cb_prog;
  rpcvers_t cb_vers;
  rpcproc_t cb_proc;
  struct opaque_auth cb_cred;
  struct opaque_auth cb_verf;
};

c_struct rpc_msg {
  uint32_t rm_xid;
  enum msg_type rm_direction;
  union {
    struct call_body RM_cmb;
    struct reply_body RM_rmb;
  } ru;
};

c_fwd struct svc_req;

c_fwd struct svc_auth_ops;

c_fwd struct SVCAUTH;

c_struct svc_auth_ops {
  int (*svc_ah_wrap)(struct SVCAUTH *, XDR *, xdrproc_t, caddr_t);
  int (*svc_ah_unwrap)(struct SVCAUTH *, XDR *, xdrproc_t, caddr_t);
  int (*svc_ah_destroy)(struct SVCAUTH *);
};

c_struct SVCAUTH {
  struct svc_auth_ops * svc_ah_ops;
  void * svc_ah_private;
};

c_typedef struct SVCAUTH SVCAUTH;

c_enum xprt_stat { XPRT_DIED, XPRT_MOREREQS, XPRT_IDLE };

c_fwd struct xp_ops;

c_fwd struct SVCXPRT;

c_struct xp_ops {
  bool_t (*xp_recv)(struct SVCXPRT *, struct rpc_msg *);
  enum xprt_stat (*xp_stat)(struct SVCXPRT *);
  bool_t (*xp_getargs)(struct SVCXPRT *, xdrproc_t, void *);
  bool_t (*xp_reply)(struct SVCXPRT *, struct rpc_msg *);
  bool_t (*xp_freeargs)(struct SVCXPRT *, xdrproc_t, void *);
  void (*xp_destroy)(struct SVCXPRT *);
};

c_struct SVCXPRT {
  int xp_sock;
  u_short xp_port;
  struct xp_ops * xp_ops;
  int xp_addrlen;
  struct sockaddr_in xp_raddr;
  struct opaque_auth xp_verf;
  SVCAUTH * xp_auth;
  void * xp_p1;
  void * xp_p2;
  int xp_laddrlen;
  struct sockaddr_in xp_laddr;
};

c_typedef struct SVCXPRT SVCXPRT;

c_struct svc_req {
  rpcprog_t rq_prog;
  rpcvers_t rq_vers;
  rpcproc_t rq_proc;
  struct opaque_auth rq_cred;
  void * rq_clntcred;
  void * rq_svccred;
  void * rq_clntname;
  SVCXPRT * rq_xprt;
};

c_proto extern bool_t gssrpc_svc_register(SVCXPRT * arg0, rpcprog_t arg1, rpcvers_t arg2, void (*arg3)(struct svc_req *, SVCXPRT *), int arg4);

c_global extern fd_set gssrpc_svc_fdset;

c_proto extern void gssrpc_svc_getreqset(fd_set * arg0);

c_proto extern SVCXPRT * gssrpc_svctcp_create(int arg0, u_int arg1, u_int arg2);

c_proto extern int krb5int_getaddrinfo(const char * node, const char * service, const struct addrinfo * hints, struct addrinfo * * aip);

c_proto extern void krb5int_freeaddrinfo(struct addrinfo * ai);

c_proto extern const char * krb5int_gai_strerror(int err);

c_fwd struct verto_ctx;

c_typedef struct verto_ctx verto_ctx;

c_fwd struct verto_ev;

c_typedef struct verto_ev verto_ev;

c_typedef enum { VERTO_EV_TYPE_NONE = 0, VERTO_EV_TYPE_IO = 1, VERTO_EV_TYPE_TIMEOUT = 1 << 1, VERTO_EV_TYPE_IDLE = 1 << 2, VERTO_EV_TYPE_SIGNAL = 1 << 3, VERTO_EV_TYPE_CHILD = 1 << 4 } verto_ev_type;

c_typedef enum { VERTO_EV_FLAG_NONE = 0, VERTO_EV_FLAG_PERSIST = 1, VERTO_EV_FLAG_PRIORITY_LOW = 1 << 1, VERTO_EV_FLAG_PRIORITY_MEDIUM = 1 << 2, VERTO_EV_FLAG_PRIORITY_HIGH = 1 << 3, VERTO_EV_FLAG_IO_READ = 1 << 4, VERTO_EV_FLAG_IO_WRITE = 1 << 5, VERTO_EV_FLAG_IO_ERROR = 1 << 7, VERTO_EV_FLAG_IO_CLOSE_FD = 1 << 8, VERTO_EV_FLAG_REINITIABLE = 1 << 6, _VERTO_EV_FLAG_MUTABLE_MASK = 62, _VERTO_EV_FLAG_MAX = 256 } verto_ev_flag;

c_typedef_fn void verto_callback(verto_ctx *, verto_ev *);

c_proto verto_ctx * verto_default(const char * impl, verto_ev_type reqtypes);

c_proto void verto_free(verto_ctx * ctx);

c_proto void verto_break(verto_ctx * ctx);

c_proto verto_ev * verto_add_io(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, int fd);

c_proto verto_ev * verto_add_signal(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, int signal);

c_proto void verto_set_private(verto_ev * ev, void * priv, verto_callback * free);

c_proto void * verto_get_private(const verto_ev * ev);

c_proto int verto_get_fd(const verto_ev * ev);

c_proto void verto_del(verto_ev * ev);

c_proto verto_ctx * loop_init(verto_ev_type types);

c_proto krb5_error_code loop_add_udp_address(int default_port, const char * addresses);

c_proto krb5_error_code loop_add_tcp_address(int default_port, const char * addresses);

c_proto krb5_error_code loop_add_rpc_service(int default_port, const char * addresses, u_long prognum, u_long versnum, void (*dispatchfn)(struct svc_req *, SVCXPRT *));

c_proto krb5_error_code loop_add_unix_socket(const char * socket_paths);

c_proto krb5_error_code loop_setup_network(verto_ctx * ctx, void * handle, const char * progname, int tcp_listen_backlog);

c_proto krb5_error_code loop_setup_signals(verto_ctx * ctx, void * handle, void (*reset)(void *));

c_proto void loop_free(verto_ctx * ctx);

c_typedef void (*loop_respond_fn)(void *, krb5_error_code, krb5_data *);

c_proto void dispatch(void * handle, const struct sockaddr * local_addr, const struct sockaddr * remote_addr, krb5_data * request, int is_tcp, verto_ctx * vctx, loop_respond_fn respond, void * arg);

c_proto krb5_error_code make_toolong_error(void * handle, krb5_data * * arg1);

c_proto krb5_context get_context(void * handle);

c_union aux_addressing_info {
  int ipv6_ifindex;
};

c_typedef union aux_addressing_info aux_addressing_info;

c_proto krb5_error_code set_pktinfo(int sock, int family);

c_proto krb5_error_code recv_from_to(int sock, void * buf, size_t len, int flags, struct sockaddr_storage * from, struct sockaddr_storage * to, aux_addressing_info * auxaddr);

c_proto krb5_error_code send_to_from(int sock, void * buf, size_t len, int flags, const struct sockaddr * to, const struct sockaddr * from, aux_addressing_info * auxaddr);

c_struct sockact_fd {
  struct sockaddr_storage addr;
  int type;
};

c_struct sockact_list {
  size_t nsockets;
  struct sockact_fd * fds;
};

c_global const int SOCKACT_START = 3;

c_global static int stream_data_counter;

c_global static int max_stream_data_connections = 45;

c_fn static int setreuseaddr(int sock, int value) {
  int st;
  st = setsockopt(sock, 1, 2, &value, (sizeof((value))));
  if (st)
    return st;
  return 0;
}

c_fn static int setv6only(int sock, int value) {
  return setsockopt(sock, IPPROTO_IPV6, 26, &value, (sizeof((value))));
}

c_enum conn_type {
  CONN_UDP,
  CONN_TCP_LISTENER,
  CONN_TCP,
  CONN_RPC_LISTENER,
  CONN_RPC,
  CONN_UNIXSOCK_LISTENER,
  CONN_UNIXSOCK
};

c_global static const char *const conn_type_names[7] = { "UDP", "TCP listener", "TCP", "RPC listener", "RPC", "UNIX domain socket listener", "UNIX domain socket" };

c_enum bind_type { UDP, TCP, RPC, UNX };

c_global static const char *const bind_type_names[4] = { "UDP", "TCP", "RPC", "UNIXSOCK" };

c_struct connection {
  void * handle;
  const char * prog;
  enum conn_type type;
  struct sockaddr_storage addr_s;
  socklen_t addrlen;
  char addrbuf[128];
  size_t bufsiz;
  size_t offset;
  char * buffer;
  size_t msglen;
  krb5_data * response;
  unsigned char lenbuf[4];
  sg_buf sgbuf[2];
  sg_buf * sgp;
  int sgnum;
  time_t start_time;
  SVCXPRT * transp;
  int rpc_force_close;
};

c_struct rpc_svc_data {
  u_long prognum;
  u_long versnum;
  void (*dispatch)(struct svc_req *, SVCXPRT *);
};

c_struct bind_address {
  char * address;
  u_short port;
  enum bind_type type;
  struct rpc_svc_data rpc_svc_data;
};

c_struct c2lean_anon_1 {
  verto_ev * * data;
  size_t n;
  size_t max;
};

c_global static struct c2lean_anon_1 events;

c_struct c2lean_anon_2 {
  struct bind_address * data;
  size_t n;
  size_t max;
};

c_global static struct c2lean_anon_2 bind_addresses;

c_fn verto_ctx * loop_init(verto_ev_type types) {
  types |= VERTO_EV_TYPE_IO;
  types |= VERTO_EV_TYPE_SIGNAL;
  types |= VERTO_EV_TYPE_TIMEOUT;
  return verto_default(((void *)0), types);
}

c_fn static void do_break(verto_ctx * ctx, verto_ev * ev) {
  krb5_klog_syslog(7, dcgettext("mit-krb5", "Got signal to request exit", 5));
  verto_break(ctx);
}

c_struct sighup_context {
  void * handle;
  void (*reset)(void *);
};

c_fn static void do_reset(verto_ctx * ctx, verto_ev * ev) {
  struct sighup_context * sc = (struct sighup_context *)verto_get_private(ev);
  krb5_klog_syslog(7, dcgettext("mit-krb5", "Got signal to reset", 5));
  krb5_klog_reopen(get_context(sc->handle));
  if (sc->reset)
    sc->reset(sc->handle);
}

c_fn static void free_sighup_context(verto_ctx * ctx, verto_ev * ev) {
  free(verto_get_private(ev));
}

c_fn krb5_error_code loop_setup_signals(verto_ctx * ctx, void * handle, void (*reset)(void *)) {
  struct sighup_context * sc;
  verto_ev * ev;
  if (!verto_add_signal(ctx, VERTO_EV_FLAG_PERSIST, do_break, 2) || !verto_add_signal(ctx, VERTO_EV_FLAG_PERSIST, do_break, 15) || !verto_add_signal(ctx, VERTO_EV_FLAG_PERSIST, do_break, 3) || !verto_add_signal(ctx, VERTO_EV_FLAG_PERSIST, ((verto_callback *)1), 13))
    return 12;
  ev = verto_add_signal(ctx, VERTO_EV_FLAG_PERSIST, do_reset, 1);
  if (!ev)
    return 12;
  sc = malloc((sizeof((*sc))));
  if (!sc)
    return 12;
  sc->handle = handle;
  sc->reset = reset;
  verto_set_private(ev, sc, free_sighup_context);
  return 0;
}

c_fn static krb5_error_code loop_add_address(const char * address, int port, enum bind_type type, struct rpc_svc_data * rpc_data) {
  struct bind_address addr;
  struct bind_address val;
  int i;
  void * tmp;
  char * addr_copy = ((void *)0);
  ((void)(sizeof((__assert_single_arg(!(type == RPC && rpc_data == ((void *)0)))))), __c_stmt_expr({ if (!(type == RPC && rpc_data == ((void *)0))) { } else __assert_fail("!(type == RPC && rpc_data == NULL)", "net-server.c", 312, __PRETTY_FUNCTION__); }));
  if (port < 0 || port > 65535) {
    krb5_klog_syslog(3, dcgettext("mit-krb5", "Invalid port %d", 5), port);
    return 22;
  }
  for (i = bind_addresses.n - 1; i >= 0 && (val = bind_addresses.data[i], 1); i.-) {
    if (type != val.type || port != val.port)
      continue;
    if (address == ((void *)0) && val.address != ((void *)0)) {
      krb5_klog_syslog(7, dcgettext("mit-krb5", "Removing address %s since wildcard address is being added", 5), val.address);
      free(val.address);
      (bind_addresses.data[i] = bind_addresses.data[.-bind_addresses.n], 0);
    } else
      if (val.address == ((void *)0) || !strcmp(address, val.address)) {
        krb5_klog_syslog(7, dcgettext("mit-krb5", "Address already added to server", 5));
        return 0;
      }
  }
  if (address != ((void *)0)) {
    addr_copy = strdup(address);
    if (addr_copy == ((void *)0))
      return 12;
  }
  memset(&addr, 0, (sizeof((addr))));
  addr.address = addr_copy;
  addr.port = port;
  addr.type = type;
  if (rpc_data != ((void *)0))
    addr.rpc_svc_data = *rpc_data;
  if (!((bind_addresses.n < bind_addresses.max || ((bind_addresses.max + 10 < bind_addresses.max || ((bind_addresses.max + 10) * (sizeof((bind_addresses.data[0]))) / (sizeof((bind_addresses.data[0]))) != bind_addresses.max + 10)) ? 0 : ((tmp = realloc(bind_addresses.data, (bind_addresses.max + 10) * (sizeof((bind_addresses.data[0]))))) ? (bind_addresses.data = tmp, bind_addresses.max += 10, 1) : 0))) ? (bind_addresses.data[bind_addresses.n++] = addr, 1) : 0)) {
    free(addr_copy);
    return 12;
  }
  return 0;
}

c_fn static krb5_error_code loop_add_addresses(const char * addresses, int default_port, enum bind_type type, struct rpc_svc_data * rpc_data) {
  krb5_error_code ret = 0;
  char * addresses_copy = ((void *)0);
  char * host = ((void *)0);
  char * saveptr;
  char * addr;
  int port;
  if (addresses == ((void *)0))
    return loop_add_address(((void *)0), default_port, type, rpc_data);
  addresses_copy = strdup(addresses);
  if (addresses_copy == ((void *)0)) {
    ret = 12;
    goto cleanup;
  }
  addr = strtok_r(addresses_copy, ",; ", &saveptr);
  for (; addr != ((void *)0); addr = strtok_r(((void *)0), ",; ", &saveptr)) {
    if (type == UNX) {
      if (*addr != '/')
        continue;
      ret = loop_add_address(addr, 0, type, rpc_data);
      if (ret)
        goto cleanup;
      continue;
    } else
      if (*addr == '/') {
        continue;
      }
    ret = k5_parse_host_string(addr, default_port, &host, &port);
    if (ret)
      goto cleanup;
    ret = loop_add_address(host, port, type, rpc_data);
    if (ret)
      goto cleanup;
    free(host);
    host = ((void *)0);
  }
  ret = 0;
  cleanup:
  free(addresses_copy);
  free(host);
  return ret;
}

c_fn krb5_error_code loop_add_udp_address(int default_port, const char * addresses) {
  return loop_add_addresses(addresses, default_port, UDP, ((void *)0));
}

c_fn krb5_error_code loop_add_tcp_address(int default_port, const char * addresses) {
  return loop_add_addresses(addresses, default_port, TCP, ((void *)0));
}

c_fn krb5_error_code loop_add_rpc_service(int default_port, const char * addresses, u_long prognum, u_long versnum, void (*dispatchfn)(struct svc_req *, SVCXPRT *)) {
  struct rpc_svc_data svc;
  svc.prognum = prognum;
  svc.versnum = versnum;
  svc.dispatch = dispatchfn;
  return loop_add_addresses(addresses, default_port, RPC, &svc);
}

c_fn krb5_error_code loop_add_unix_socket(const char * socket_paths) {
  if (socket_paths == ((void *)0))
    return 0;
  return loop_add_addresses(socket_paths, 0, UNX, ((void *)0));
}

c_fn static void free_connection(struct connection * conn) {
  if (!conn)
    return;
  if (conn->response)
    krb5_free_data(get_context(conn->handle), conn->response);
  if (conn->buffer)
    free(conn->buffer);
  if (conn->type == CONN_RPC_LISTENER && conn->transp != ((void *)0))
    (*(conn->transp)->xp_ops->xp_destroy)(conn->transp);
  free(conn);
}

c_fn static void remove_event_from_set(verto_ev * ev) {
  verto_ev * tmp;
  int i;
  for (i = events.n - 1; i >= 0 && (tmp = events.data[i], 1); i.-)
    if (tmp == ev) {
      (events.data[i] = events.data[.-events.n], 0);
      break;
    }
}

c_fn static void free_socket(verto_ctx * ctx, verto_ev * ev) {
  struct connection * conn = ((void *)0);
  fd_set fds;
  int fd;
  remove_event_from_set(ev);
  fd = verto_get_fd(ev);
  conn = verto_get_private(ev);
  krb5_klog_syslog(6, dcgettext("mit-krb5", "closing down fd %d", 5), fd);
  if (fd >= 0 && (!conn || conn->type != CONN_RPC || conn->rpc_force_close))
    close(fd);
  if (conn) {
    switch (conn->type) {
    case CONN_RPC:
      if (conn->rpc_force_close) {
        do {
          unsigned int __i;
          fd_set * __arr = (&fds);
          for (__i = 0; __i < (sizeof(fd_set)) / (sizeof(__fd_mask)); ++__i)
            ((__arr)->fds_bits)[__i] = 0;
        } while (0);
        ((void)(((&fds)->fds_bits)[((fd) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((fd) % (8 * (int)(sizeof(__fd_mask))))))));
        gssrpc_svc_getreqset(&fds);
        if (((((&gssrpc_svc_fdset)->fds_bits)[((fd) / (8 * (int)(sizeof(__fd_mask))))] & ((__fd_mask)(1UL << ((fd) % (8 * (int)(sizeof(__fd_mask))))))) != 0)) {
          krb5_klog_syslog(3, dcgettext("mit-krb5", "descriptor %d closed but still in svc_fdset", 5), fd);
        }
      }
    case CONN_TCP:
    case CONN_UNIXSOCK:
      stream_data_counter.-;
    break;
    default:
      break;
    }
    free_connection(conn);
  }
}

c_fn static verto_ev * make_event(verto_ctx * ctx, verto_ev_flag flags, verto_callback * callback, int sock, struct connection * conn) {
  verto_ev * ev;
  void * tmp;
  ev = verto_add_io(ctx, flags, callback, sock);
  if (!ev) {
    com_err(conn->prog, 12, dcgettext("mit-krb5", "cannot create io event", 5));
    return ((void *)0);
  }
  if (!((events.n < events.max || ((events.max + 10 < events.max || ((events.max + 10) * (sizeof((events.data[0]))) / (sizeof((events.data[0]))) != events.max + 10)) ? 0 : ((tmp = realloc(events.data, (events.max + 10) * (sizeof((events.data[0]))))) ? (events.data = tmp, events.max += 10, 1) : 0))) ? (events.data[events.n++] = ev, 1) : 0)) {
    com_err(conn->prog, 12, dcgettext("mit-krb5", "cannot save event", 5));
    verto_del(ev);
    return ((void *)0);
  }
  verto_set_private(ev, conn, free_socket);
  return ev;
}

c_fn static krb5_error_code add_fd(int sock, enum conn_type conntype, verto_ev_flag flags, void * handle, const char * prog, verto_ctx * ctx, verto_callback * callback, verto_ev * * ev_out) {
  struct connection * newconn;
  *ev_out = ((void *)0);
  if (sock >= 1024) {
    com_err(prog, 0, dcgettext("mit-krb5", "file descriptor number %d too high", 5), sock);
    return 24;
  }
  newconn = malloc((sizeof((*newconn))));
  if (newconn == ((void *)0)) {
    com_err(prog, 12, dcgettext("mit-krb5", "cannot allocate storage for connection info", 5));
    return 12;
  }
  memset(newconn, 0, (sizeof((*newconn))));
  newconn->handle = handle;
  newconn->prog = prog;
  newconn->type = conntype;
  *ev_out = make_event(ctx, flags, callback, sock, newconn);
  return 0;
}

c_proto static void process_packet(verto_ctx * ctx, verto_ev * ev);

c_proto static void accept_stream_connection(verto_ctx * ctx, verto_ev * ev);

c_proto static void process_stream_connection_read(verto_ctx * ctx, verto_ev * ev);

c_proto static void process_stream_connection_write(verto_ctx * ctx, verto_ev * ev);

c_proto static void accept_rpc_connection(verto_ctx * ctx, verto_ev * ev);

c_proto static void process_rpc_connection(verto_ctx * ctx, verto_ev * ev);

c_fn static krb5_error_code create_server_socket(struct sockaddr * addr, int type, const char * prog, int * fd_out) {
  int sock;
  int e;
  char addrbuf[128];
  *fd_out = -1;
  if (addr->sa_family == 1)
    (void)unlink(sa2sun(addr)->sun_path);
  sock = socket(addr->sa_family, type, 0);
  if (sock == -1) {
    e = (*__errno_location());
    k5_print_addr_port(addr, addrbuf, (sizeof((addrbuf))));
    com_err(prog, e, dcgettext("mit-krb5", "Cannot create TCP server socket on %s", 5), addrbuf);
    return e;
  }
  ((void)fcntl((sock), 2, 1));
  if (sock >= 1024) {
    close(sock);
    k5_print_addr_port(addr, addrbuf, (sizeof((addrbuf))));
    com_err(prog, 0, dcgettext("mit-krb5", "TCP socket fd number %d (for %s) too high", 5), sock, addrbuf);
    return 24;
  }
  if (setreuseaddr(sock, 1) < 0)
    com_err(prog, (*__errno_location()), dcgettext("mit-krb5", "Cannot enable SO_REUSEADDR on fd %d", 5), sock);
  if (addr->sa_family == 10) {
    if (setv6only(sock, 1)) {
      com_err(prog, (*__errno_location()), dcgettext("mit-krb5", "setsockopt(%d,IPV6_V6ONLY,1) failed", 5), sock);
    } else {
      com_err(prog, 0, dcgettext("mit-krb5", "setsockopt(%d,IPV6_V6ONLY,1) worked", 5), sock);
    }
  }
  if (bind(sock, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = addr }, sa_socklen(addr)) == -1) {
    e = (*__errno_location());
    k5_print_addr_port(addr, addrbuf, (sizeof((addrbuf))));
    com_err(prog, e, dcgettext("mit-krb5", "Cannot bind server socket on %s", 5), addrbuf);
    close(sock);
    return e;
  }
  *fd_out = sock;
  return 0;
}

c_global static const int one = 1;

c_fn static int setnbio(int sock) {
  return ioctl(sock, 21537, (const void *)&one);
}

c_fn static int setkeepalive(int sock) {
  return setsockopt(sock, 1, 9, &one, (sizeof((one))));
}

c_fn static int setnolinger(int s) {
  static const struct linger ling = { 0, 0 };
  return setsockopt(s, 1, 13, &ling, (sizeof((ling))));
}

c_global static const int bind_socktypes[4] = { SOCK_DGRAM, SOCK_STREAM, SOCK_STREAM, SOCK_STREAM };

c_global static const enum conn_type bind_conn_types[4] = { CONN_UDP, CONN_TCP_LISTENER, CONN_RPC_LISTENER, CONN_UNIXSOCK_LISTENER };

c_fn static void init_sockact_list(struct sockact_list * list) {
  const char * v;
  char * end;
  long lpid;
  int fd;
  size_t nfds;
  size_t i;
  socklen_t slen;
  list->nsockets = 0;
  list->fds = ((void *)0);
  v = getenv("LISTEN_PID");
  if (v == ((void *)0))
    return;
  lpid = strtol(v, &end, 10);
  if (end == ((void *)0) || end == v || *end != '\x00' || lpid != getpid())
    return;
  v = getenv("LISTEN_FDS");
  if (v == ((void *)0))
    return;
  nfds = strtoul(v, &end, 10);
  if (end == ((void *)0) || end == v || *end != '\x00')
    return;
  if (nfds == 0 || nfds > (size_t)2147483647 - SOCKACT_START)
    return;
  list->fds = calloc(nfds, (sizeof((*list->fds))));
  if (list->fds == ((void *)0))
    return;
  for (i = 0; i < nfds; i++) {
    fd = i + SOCKACT_START;
    ((void)fcntl((fd), 2, 1));
    slen = (sizeof((list->fds[i].addr)));
    (void)getsockname(fd, (__SOCKADDR_ARG){ .__sockaddr__ = ss2sa(&list->fds[i].addr) }, &slen);
    slen = (sizeof((list->fds[i].type)));
    (void)getsockopt(fd, 1, 3, &list->fds[i].type, &slen);
  }
  list->nsockets = nfds;
}

c_fn static void fini_sockact_list(struct sockact_list * list) {
  free(list->fds);
  list->fds = ((void *)0);
  list->nsockets = 0;
}

c_fn static int find_sockact(struct sockact_list * list, const struct sockaddr * sa, int type) {
  size_t i;
  for (i = 0; i < list->nsockets; i++) {
    if (list->fds[i].type == type && sa_equal(ss2sa(&list->fds[i].addr), sa)) {
      list->fds[i].type = -1;
      memset(&list->fds[i].addr, 0, (sizeof((list->fds[i].addr))));
      return i + SOCKACT_START;
    }
  }
  return -1;
}

c_fn static krb5_error_code setup_socket(struct bind_address * ba, struct sockaddr * sock_address, struct sockact_list * sockacts, void * handle, const char * prog, verto_ctx * ctx, int listen_backlog, verto_callback * vcb, enum conn_type ctype) {
  krb5_error_code ret;
  struct connection * conn;
  verto_ev_flag flags;
  verto_ev * ev = ((void *)0);
  int sock = -1;
  char addrbuf[128];
  k5_print_addr_port(sock_address, addrbuf, (sizeof((addrbuf))));
  krb5_klog_syslog(7, dcgettext("mit-krb5", "Setting up %s socket for address %s", 5), bind_type_names[ba->type], addrbuf);
  if (sockacts->nsockets > 0) {
    sock = find_sockact(sockacts, sock_address, bind_socktypes[ba->type]);
    if (sock == -1) {
      ret = 0;
      goto cleanup;
    }
  } else {
    ret = create_server_socket(sock_address, bind_socktypes[ba->type], prog, &sock);
    if (ret)
      goto cleanup;
    if ((ba->type == TCP || ba->type == UNX) && listen(sock, listen_backlog) != 0) {
      ret = (*__errno_location());
      com_err(prog, (*__errno_location()), dcgettext("mit-krb5", "Cannot listen on %s server socket on %s", 5), bind_type_names[ba->type], addrbuf);
      goto cleanup;
    }
  }
  if (ba->type != RPC && setnbio(sock) != 0) {
    ret = (*__errno_location());
    com_err(prog, (*__errno_location()), dcgettext("mit-krb5", "cannot set listening %s socket on %s non-blocking", 5), bind_type_names[ba->type], addrbuf);
    goto cleanup;
  }
  if (ba->type == TCP && setnolinger(sock) != 0) {
    ret = (*__errno_location());
    com_err(prog, (*__errno_location()), dcgettext("mit-krb5", "cannot set SO_LINGER on %s socket on %s", 5), bind_type_names[ba->type], addrbuf);
    goto cleanup;
  }
  if (ba->type == UDP && sa_is_wildcard(sock_address)) {
    krb5_klog_syslog(7, dcgettext("mit-krb5", "Setting pktinfo on socket %s", 5), addrbuf);
    ret = set_pktinfo(sock, sock_address->sa_family);
    if (ret) {
      com_err(prog, ret, dcgettext("mit-krb5", "Cannot request packet info for UDP socket address %s port %d", 5), addrbuf, ba->port);
      krb5_klog_syslog(6, dcgettext("mit-krb5", "System does not support pktinfo yet binding to a wildcard address.  Packets are not guaranteed to return on the received address.", 5));
    }
  }
  flags = VERTO_EV_FLAG_IO_READ | VERTO_EV_FLAG_PERSIST | VERTO_EV_FLAG_REINITIABLE;
  ret = add_fd(sock, ctype, flags, handle, prog, ctx, vcb, &ev);
  if (ret) {
    krb5_klog_syslog(3, dcgettext("mit-krb5", "Error attempting to add verto event", 5));
    goto cleanup;
  }
  if (ba->type == RPC) {
    conn = verto_get_private(ev);
    conn->transp = gssrpc_svctcp_create(sock, 0, 0);
    if (conn->transp == ((void *)0)) {
      ret = (*__errno_location());
      krb5_klog_syslog(3, dcgettext("mit-krb5", "Cannot create RPC service: %s", 5), strerror(ret));
      goto cleanup;
    }
    ret = gssrpc_svc_register(conn->transp, ba->rpc_svc_data.prognum, ba->rpc_svc_data.versnum, ba->rpc_svc_data.dispatch, 0);
    if (!ret) {
      ret = (*__errno_location());
      krb5_klog_syslog(3, dcgettext("mit-krb5", "Cannot register RPC service: %s", 5), strerror(ret));
      goto cleanup;
    }
  }
  ev = ((void *)0);
  sock = -1;
  ret = 0;
  cleanup:
  if (sock >= 0)
    close(sock);
  if (ev != ((void *)0))
    verto_del(ev);
  return ret;
}

c_proto void vcb(verto_ctx * arg0, verto_ev * arg1);

c_fn static krb5_error_code setup_addresses(verto_ctx * ctx, void * handle, const char * prog, int listen_backlog) {
  static verto_callback *const verto_callbacks[4] = { &process_packet, &accept_stream_connection, &accept_rpc_connection, &accept_stream_connection };
  krb5_error_code ret = 0;
  size_t i;
  int err;
  int bound_any;
  struct bind_address addr;
  struct sockaddr_un unaddr;
  struct addrinfo hints;
  struct addrinfo * ai_list = ((void *)0);
  struct addrinfo * ai = ((void *)0);
  struct sockact_list sockacts = { 0, 0 };
  char addrbuf[128];
  if (bind_addresses.n == 0) {
    krb5_klog_syslog(3, dcgettext("mit-krb5", "No addresses added to the net server", 5));
    return 22;
  }
  memset(&hints, 0, (sizeof(struct addrinfo)));
  hints.ai_family = 0;
  hints.ai_flags = 1;
  hints.ai_flags |= 1024;
  init_sockact_list(&sockacts);
  for (i = 0; i < bind_addresses.n; i++) {
    addr = bind_addresses.data[i];
    hints.ai_socktype = bind_socktypes[addr.type];
    if (addr.type == UNX) {
      unaddr.sun_family = 1;
      if (strlcpy(unaddr.sun_path, addr.address, (sizeof((unaddr.sun_path)))) >= (sizeof((unaddr.sun_path)))) {
        ret = 36;
        krb5_klog_syslog(3, dcgettext("mit-krb5", "UNIX domain socket path too long: %s", 5), addr.address);
        goto cleanup;
      }
      ret = setup_socket(&addr, (struct sockaddr *)&unaddr, &sockacts, handle, prog, ctx, listen_backlog, verto_callbacks[addr.type], bind_conn_types[addr.type]);
      if (ret) {
        krb5_klog_syslog(3, dcgettext("mit-krb5", "Failed setting up a UNIX socket (for %s)", 5), addr.address);
        goto cleanup;
      }
      continue;
    }
    err = krb5int_getaddrinfo(addr.address, "0", &hints, &ai_list);
    if (err) {
      krb5_klog_syslog(3, dcgettext("mit-krb5", "Failed getting address info (for %s): %s", 5), (addr.address == ((void *)0)) ? "<wildcard>" : addr.address, krb5int_gai_strerror(err));
      ret = 5;
      goto cleanup;
    }
    bound_any = 0;
    for (ai = ai_list; ai != ((void *)0); ai = ai->ai_next) {
      ((void)(sizeof((__assert_single_arg(hints.ai_socktype == ai->ai_socktype)))), __c_stmt_expr({ if (hints.ai_socktype == ai->ai_socktype) { } else __assert_fail("hints.ai_socktype == ai->ai_socktype", "net-server.c", 1016, __PRETTY_FUNCTION__); }));
      sa_setport(ai->ai_addr, addr.port);
      ret = setup_socket(&addr, ai->ai_addr, &sockacts, handle, prog, ctx, listen_backlog, verto_callbacks[addr.type], bind_conn_types[addr.type]);
      if (ret) {
        k5_print_addr(ai->ai_addr, addrbuf, (sizeof((addrbuf))));
        krb5_klog_syslog(3, dcgettext("mit-krb5", "Failed setting up a %s socket (for %s)", 5), bind_type_names[addr.type], addrbuf);
        if (ret != 97)
          goto cleanup;
      } else {
        bound_any = 1;
      }
    }
    if (!bound_any)
      goto cleanup;
    ret = 0;
    if (ai_list != ((void *)0))
      krb5int_freeaddrinfo(ai_list);
    ai_list = ((void *)0);
  }
  cleanup:
  if (ai_list != ((void *)0))
    krb5int_freeaddrinfo(ai_list);
  fini_sockact_list(&sockacts);
  return ret;
}

c_fn krb5_error_code loop_setup_network(verto_ctx * ctx, void * handle, const char * prog, int listen_backlog) {
  krb5_error_code ret;
  verto_ev * ev;
  int i;
  if (bind_addresses.n == 0)
    return 22;
  for (i = events.n - 1; i >= 0 && (ev = events.data[i], 1); i.-)
    verto_del(ev);
  events.n = 0;
  krb5_klog_syslog(6, dcgettext("mit-krb5", "setting up network...", 5));
  ret = setup_addresses(ctx, handle, prog, listen_backlog);
  if (ret) {
    com_err(prog, ret, dcgettext("mit-krb5", "Error setting up network", 5));
    exit(1);
  }
  krb5_klog_syslog(6, dcgettext("mit-krb5", "set up %d sockets", 5), (int)events.n);
  if (events.n == 0) {
    com_err(prog, 0, dcgettext("mit-krb5", "no sockets set up?", 5));
    exit(1);
  }
  return 0;
}

c_struct udp_dispatch_state {
  void * handle;
  const char * prog;
  int port_fd;
  struct sockaddr_storage saddr;
  struct sockaddr_storage daddr;
  aux_addressing_info auxaddr;
  krb5_data request;
  char pktbuf[65536];
};

c_fn static void process_packet_response(void * arg, krb5_error_code code, krb5_data * response) {
  struct udp_dispatch_state * state = arg;
  int cc;
  if (code)
    com_err(state->prog ? state->prog : ((void *)0), code, dcgettext("mit-krb5", "while dispatching (udp)", 5));
  if (code || response == ((void *)0))
    goto out;
  cc = send_to_from(state->port_fd, response->data, (socklen_t)response->length, 0, ss2sa(&state->saddr), ss2sa(&state->daddr), &state->auxaddr);
  if (cc == -1) {
    char sbuf[128];
    char dbuf[128];
    int e = (*__errno_location());
    k5_print_addr_port(ss2sa(&state->saddr), sbuf, (sizeof((sbuf))));
    k5_print_addr(ss2sa(&state->daddr), dbuf, (sizeof((dbuf))));
    com_err(state->prog, e, dcgettext("mit-krb5", "while sending reply to %s from %s", 5), sbuf, dbuf);
    goto out;
  }
  if ((size_t)cc != response->length) {
    com_err(state->prog, 0, dcgettext("mit-krb5", "short reply write %d vs %d\x0a", 5), response->length, cc);
  }
  out:
  krb5_free_data(get_context(state->handle), response);
  free(state);
}

c_fn static void process_packet(verto_ctx * ctx, verto_ev * ev) {
  int cc;
  struct connection * conn;
  struct udp_dispatch_state * state;
  socklen_t slen;
  conn = verto_get_private(ev);
  state = malloc((sizeof((*state))));
  if (!state) {
    com_err(conn->prog, 12, dcgettext("mit-krb5", "while dispatching (udp)", 5));
    return;
  }
  state->handle = conn->handle;
  state->prog = conn->prog;
  state->port_fd = verto_get_fd(ev);
  ((void)(sizeof((__assert_single_arg(state->port_fd >= 0)))), __c_stmt_expr({ if (state->port_fd >= 0) { } else __assert_fail("state->port_fd >= 0", "net-server.c", 1151, __PRETTY_FUNCTION__); }));
  memset(&state->auxaddr, 0, (sizeof((state->auxaddr))));
  cc = recv_from_to(state->port_fd, state->pktbuf, (sizeof((state->pktbuf))), 0, &state->saddr, &state->daddr, &state->auxaddr);
  if (cc == -1) {
    if ((*__errno_location()) != 4 && (*__errno_location()) != 11 && (*__errno_location()) != 111)
      com_err(conn->prog, (*__errno_location()), dcgettext("mit-krb5", "while receiving from network", 5));
    free(state);
    return;
  }
  if (!cc) {
    free(state);
    return;
  }
  if (state->daddr.ss_family == 0 && conn->type == CONN_UDP) {
    slen = (sizeof((state->daddr)));
    (void)getsockname(state->port_fd, (__SOCKADDR_ARG){ .__sockaddr__ = ss2sa(&state->daddr) }, &slen);
  }
  state->request.length = cc;
  state->request.data = state->pktbuf;
  dispatch(state->handle, ss2sa(&state->daddr), ss2sa(&state->saddr), &state->request, 0, ctx, process_packet_response, state);
}

c_fn static int kill_lru_stream_connection(void * handle, verto_ev * newev) {
  struct connection * c = ((void *)0);
  struct connection * oldest_c = ((void *)0);
  verto_ev * ev;
  verto_ev * oldest_ev = ((void *)0);
  int i;
  int fd = -1;
  krb5_klog_syslog(6, dcgettext("mit-krb5", "too many connections", 5));
  for (i = events.n - 1; i >= 0 && (ev = events.data[i], 1); i.-) {
    if (ev == newev)
      continue;
    c = verto_get_private(ev);
    if (!c)
      continue;
    if (c->type != CONN_TCP && c->type != CONN_RPC && c->type != CONN_UNIXSOCK)
      continue;
    if (oldest_c == ((void *)0) || oldest_c->start_time > c->start_time) {
      oldest_ev = ev;
      oldest_c = c;
    }
  }
  if (oldest_c != ((void *)0)) {
    krb5_klog_syslog(6, dcgettext("mit-krb5", "dropping %s fd %d from %s", 5), conn_type_names[oldest_c->type], verto_get_fd(oldest_ev), oldest_c->addrbuf);
    if (oldest_c->type == CONN_RPC)
      oldest_c->rpc_force_close = 1;
    verto_del(oldest_ev);
  }
  return fd;
}

c_fn static void accept_stream_connection(verto_ctx * ctx, verto_ev * ev) {
  int s;
  struct sockaddr_storage addr;
  socklen_t addrlen = (sizeof((addr)));
  struct connection * newconn;
  struct connection * conn;
  enum conn_type ctype;
  verto_ev_flag flags;
  verto_ev * newev;
  conn = verto_get_private(ev);
  s = accept(verto_get_fd(ev), (__SOCKADDR_ARG){ .__sockaddr__ = ss2sa(&addr) }, &addrlen);
  if (s < 0)
    return;
  ((void)fcntl((s), 2, 1));
  if (s >= 1024) {
    close(s);
    return;
  }
  setnbio(s);
  setnolinger(s);
  if (addr.ss_family != 1)
    setkeepalive(s);
  flags = VERTO_EV_FLAG_IO_READ | VERTO_EV_FLAG_PERSIST;
  ctype = (conn->type == CONN_TCP_LISTENER) ? CONN_TCP : CONN_UNIXSOCK;
  if (add_fd(s, ctype, flags, conn->handle, conn->prog, ctx, process_stream_connection_read, &newev) != 0) {
    close(s);
    return;
  }
  newconn = verto_get_private(newev);
  if (addr.ss_family == 1) {
    addrlen = (sizeof((addr)));
    if (getsockname(s, (__SOCKADDR_ARG){ .__sockaddr__ = ss2sa(&addr) }, &addrlen) < 0) {
      com_err(conn->prog, (*__errno_location()), dcgettext("mit-krb5", "Failed to get address for %d", 5), s);
      close(s);
      return;
    }
  }
  k5_print_addr_port(ss2sa(&addr), newconn->addrbuf, (sizeof((newconn->addrbuf))));
  newconn->addr_s = addr;
  newconn->addrlen = addrlen;
  newconn->bufsiz = 1024 * 1024;
  newconn->buffer = malloc(newconn->bufsiz);
  newconn->start_time = time(0);
  if (++stream_data_counter > max_stream_data_connections)
    kill_lru_stream_connection(conn->handle, newev);
  if (newconn->buffer == 0) {
    com_err(conn->prog, (*__errno_location()), dcgettext("mit-krb5", "allocating buffer for new TCP session from %s", 5), newconn->addrbuf);
    verto_del(newev);
    return;
  }
  newconn->offset = 0;
  ((&newconn->sgbuf[0])->iov_base = (char *)(newconn->lenbuf), (&newconn->sgbuf[0])->iov_len = (4));
  ((&newconn->sgbuf[1])->iov_base = (char *)(0), (&newconn->sgbuf[1])->iov_len = (0));
}

c_struct tcp_dispatch_state {
  struct sockaddr_storage local_saddr;
  struct connection * conn;
  krb5_data request;
  verto_ctx * ctx;
  int sock;
};

c_fn static void process_stream_response(void * arg, krb5_error_code code, krb5_data * response) {
  struct tcp_dispatch_state * state = arg;
  verto_ev * ev;
  ((void)(sizeof((__assert_single_arg(state)))), __c_stmt_expr({ if (state) { } else __assert_fail("state", "net-server.c", 1311, __PRETTY_FUNCTION__); }));
  state->conn->response = response;
  if (code)
    com_err(state->conn->prog, code, dcgettext("mit-krb5", "while dispatching (tcp)", 5));
  if (code || !response)
    goto kill_tcp_connection;
  store_32_be(response->length, state->conn->lenbuf);
  ((&state->conn->sgbuf[1])->iov_base = (char *)(response->data), (&state->conn->sgbuf[1])->iov_len = (response->length));
  state->conn->sgp = state->conn->sgbuf;
  state->conn->sgnum = 2;
  ev = make_event(state->ctx, VERTO_EV_FLAG_IO_WRITE | VERTO_EV_FLAG_PERSIST, process_stream_connection_write, state->sock, state->conn);
  if (ev) {
    free(state);
    return;
  }
  kill_tcp_connection:
  stream_data_counter.-;
  free_connection(state->conn);
  close(state->sock);
  free(state);
}

c_fn static struct tcp_dispatch_state * prepare_for_dispatch(verto_ctx * ctx, verto_ev * ev) {
  struct tcp_dispatch_state * state;
  state = malloc((sizeof((*state))));
  if (!state) {
    krb5_klog_syslog(3, dcgettext("mit-krb5", "error allocating tcp dispatch private!", 5));
    return ((void *)0);
  }
  state->conn = verto_get_private(ev);
  state->sock = verto_get_fd(ev);
  state->ctx = ctx;
  verto_set_private(ev, ((void *)0), ((void *)0));
  remove_event_from_set(ev);
  verto_del(ev);
  return state;
}

c_fn static void process_stream_connection_read(verto_ctx * ctx, verto_ev * ev) {
  struct tcp_dispatch_state * state = ((void *)0);
  struct connection * conn = ((void *)0);
  ssize_t nread;
  size_t len;
  conn = verto_get_private(ev);
  if (conn->offset < 4) {
    krb5_data * response = ((void *)0);
    len = 4 - conn->offset;
    nread = read(verto_get_fd(ev), conn->buffer + conn->offset, len);
    if (nread < 0)
      goto kill_tcp_connection;
    if (nread == 0)
      goto kill_tcp_connection;
    conn->offset += nread;
    if (conn->offset == 4) {
      unsigned char * p = (unsigned char *)conn->buffer;
      conn->msglen = load_32_be(p);
      if (conn->msglen > conn->bufsiz - 4) {
        krb5_error_code err;
        krb5_klog_syslog(3, dcgettext("mit-krb5", "TCP client %s wants %lu bytes, cap is %lu", 5), conn->addrbuf, (unsigned long)conn->msglen, (unsigned long)conn->bufsiz - 4);
        err = make_toolong_error(conn->handle, &response);
        if (err) {
          krb5_klog_syslog(3, dcgettext("mit-krb5", "error constructing KRB_ERR_FIELD_TOOLONG error! %s", 5), error_message(err));
          goto kill_tcp_connection;
        }
        state = prepare_for_dispatch(ctx, ev);
        if (!state) {
          krb5_free_data(get_context(conn->handle), response);
          goto kill_tcp_connection;
        }
        process_stream_response(state, 0, response);
      }
    }
  } else {
    socklen_t local_saddrlen = (sizeof(struct sockaddr_storage));
    len = conn->msglen - (conn->offset - 4);
    nread = read(verto_get_fd(ev), conn->buffer + conn->offset, len);
    if (nread < 0)
      goto kill_tcp_connection;
    if (nread == 0)
      goto kill_tcp_connection;
    conn->offset += nread;
    if (conn->offset < conn->msglen + 4)
      return;
    state = prepare_for_dispatch(ctx, ev);
    if (!state)
      goto kill_tcp_connection;
    state->request.length = conn->msglen;
    state->request.data = conn->buffer + 4;
    if (getsockname(verto_get_fd(ev), (__SOCKADDR_ARG){ .__sockaddr__ = ss2sa(&state->local_saddr) }, &local_saddrlen) < 0) {
      krb5_klog_syslog(3, dcgettext("mit-krb5", "getsockname failed: %s", 5), error_message((*__errno_location())));
      goto kill_tcp_connection;
    }
    dispatch(state->conn->handle, ss2sa(&state->local_saddr), ss2sa(&conn->addr_s), &state->request, 1, ctx, process_stream_response, state);
  }
  return;
  kill_tcp_connection:
  verto_del(ev);
}

c_fn static void process_stream_connection_write(verto_ctx * ctx, verto_ev * ev) {
  struct connection * conn;
  int tmp;
  ssize_t nwrote;
  int sock;
  conn = verto_get_private(ev);
  sock = verto_get_fd(ev);
  nwrote = ((tmp) = socket_sendmsg((sock), (conn->sgp), (conn->sgnum)), (tmp));
  if (nwrote > 0) {
    while (nwrote) {
      sg_buf * sgp = conn->sgp;
      if ((size_t)nwrote < ((sgp)->iov_len + 0)) {
        ((sgp)->iov_len < ((size_t)nwrote) ? (abort(), 0) : ((sgp)->iov_base = (char *)(sgp)->iov_base + ((size_t)nwrote), (sgp)->iov_len -= ((size_t)nwrote), 0));
        nwrote = 0;
      } else {
        nwrote -= ((sgp)->iov_len + 0);
        conn->sgp++;
        conn->sgnum.-;
        if (conn->sgnum == 0 && nwrote != 0)
          abort();
      }
    }
    if (conn->sgnum > 0)
      return;
  }
  verto_del(ev);
}

c_fn void loop_free(verto_ctx * ctx) {
  int i;
  struct bind_address val;
  verto_free(ctx);
  for (i = bind_addresses.n - 1; i >= 0 && (val = bind_addresses.data[i], 1); i.-)
    free(val.address);
  (free(bind_addresses.data), bind_addresses.data = 0, bind_addresses.max = 0, bind_addresses.n = 0);
  (free(events.data), events.data = 0, events.max = 0, events.n = 0);
}

c_fn static int have_event_for_fd(int fd) {
  verto_ev * ev;
  int i;
  for (i = events.n - 1; i >= 0 && (ev = events.data[i], 1); i.-) {
    if (verto_get_fd(ev) == fd)
      return 1;
  }
  return 0;
}

c_fn static void accept_rpc_connection(verto_ctx * ctx, verto_ev * ev) {
  verto_ev_flag flags;
  struct connection * conn;
  fd_set fds;
  int s;
  conn = verto_get_private(ev);
  do {
    unsigned int __i;
    fd_set * __arr = (&fds);
    for (__i = 0; __i < (sizeof(fd_set)) / (sizeof(__fd_mask)); ++__i)
      ((__arr)->fds_bits)[__i] = 0;
  } while (0);
  ((void)(((&fds)->fds_bits)[((verto_get_fd(ev)) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((verto_get_fd(ev)) % (8 * (int)(sizeof(__fd_mask))))))));
  gssrpc_svc_getreqset(&fds);
  for (s = 0; s < 1024; s++) {
    struct sockaddr_storage addr;
    socklen_t addrlen = (sizeof((addr)));
    struct connection * newconn;
    verto_ev * newev;
    if (!((((&gssrpc_svc_fdset)->fds_bits)[((s) / (8 * (int)(sizeof(__fd_mask))))] & ((__fd_mask)(1UL << ((s) % (8 * (int)(sizeof(__fd_mask))))))) != 0) || have_event_for_fd(s))
      continue;
    flags = VERTO_EV_FLAG_IO_READ | VERTO_EV_FLAG_PERSIST;
    if (add_fd(s, CONN_RPC, flags, conn->handle, conn->prog, ctx, process_rpc_connection, &newev) != 0)
      continue;
    newconn = verto_get_private(newev);
    ((void)fcntl((s), 2, 1));
    if (getpeername(s, (__SOCKADDR_ARG){ .__sockaddr__ = ss2sa(&addr) }, &addrlen) != 0) {
      strlcpy(newconn->addrbuf, "<unknown>", (sizeof((newconn->addrbuf))));
    } else {
      k5_print_addr_port(ss2sa(&addr), newconn->addrbuf, (sizeof((newconn->addrbuf))));
    }
    newconn->addr_s = addr;
    newconn->addrlen = addrlen;
    newconn->start_time = time(0);
    if (++stream_data_counter > max_stream_data_connections)
      kill_lru_stream_connection(newconn->handle, newev);
  }
}

c_fn static void process_rpc_connection(verto_ctx * ctx, verto_ev * ev) {
  fd_set fds;
  do {
    unsigned int __i;
    fd_set * __arr = (&fds);
    for (__i = 0; __i < (sizeof(fd_set)) / (sizeof(__fd_mask)); ++__i)
      ((__arr)->fds_bits)[__i] = 0;
  } while (0);
  ((void)(((&fds)->fds_bits)[((verto_get_fd(ev)) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((verto_get_fd(ev)) % (8 * (int)(sizeof(__fd_mask))))))));
  gssrpc_svc_getreqset(&fds);
  if (!((((&gssrpc_svc_fdset)->fds_bits)[((verto_get_fd(ev)) / (8 * (int)(sizeof(__fd_mask))))] & ((__fd_mask)(1UL << ((verto_get_fd(ev)) % (8 * (int)(sizeof(__fd_mask))))))) != 0))
    verto_del(ev);
}

c_tu_end sourceTU

end Krb5.LibApputils.NetServer
