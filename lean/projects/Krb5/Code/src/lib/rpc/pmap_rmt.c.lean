import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.PmapRmt

open C99

c_tu_begin sourceTU "src/lib/rpc/pmap_rmt.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef unsigned short __u_short;

c_typedef unsigned int __u_int;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef int __pid_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef long __ssize_t;

c_typedef char * __caddr_t;

c_typedef unsigned int __socklen_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __ssize_t ssize_t;

c_typedef __caddr_t caddr_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef long __fd_mask;

c_typedef struct {
  __fd_mask fds_bits[16];
} fd_set;

c_proto extern int select(int __nfds, fd_set * __readfds, fd_set * __writefds, fd_set * __exceptfds, struct timeval * __timeout);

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

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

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

c_pp "extern void perror(const char *) __attribute__((cold));"
c_proto extern void perror(const char * __s);

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_proto extern int fcntl(int __fd, int __cmd, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __socklen_t socklen_t;

c_proto extern int close(int __fd);

c_pp "extern __pid_t getpid(void) __attribute__((nothrow));"
c_proto extern __pid_t getpid(void);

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

c_struct timezone {
  int tz_minuteswest;
  int tz_dsttime;
};

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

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

c_proto extern int connect(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_proto extern ssize_t sendto(int __fd, const void * __buf, size_t __n, int __flags, __CONST_SOCKADDR_ARG __addr, socklen_t __addr_len);

c_proto extern ssize_t recvfrom(int __fd, void * __buf, size_t __n, int __flags, __SOCKADDR_ARG __addr, socklen_t * __addr_len);

c_proto extern ssize_t sendmsg(int __fd, const struct msghdr * __message, int __flags);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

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

c_typedef uint32_t rpcprog_t;

c_typedef uint32_t rpcvers_t;

c_typedef uint32_t rpcproc_t;

c_typedef uint32_t rpcport_t;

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

c_proto extern bool_t gssrpc_xdr_void(XDR * arg0, void * arg1);

c_proto extern bool_t gssrpc_xdr_reference(XDR * arg0, caddr_t * arg1, u_int arg2, xdrproc_t arg3);

c_proto extern bool_t gssrpc_xdr_u_int32(XDR * arg0, uint32_t * arg1);

c_proto extern void gssrpc_xdrmem_create(XDR * arg0, caddr_t arg1, u_int arg2, enum xdr_op arg3);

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

c_union des_block {
  char c[8];
};

c_struct opaque_auth {
  enum_t oa_flavor;
  caddr_t oa_base;
  u_int oa_length;
};

c_fwd struct rpc_msg;

c_fwd struct auth_ops;

c_fwd struct AUTH;

c_struct auth_ops {
  void (*ah_nextverf)(struct AUTH *);
  int (*ah_marshal)(struct AUTH *, XDR *);
  int (*ah_validate)(struct AUTH *, struct opaque_auth *);
  int (*ah_refresh)(struct AUTH *, struct rpc_msg *);
  void (*ah_destroy)(struct AUTH *);
  int (*ah_wrap)(struct AUTH *, XDR *, xdrproc_t, caddr_t);
  int (*ah_unwrap)(struct AUTH *, XDR *, xdrproc_t, caddr_t);
};

c_struct AUTH {
  struct opaque_auth ah_cred;
  struct opaque_auth ah_verf;
  union des_block ah_key;
  struct auth_ops * ah_ops;
  void * ah_private;
};

c_typedef struct AUTH AUTH;

c_global extern struct opaque_auth gssrpc__null_auth;

c_proto extern AUTH * gssrpc_authunix_create_default(void);

c_enum clnt_stat {
  RPC_SUCCESS = 0,
  RPC_CANTENCODEARGS = 1,
  RPC_CANTDECODERES = 2,
  RPC_CANTSEND = 3,
  RPC_CANTRECV = 4,
  RPC_TIMEDOUT = 5,
  RPC_VERSMISMATCH = 6,
  RPC_AUTHERROR = 7,
  RPC_PROGUNAVAIL = 8,
  RPC_PROGVERSMISMATCH = 9,
  RPC_PROCUNAVAIL = 10,
  RPC_CANTDECODEARGS = 11,
  RPC_SYSTEMERROR = 12,
  RPC_UNKNOWNHOST = 13,
  RPC_UNKNOWNPROTO = 17,
  RPC_PMAPFAILURE = 14,
  RPC_PROGNOTREGISTERED = 15,
  RPC_FAILED = 16
};

c_struct rpc_err {
  enum clnt_stat re_status;
  union {
    int RE_errno;
    enum auth_stat RE_why;
    struct {
      rpcvers_t low;
      rpcvers_t high;
    } RE_vers;
    struct {
      int32_t s1;
      int32_t s2;
    } RE_lb;
  } ru;
};

c_fwd struct clnt_ops;

c_fwd struct CLIENT;

c_struct clnt_ops {
  enum clnt_stat (*cl_call)(struct CLIENT *, rpcproc_t, xdrproc_t, void *, xdrproc_t, void *, struct timeval);
  void (*cl_abort)(struct CLIENT *);
  void (*cl_geterr)(struct CLIENT *, struct rpc_err *);
  bool_t (*cl_freeres)(struct CLIENT *, xdrproc_t, void *);
  void (*cl_destroy)(struct CLIENT *);
  bool_t (*cl_control)(struct CLIENT *, int, void *);
};

c_struct CLIENT {
  AUTH * cl_auth;
  struct clnt_ops * cl_ops;
  void * cl_private;
};

c_typedef struct CLIENT CLIENT;

c_proto extern CLIENT * gssrpc_clntudp_create(struct sockaddr_in * arg0, rpcprog_t arg1, rpcvers_t arg2, struct timeval arg3, int * arg4);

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

c_proto extern bool_t gssrpc_xdr_callmsg(XDR * arg0, struct rpc_msg * arg1);

c_proto extern bool_t gssrpc_xdr_replymsg(XDR * arg0, struct rpc_msg * arg1);

c_proto extern int gssrpc__rpc_dtablesize(void);

c_proto enum clnt_stat gssrpc_pmap_rmtcall(struct sockaddr_in * arg0, rpcprog_t arg1, rpcvers_t arg2, rpcproc_t arg3, xdrproc_t arg4, caddr_t arg5, xdrproc_t arg6, caddr_t arg7, struct timeval arg8, rpcport_t * arg9);

c_typedef bool_t (*resultproc_t)(caddr_t, struct sockaddr_in *);

c_proto enum clnt_stat gssrpc_clnt_broadcast(rpcprog_t arg0, rpcvers_t arg1, rpcproc_t arg2, xdrproc_t arg3, caddr_t arg4, xdrproc_t arg5, caddr_t arg6, resultproc_t arg7);

c_struct rmtcallargs {
  rpcprog_t prog;
  rpcvers_t vers;
  rpcproc_t proc;
  uint32_t arglen;
  caddr_t args_ptr;
  xdrproc_t xdr_args;
};

c_proto bool_t gssrpc_xdr_rmtcall_args(XDR * arg0, struct rmtcallargs * arg1);

c_struct rmtcallres {
  rpcport_t * port_ptr;
  uint32_t resultslen;
  caddr_t results_ptr;
  xdrproc_t xdr_results;
};

c_proto bool_t gssrpc_xdr_rmtcallres(XDR * arg0, struct rmtcallres * arg1);

c_enum {
  IFF_UP = 1,
  IFF_BROADCAST = 2,
  IFF_DEBUG = 4,
  IFF_LOOPBACK = 8,
  IFF_POINTOPOINT = 16,
  IFF_NOTRAILERS = 32,
  IFF_RUNNING = 64,
  IFF_NOARP = 128,
  IFF_PROMISC = 256,
  IFF_ALLMULTI = 512,
  IFF_MASTER = 1024,
  IFF_SLAVE = 2048,
  IFF_MULTICAST = 4096,
  IFF_PORTSEL = 8192,
  IFF_AUTOMEDIA = 16384,
  IFF_DYNAMIC = 32768
};

c_struct ifmap {
  unsigned long mem_start;
  unsigned long mem_end;
  unsigned short base_addr;
  unsigned char irq;
  unsigned char dma;
  unsigned char port;
};

c_struct ifreq {
  union {
    char ifrn_name[16];
  } ifr_ifrn;
  union {
    struct sockaddr ifru_addr;
    struct sockaddr ifru_dstaddr;
    struct sockaddr ifru_broadaddr;
    struct sockaddr ifru_netmask;
    struct sockaddr ifru_hwaddr;
    short ifru_flags;
    int ifru_ivalue;
    int ifru_mtu;
    struct ifmap ifru_map;
    char ifru_slave[16];
    char ifru_newname[16];
    __caddr_t ifru_data;
  } ifr_ifru;
};

c_struct ifconf {
  int ifc_len;
  union {
    __caddr_t ifcu_buf;
    struct ifreq * ifcu_req;
  } ifc_ifcu;
};

c_pp "extern int ioctl(int, unsigned long, ...) __attribute__((nothrow));"
c_proto extern int ioctl(int __fd, unsigned long __request, ...);

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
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

c_global static struct timeval timeout = { 3, 0 };

c_fn static bool_t xdr_u_int32_void(XDR * xdrs, void * objp) {
  return (gssrpc_xdr_u_int32(xdrs, (uint32_t *)objp));
}

c_fn static bool_t xdr_rmtcall_args_void(XDR * xdrs, void * objp) {
  return (gssrpc_xdr_rmtcall_args(xdrs, (struct rmtcallargs *)objp));
}

c_fn static bool_t xdr_rmtcallres_void(XDR * xdrs, void * objp) {
  return (gssrpc_xdr_rmtcallres(xdrs, (struct rmtcallres *)objp));
}

c_fn enum clnt_stat gssrpc_pmap_rmtcall(struct sockaddr_in * addr, rpcprog_t prog, rpcvers_t vers, rpcproc_t proc, xdrproc_t xdrargs, caddr_t argsp, xdrproc_t xdrres, caddr_t resp, struct timeval tout, rpcport_t * port_ptr) {
  int sock = ((int)~0);
  CLIENT * client;
  struct rmtcallargs a;
  struct rmtcallres r;
  enum clnt_stat stat;
  addr->sin_port = __bswap_16(((u_short)111));
  client = gssrpc_clntudp_create(addr, ((rpcprog_t)100000), ((rpcvers_t)2), timeout, &sock);
  if (client != (CLIENT *)((void *)0)) {
    a.prog = prog;
    a.vers = vers;
    a.proc = proc;
    a.args_ptr = argsp;
    a.xdr_args = xdrargs;
    r.port_ptr = port_ptr;
    r.results_ptr = resp;
    r.xdr_results = xdrres;
    stat = ((*(client)->cl_ops->cl_call)(client, ((rpcproc_t)5), xdr_rmtcall_args_void, &a, xdr_rmtcallres_void, &r, tout));
    ((*(client)->cl_ops->cl_destroy)(client));
  } else {
    stat = RPC_FAILED;
  }
  (void)close(sock);
  addr->sin_port = 0;
  return (stat);
}

c_fn bool_t gssrpc_xdr_rmtcall_args(XDR * xdrs, struct rmtcallargs * cap) {
  u_int lenposition;
  u_int argposition;
  u_int position;
  if (gssrpc_xdr_u_int32(xdrs, &(cap->prog)) && gssrpc_xdr_u_int32(xdrs, &(cap->vers)) && gssrpc_xdr_u_int32(xdrs, &(cap->proc))) {
    lenposition = (*(xdrs)->x_ops->x_getpostn)(xdrs);
    if (!gssrpc_xdr_u_int32(xdrs, &(cap->arglen)))
      return ((0));
    argposition = (*(xdrs)->x_ops->x_getpostn)(xdrs);
    if (!(*(cap->xdr_args))(xdrs, cap->args_ptr))
      return ((0));
    position = (*(xdrs)->x_ops->x_getpostn)(xdrs);
    cap->arglen = (uint32_t)position - (uint32_t)argposition;
    (*(xdrs)->x_ops->x_setpostn)(xdrs, lenposition);
    if (!gssrpc_xdr_u_int32(xdrs, &(cap->arglen)))
      return ((0));
    (*(xdrs)->x_ops->x_setpostn)(xdrs, position);
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_rmtcallres(XDR * xdrs, struct rmtcallres * crp) {
  caddr_t port_ptr;
  port_ptr = (caddr_t)(void *)crp->port_ptr;
  if (!gssrpc_xdr_reference(xdrs, &port_ptr, (sizeof(uint32_t)), xdr_u_int32_void))
    return ((0));
  crp->port_ptr = (uint32_t *)(void *)port_ptr;
  if (gssrpc_xdr_u_int32(xdrs, &crp->resultslen))
    return ((*(crp->xdr_results))(xdrs, crp->results_ptr));
  return ((0));
}

c_fn static int getbroadcastnets(struct in_addr * addrs, int sock, char * buf) {
  struct ifconf ifc;
  struct ifreq ifreq;
  struct ifreq * ifr;
  int n;
  int i;
  ifc.ifc_len = (256 * (sizeof(struct ifconf)));
  ifc.ifc_ifcu.ifcu_buf = buf;
  memset(buf, 0, (256 * (sizeof(struct ifconf))));
  if (ioctl(sock, 35090, (char *)&ifc) < 0) {
    perror("broadcast: ioctl (get interface configuration)");
    return (0);
  }
  ifr = ifc.ifc_ifcu.ifcu_req;
  for (i = 0, n = ifc.ifc_len / (sizeof(struct ifreq)); n > 0; n.-, ifr++) {
    ifreq = *ifr;
    if (ioctl(sock, 35091, (char *)&ifreq) < 0) {
      perror("broadcast: ioctl (get interface flags)");
      continue;
    }
    if ((ifreq.ifr_ifru.ifru_flags & IFF_BROADCAST) && (ifreq.ifr_ifru.ifru_flags & IFF_UP) && ifr->ifr_ifru.ifru_addr.sa_family == 2) {
      if (ioctl(sock, 35097, (char *)&ifreq) < 0) {
        addrs[i++].s_addr = ((in_addr_t)0);
      } else {
        addrs[i++] = sa2sin(&ifreq.ifr_ifru.ifru_addr)->sin_addr;
      }
    }
  }
  return (i);
}

c_fn enum clnt_stat gssrpc_clnt_broadcast(rpcprog_t prog, rpcvers_t vers, rpcproc_t proc, xdrproc_t xargs, caddr_t argsp, xdrproc_t xresults, caddr_t resultsp, resultproc_t eachresult) {
  enum clnt_stat stat;
  AUTH * unix_auth = gssrpc_authunix_create_default();
  XDR xdr_stream;
  XDR * xdrs = &xdr_stream;
  int outlen;
  int nets;
  ssize_t inlen;
  socklen_t fromlen;
  int sock;
  int on = 1;
  fd_set mask;
  fd_set readfds;
  int i;
  bool_t done = (0);
  uint32_t xid;
  rpcport_t port;
  struct in_addr addrs[20];
  struct sockaddr_in baddr;
  struct sockaddr_in raddr;
  struct rmtcallargs a;
  struct rmtcallres r;
  struct rpc_msg msg;
  struct timeval t;
  struct timeval t2;
  char outbuf[1400];
  char inbuf[8800];
  if ((sock = socket(2, SOCK_DGRAM, IPPROTO_UDP)) < 0) {
    perror("Cannot create socket for broadcast rpc");
    stat = RPC_CANTSEND;
    goto done_broad;
  }
  ((void)fcntl((sock), 2, 1));
  if (setsockopt(sock, 1, 6, (char *)&on, (sizeof((on)))) < 0) {
    perror("Cannot set socket option SO_BROADCAST");
    stat = RPC_CANTSEND;
    goto done_broad;
  }
  do {
    unsigned int __i;
    fd_set * __arr = (&mask);
    for (__i = 0; __i < (sizeof(fd_set)) / (sizeof(__fd_mask)); ++__i)
      ((__arr)->fds_bits)[__i] = 0;
  } while (0);
  ((void)(((&mask)->fds_bits)[((sock) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((sock) % (8 * (int)(sizeof(__fd_mask))))))));
  nets = getbroadcastnets(addrs, sock, inbuf);
  memset(&baddr, 0, (sizeof((baddr))));
  baddr.sin_family = 2;
  baddr.sin_port = __bswap_16(((u_short)111));
  baddr.sin_addr.s_addr = __bswap_32(((in_addr_t)0));
  (void)gettimeofday(&t, (struct timezone *)0);
  msg.rm_xid = xid = getpid() ^ t.tv_sec ^ t.tv_usec;
  t.tv_usec = 0;
  msg.rm_direction = CALL;
  msg.ru.RM_cmb.cb_rpcvers = ((uint32_t)2);
  msg.ru.RM_cmb.cb_prog = ((rpcprog_t)100000);
  msg.ru.RM_cmb.cb_vers = ((rpcvers_t)2);
  msg.ru.RM_cmb.cb_proc = ((rpcproc_t)5);
  msg.ru.RM_cmb.cb_cred = unix_auth->ah_cred;
  msg.ru.RM_cmb.cb_verf = unix_auth->ah_verf;
  a.prog = prog;
  a.vers = vers;
  a.proc = proc;
  a.xdr_args = xargs;
  a.args_ptr = argsp;
  r.port_ptr = &port;
  r.xdr_results = xresults;
  r.results_ptr = resultsp;
  gssrpc_xdrmem_create(xdrs, outbuf, 1400, XDR_ENCODE);
  if ((!gssrpc_xdr_callmsg(xdrs, &msg)) || (!gssrpc_xdr_rmtcall_args(xdrs, &a))) {
    stat = RPC_CANTENCODEARGS;
    goto done_broad;
  }
  outlen = (int)(*(xdrs)->x_ops->x_getpostn)(xdrs);
  if ((xdrs)->x_ops->x_destroy)
    (*(xdrs)->x_ops->x_destroy)(xdrs);
  for (t.tv_sec = 4; t.tv_sec <= 14; t.tv_sec += 2) {
    for (i = 0; i < nets; i++) {
      baddr.sin_addr = addrs[i];
      if (sendto(sock, outbuf, outlen, 0, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = (struct sockaddr *)&baddr }, (sizeof(struct sockaddr))) != outlen) {
        perror("Cannot send broadcast packet");
        stat = RPC_CANTSEND;
        goto done_broad;
      }
    }
    if (eachresult == ((void *)0)) {
      stat = RPC_SUCCESS;
      goto done_broad;
    }
    recv_again:
    msg.ru.RM_rmb.ru.RP_ar.ar_verf = gssrpc__null_auth;
    msg.ru.RM_rmb.ru.RP_ar.ru.AR_results.where = (caddr_t)&r;
    msg.ru.RM_rmb.ru.RP_ar.ru.AR_results.proc = xdr_rmtcallres_void;
    readfds = mask;
    t2 = t;
    switch (select(gssrpc__rpc_dtablesize(), &readfds, (fd_set *)((void *)0), (fd_set *)((void *)0), &t2)) {
    case 0:
      stat = RPC_TIMEDOUT;
    continue;
    case -1:
      if ((*__errno_location()) == 4)
        goto recv_again;
    perror("Broadcast select problem");
    stat = RPC_CANTRECV;
    goto done_broad;
    }
    try_again:
    fromlen = (sizeof(struct sockaddr));
    inlen = recvfrom(sock, inbuf, 8800, 0, (__SOCKADDR_ARG){ .__sockaddr__ = (struct sockaddr *)&raddr }, &fromlen);
    if (inlen < 0) {
      if ((*__errno_location()) == 4)
        goto try_again;
      perror("Cannot receive reply to broadcast");
      stat = RPC_CANTRECV;
      goto done_broad;
    }
    if ((size_t)inlen < (sizeof(uint32_t)))
      goto recv_again;
    gssrpc_xdrmem_create(xdrs, inbuf, (u_int)inlen, XDR_DECODE);
    if (gssrpc_xdr_replymsg(xdrs, &msg)) {
      if ((msg.rm_xid == xid) && (msg.ru.RM_rmb.rp_stat == MSG_ACCEPTED) && (msg.ru.RM_rmb.ru.RP_ar.ar_stat == SUCCESS)) {
        raddr.sin_port = __bswap_16((u_short)port);
        done = (*eachresult)(resultsp, &raddr);
      }
    } else {
    }
    xdrs->x_op = XDR_FREE;
    msg.ru.RM_rmb.ru.RP_ar.ru.AR_results.proc = gssrpc_xdr_void;
    (void)gssrpc_xdr_replymsg(xdrs, &msg);
    (void)(*xresults)(xdrs, resultsp);
    if ((xdrs)->x_ops->x_destroy)
      (*(xdrs)->x_ops->x_destroy)(xdrs);
    if (done) {
      stat = RPC_SUCCESS;
      goto done_broad;
    } else {
      goto recv_again;
    }
  }
  done_broad:
  (void)close(sock);
  ((*((unix_auth)->ah_ops->ah_destroy))(unix_auth));
  return (stat);
}

c_tu_end sourceTU

end Krb5.LibRpc.PmapRmt
