import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.SvcUdp

open C99

c_tu_begin sourceTU "src/lib/rpc/svc_udp.c"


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

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_pp "extern int bind(int, __CONST_SOCKADDR_ARG, socklen_t) __attribute__((nothrow));"
c_proto extern int bind(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_pp "extern int getsockname(int, __SOCKADDR_ARG, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockname(int __fd, __SOCKADDR_ARG __addr, socklen_t * __len);

c_proto extern int connect(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_proto extern ssize_t sendto(int __fd, const void * __buf, size_t __n, int __flags, __CONST_SOCKADDR_ARG __addr, socklen_t __addr_len);

c_proto extern ssize_t recvfrom(int __fd, void * __buf, size_t __n, int __flags, __SOCKADDR_ARG __addr, socklen_t * __addr_len);

c_proto extern ssize_t sendmsg(int __fd, const struct msghdr * __message, int __flags);

c_proto extern ssize_t recvmsg(int __fd, struct msghdr * __message, int __flags);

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

c_proto extern bool_t gssrpc_xdr_callmsg(XDR * arg0, struct rpc_msg * arg1);

c_proto extern bool_t gssrpc_xdr_replymsg(XDR * arg0, struct rpc_msg * arg1);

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

c_proto extern void gssrpc_xprt_register(SVCXPRT * arg0);

c_proto extern void gssrpc_xprt_unregister(SVCXPRT * arg0);

c_proto extern SVCXPRT * gssrpc_svcudp_create(int arg0);

c_proto extern SVCXPRT * gssrpc_svcudp_bufcreate(int arg0, u_int arg1, u_int arg2);

c_proto extern int gssrpc_svcudp_enablecache(SVCXPRT * arg0, uint32_t arg1);

c_proto extern int gssrpc_bindresvport_sa(int arg0, struct sockaddr * arg1);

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

c_proto static bool_t svcudp_recv(SVCXPRT * arg0, struct rpc_msg * arg1);

c_proto static bool_t svcudp_reply(SVCXPRT * arg0, struct rpc_msg * arg1);

c_proto static enum xprt_stat svcudp_stat(SVCXPRT * arg0);

c_proto static bool_t svcudp_getargs(SVCXPRT * arg0, xdrproc_t arg1, void * arg2);

c_proto static bool_t svcudp_freeargs(SVCXPRT * arg0, xdrproc_t arg1, void * arg2);

c_proto static void svcudp_destroy(SVCXPRT * arg0);

c_proto static void cache_set(SVCXPRT * arg0, uint32_t arg1);

c_proto static int cache_get(SVCXPRT * arg0, struct rpc_msg * arg1, char * * arg2, uint32_t * arg3);

c_proto static void cache_destroy(SVCXPRT * arg0);

c_global static struct xp_ops svcudp_op = { svcudp_recv, svcudp_stat, svcudp_getargs, svcudp_reply, svcudp_freeargs, svcudp_destroy };

c_struct svcudp_data {
  u_int su_iosz;
  uint32_t su_xid;
  XDR su_xdrs;
  char su_verfbody[400];
  void * su_cache;
};

c_fn SVCXPRT * gssrpc_svcudp_bufcreate(int sock, u_int sendsz, u_int recvsz) {
  bool_t madesock = (0);
  SVCXPRT * xprt;
  struct svcudp_data * su;
  struct sockaddr_storage ss;
  struct sockaddr * sa = (struct sockaddr *)&ss;
  socklen_t len;
  if (sock == -1) {
    if ((sock = socket(2, SOCK_DGRAM, IPPROTO_UDP)) < 0) {
      perror("svcudp_create: socket creation problem");
      return ((SVCXPRT *)((void *)0));
    }
    ((void)fcntl((sock), 2, 1));
    madesock = (1);
    memset(&ss, 0, (sizeof((ss))));
    sa->sa_family = 2;
  } else {
    len = (sizeof(struct sockaddr_storage));
    if (getsockname(sock, (__SOCKADDR_ARG){ .__sockaddr__ = sa }, &len) < 0) {
      perror("svcudp_create - cannot getsockname");
      return ((SVCXPRT *)((void *)0));
    }
  }
  if (gssrpc_bindresvport_sa(sock, sa)) {
    sa_setport(sa, 0);
    (void)bind(sock, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = sa }, sa_socklen(sa));
  }
  len = (sizeof(struct sockaddr_storage));
  if (getsockname(sock, (__SOCKADDR_ARG){ .__sockaddr__ = sa }, &len) != 0) {
    perror("svcudp_create - cannot getsockname");
    if (madesock)
      (void)close(sock);
    return ((SVCXPRT *)((void *)0));
  }
  xprt = (SVCXPRT *)malloc((sizeof(SVCXPRT)));
  if (xprt == ((void *)0)) {
    (void)fprintf(stderr, "svcudp_create: out of memory\x0a");
    return (((void *)0));
  }
  su = (struct svcudp_data *)malloc((sizeof((*su))));
  if (su == ((void *)0)) {
    (void)fprintf(stderr, "svcudp_create: out of memory\x0a");
    return (((void *)0));
  }
  su->su_iosz = (((((sendsz) > (recvsz)) ? (sendsz) : (recvsz)) + 3) / 4) * 4;
  if ((((xprt)->xp_p1) = malloc(su->su_iosz)) == ((void *)0)) {
    (void)fprintf(stderr, "svcudp_create: out of memory\x0a");
    return (((void *)0));
  }
  gssrpc_xdrmem_create(&(su->su_xdrs), ((xprt)->xp_p1), su->su_iosz, XDR_DECODE);
  su->su_cache = ((void *)0);
  xprt->xp_p2 = (caddr_t)su;
  xprt->xp_auth = ((void *)0);
  xprt->xp_verf.oa_base = su->su_verfbody;
  xprt->xp_ops = &svcudp_op;
  xprt->xp_port = sa_getport(sa);
  xprt->xp_sock = sock;
  gssrpc_xprt_register(xprt);
  return (xprt);
}

c_fn SVCXPRT * gssrpc_svcudp_create(int sock) {
  return (gssrpc_svcudp_bufcreate(sock, 8800, 8800));
}

c_fn static enum xprt_stat svcudp_stat(SVCXPRT * xprt) {
  return (XPRT_IDLE);
}

c_fn static bool_t svcudp_recv(SVCXPRT * xprt, struct rpc_msg * msg) {
  struct msghdr dummy;
  struct iovec dummy_iov[1];
  struct svcudp_data * su = ((struct svcudp_data *)(xprt->xp_p2));
  XDR * xdrs = &su->su_xdrs;
  int rlen;
  char * reply;
  uint32_t replylen;
  socklen_t addrlen;
  again:
  memset(&dummy, 0, (sizeof((dummy))));
  dummy_iov[0].iov_base = ((xprt)->xp_p1);
  dummy_iov[0].iov_len = (int)su->su_iosz;
  dummy.msg_iov = dummy_iov;
  dummy.msg_iovlen = 1;
  dummy.msg_namelen = xprt->xp_laddrlen = (sizeof(struct sockaddr_in));
  dummy.msg_name = (char *)&xprt->xp_laddr;
  rlen = recvmsg(xprt->xp_sock, &dummy, MSG_PEEK);
  if (rlen == -1) {
    if ((*__errno_location()) == 4)
      goto again;
    else
      return ((0));
  }
  addrlen = (sizeof(struct sockaddr_in));
  rlen = recvfrom(xprt->xp_sock, ((xprt)->xp_p1), (int)su->su_iosz, 0, (__SOCKADDR_ARG){ .__sockaddr__ = (struct sockaddr *)&(xprt->xp_raddr) }, &addrlen);
  if (rlen == -1 && (*__errno_location()) == 4)
    goto again;
  if (rlen < (int)(4 * (sizeof(uint32_t))))
    return ((0));
  xprt->xp_addrlen = addrlen;
  xdrs->x_op = XDR_DECODE;
  (*(xdrs)->x_ops->x_setpostn)(xdrs, 0);
  if (!gssrpc_xdr_callmsg(xdrs, msg))
    return ((0));
  su->su_xid = msg->rm_xid;
  if (su->su_cache != ((void *)0)) {
    if (cache_get(xprt, msg, &reply, &replylen)) {
      (void)sendto(xprt->xp_sock, reply, (int)replylen, 0, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = (struct sockaddr *)&xprt->xp_raddr }, xprt->xp_addrlen);
      return ((1));
    }
  }
  return ((1));
}

c_fn static bool_t svcudp_reply(SVCXPRT * xprt, struct rpc_msg * msg) {
  struct svcudp_data * su = ((struct svcudp_data *)(xprt->xp_p2));
  XDR * xdrs = &su->su_xdrs;
  u_int slen;
  bool_t stat = (0);
  ssize_t r;
  xdrproc_t xdr_results = ((void *)0);
  caddr_t xdr_location = 0;
  bool_t has_args;
  if (msg->ru.RM_rmb.rp_stat == MSG_ACCEPTED && msg->ru.RM_rmb.ru.RP_ar.ar_stat == SUCCESS) {
    has_args = (1);
    xdr_results = msg->ru.RM_rmb.ru.RP_ar.ru.AR_results.proc;
    xdr_location = msg->ru.RM_rmb.ru.RP_ar.ru.AR_results.where;
    msg->ru.RM_rmb.ru.RP_ar.ru.AR_results.proc = gssrpc_xdr_void;
    msg->ru.RM_rmb.ru.RP_ar.ru.AR_results.where = ((void *)0);
  } else
    has_args = (0);
  xdrs->x_op = XDR_ENCODE;
  (*(xdrs)->x_ops->x_setpostn)(xdrs, 0);
  msg->rm_xid = su->su_xid;
  if (gssrpc_xdr_replymsg(xdrs, msg) && (!has_args || (((*((xprt->xp_auth)->svc_ah_ops->svc_ah_wrap))(xprt->xp_auth, xdrs, xdr_results, xdr_location))))) {
    slen = (*(xdrs)->x_ops->x_getpostn)(xdrs);
    r = sendto(xprt->xp_sock, ((xprt)->xp_p1), slen, 0, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = (struct sockaddr *)&(xprt->xp_raddr) }, xprt->xp_addrlen);
    if (r >= 0 && (u_int)r == slen) {
      stat = (1);
      if (su->su_cache) {
        cache_set(xprt, (uint32_t)slen);
      }
    }
  }
  return (stat);
}

c_fn static bool_t svcudp_getargs(SVCXPRT * xprt, xdrproc_t xdr_args, void * args_ptr) {
  if (!((*((xprt->xp_auth)->svc_ah_ops->svc_ah_unwrap))(xprt->xp_auth, &(((struct svcudp_data *)(xprt->xp_p2))->su_xdrs), xdr_args, args_ptr))) {
    (void)svcudp_freeargs(xprt, xdr_args, args_ptr);
    return (0);
  }
  return (1);
}

c_fn static bool_t svcudp_freeargs(SVCXPRT * xprt, xdrproc_t xdr_args, void * args_ptr) {
  XDR * xdrs = &((struct svcudp_data *)(xprt->xp_p2))->su_xdrs;
  xdrs->x_op = XDR_FREE;
  return ((*xdr_args)(xdrs, args_ptr));
}

c_fn static void svcudp_destroy(SVCXPRT * xprt) {
  struct svcudp_data * su = ((struct svcudp_data *)(xprt->xp_p2));
  gssrpc_xprt_unregister(xprt);
  if (xprt->xp_sock != ((int)~0))
    (void)close(xprt->xp_sock);
  xprt->xp_sock = ((int)~0);
  if (xprt->xp_auth != ((void *)0)) {
    ((*((xprt->xp_auth)->svc_ah_ops->svc_ah_destroy))(xprt->xp_auth));
    xprt->xp_auth = ((void *)0);
  }
  if ((&(su->su_xdrs))->x_ops->x_destroy)
    (*(&(su->su_xdrs))->x_ops->x_destroy)(&(su->su_xdrs));
  cache_destroy(xprt);
  free(((xprt)->xp_p1));
  free((caddr_t)su);
  free((caddr_t)xprt);
}

c_fwd struct cache_node;

c_typedef struct cache_node * cache_ptr;

c_struct cache_node {
  uint32_t cache_xid;
  rpcproc_t cache_proc;
  rpcvers_t cache_vers;
  rpcprog_t cache_prog;
  struct sockaddr_in cache_addr;
  char * cache_reply;
  uint32_t cache_replylen;
  cache_ptr cache_next;
};

c_struct udp_cache {
  uint32_t uc_size;
  cache_ptr * uc_entries;
  cache_ptr * uc_fifo;
  uint32_t uc_nextvictim;
  rpcprog_t uc_prog;
  rpcvers_t uc_vers;
  rpcproc_t uc_proc;
  struct sockaddr_in uc_addr;
};

c_fn int gssrpc_svcudp_enablecache(SVCXPRT * transp, uint32_t size) {
  struct svcudp_data * su = ((struct svcudp_data *)(transp->xp_p2));
  struct udp_cache * uc;
  if (size == 0 || size > 2147483647 / (4 * (sizeof(cache_ptr)))) {
    (void)fprintf(stderr, "%s\x0a", "enablecache: invalid cache size");
    return (0);
  }
  if (su->su_cache != ((void *)0)) {
    (void)fprintf(stderr, "%s\x0a", "enablecache: cache already enabled");
    return (0);
  }
  uc = (struct udp_cache *)malloc((unsigned int)((sizeof(struct udp_cache)) * (1)));
  if (uc == ((void *)0)) {
    (void)fprintf(stderr, "%s\x0a", "enablecache: could not allocate cache");
    return (0);
  }
  uc->uc_size = size;
  uc->uc_nextvictim = 0;
  uc->uc_entries = (cache_ptr *)malloc((unsigned int)((sizeof(cache_ptr)) * (size * 4)));
  if (uc->uc_entries == ((void *)0)) {
    (void)fprintf(stderr, "%s\x0a", "enablecache: could not allocate cache data");
    free((caddr_t)uc);
    return (0);
  }
  memset(uc->uc_entries, 0, (sizeof(cache_ptr)) * (int)(size * 4));
  uc->uc_fifo = (cache_ptr *)malloc((unsigned int)((sizeof(cache_ptr)) * (size)));
  if (uc->uc_fifo == ((void *)0)) {
    (void)fprintf(stderr, "%s\x0a", "enablecache: could not allocate cache fifo");
    free((caddr_t)uc->uc_entries);
    free((caddr_t)uc);
    return (0);
  }
  memset(uc->uc_fifo, 0, (sizeof(cache_ptr)) * (int)(size));
  su->su_cache = (char *)uc;
  return (1);
}

c_fn static void cache_destroy(SVCXPRT * xprt) {
  struct svcudp_data * su = ((struct svcudp_data *)(xprt->xp_p2));
  struct udp_cache * uc = (struct udp_cache *)su->su_cache;
  uint32_t i;
  if (uc == ((void *)0))
    return;
  if (uc->uc_fifo != ((void *)0)) {
    for (i = 0; i < uc->uc_size; i++) {
      if (uc->uc_fifo[i] != ((void *)0)) {
        free(uc->uc_fifo[i]->cache_reply);
        free((caddr_t)uc->uc_fifo[i]);
      }
    }
    free((caddr_t)uc->uc_fifo);
  }
  if (uc->uc_entries != ((void *)0))
    free((caddr_t)uc->uc_entries);
  free((caddr_t)uc);
  su->su_cache = ((void *)0);
}

c_fn static void cache_set(SVCXPRT * xprt, uint32_t replylen) {
  cache_ptr victim;
  cache_ptr * vicp;
  struct svcudp_data * su = ((struct svcudp_data *)(xprt->xp_p2));
  struct udp_cache * uc = (struct udp_cache *)su->su_cache;
  u_int loc;
  char * newbuf;
  victim = uc->uc_fifo[uc->uc_nextvictim];
  if (victim != ((void *)0)) {
    loc = (victim->cache_xid % (4 * ((struct udp_cache *)((struct svcudp_data *)(xprt->xp_p2))->su_cache)->uc_size));
    for (vicp = &uc->uc_entries[loc]; *vicp != ((void *)0) && *vicp != victim; vicp = &(*vicp)->cache_next)
      ;
    if (*vicp == ((void *)0)) {
      (void)fprintf(stderr, "%s\x0a", "cache_set: victim not found");
      return;
    }
    *vicp = victim->cache_next;
    newbuf = victim->cache_reply;
  } else {
    victim = (struct cache_node *)malloc((unsigned int)((sizeof(struct cache_node)) * (1)));
    if (victim == ((void *)0)) {
      (void)fprintf(stderr, "%s\x0a", "cache_set: victim alloc failed");
      return;
    }
    newbuf = malloc(su->su_iosz);
    if (newbuf == ((void *)0)) {
      (void)fprintf(stderr, "%s\x0a", "cache_set: could not allocate new rpc_buffer");
      free(victim);
      return;
    }
  }
  victim->cache_replylen = replylen;
  victim->cache_reply = ((xprt)->xp_p1);
  ((xprt)->xp_p1) = newbuf;
  gssrpc_xdrmem_create(&(su->su_xdrs), ((xprt)->xp_p1), su->su_iosz, XDR_ENCODE);
  victim->cache_xid = su->su_xid;
  victim->cache_proc = uc->uc_proc;
  victim->cache_vers = uc->uc_vers;
  victim->cache_prog = uc->uc_prog;
  victim->cache_addr = uc->uc_addr;
  loc = (victim->cache_xid % (4 * ((struct udp_cache *)((struct svcudp_data *)(xprt->xp_p2))->su_cache)->uc_size));
  victim->cache_next = uc->uc_entries[loc];
  uc->uc_entries[loc] = victim;
  uc->uc_fifo[uc->uc_nextvictim++] = victim;
  uc->uc_nextvictim %= uc->uc_size;
}

c_fn static int cache_get(SVCXPRT * xprt, struct rpc_msg * msg, char * * replyp, uint32_t * replylenp) {
  u_int loc;
  cache_ptr ent;
  struct svcudp_data * su = ((struct svcudp_data *)(xprt->xp_p2));
  struct udp_cache * uc = su->su_cache;
  loc = (su->su_xid % (4 * ((struct udp_cache *)((struct svcudp_data *)(xprt->xp_p2))->su_cache)->uc_size));
  for (ent = uc->uc_entries[loc]; ent != ((void *)0); ent = ent->cache_next) {
    if (ent->cache_xid == su->su_xid && ent->cache_proc == uc->uc_proc && ent->cache_vers == uc->uc_vers && ent->cache_prog == uc->uc_prog && (memcmp((char *)&ent->cache_addr, (char *)&uc->uc_addr, (sizeof((ent->cache_addr)))) == 0)) {
      *replyp = ent->cache_reply;
      *replylenp = ent->cache_replylen;
      return (1);
    }
  }
  uc->uc_proc = msg->ru.RM_cmb.cb_proc;
  uc->uc_vers = msg->ru.RM_cmb.cb_vers;
  uc->uc_prog = msg->ru.RM_cmb.cb_prog;
  uc->uc_addr = xprt->xp_raddr;
  return (0);
}

c_tu_end sourceTU

end Krb5.LibRpc.SvcUdp
