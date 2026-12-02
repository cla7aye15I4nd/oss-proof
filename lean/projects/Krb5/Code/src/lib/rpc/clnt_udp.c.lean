import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.ClntUdp

open C99

c_tu_begin sourceTU "src/lib/rpc/clnt_udp.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __u_short;

c_typedef unsigned int __u_int;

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

c_typedef __ssize_t ssize_t;

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_typedef __socklen_t socklen_t;

c_proto extern int close(int __fd);

c_pp "extern __pid_t getpid(void) __attribute__((nothrow));"
c_proto extern __pid_t getpid(void);

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef long __fd_mask;

c_typedef struct {
  __fd_mask __fds_bits[16];
} fd_set;

c_proto extern int select(int __nfds, fd_set * __readfds, fd_set * __writefds, fd_set * __exceptfds, struct timeval * __timeout);

c_struct timezone {
  int tz_minuteswest;
  int tz_dsttime;
};

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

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

c_enum {
  MSG_OOB = 1,
  MSG_PEEK = 2,
  MSG_DONTROUTE = 4,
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

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

c_pp "extern int getsockname(int, struct sockaddr *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockname(int __fd, struct sockaddr * __addr, socklen_t * __len);

c_proto extern int connect(int __fd, const struct sockaddr * __addr, socklen_t __len);

c_proto extern ssize_t send(int __fd, const void * __buf, size_t __n, int __flags);

c_proto extern ssize_t recvfrom(int __fd, void * __buf, size_t __n, int __flags, struct sockaddr * __addr, socklen_t * __addr_len);

c_proto extern ssize_t sendmsg(int __fd, const struct msghdr * __message, int __flags);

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

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef uint32_t rpcprog_t;

c_typedef uint32_t rpcvers_t;

c_typedef uint32_t rpcprot_t;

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

c_proto extern AUTH * gssrpc_authnone_create(void);

c_proto extern bool_t gssrpc_xdr_opaque_auth(XDR * arg0, struct opaque_auth * arg1);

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

c_proto extern CLIENT * gssrpc_clntudp_bufcreate(struct sockaddr_in * arg0, rpcprog_t arg1, rpcvers_t arg2, struct timeval arg3, int * arg4, u_int arg5, u_int arg6);

c_struct gssrpc_rpc_createrr {
  enum clnt_stat cf_stat;
  struct rpc_err cf_error;
};

c_global extern struct gssrpc_rpc_createrr gssrpc_rpc_createrr;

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

c_proto extern bool_t gssrpc_xdr_callhdr(XDR * arg0, struct rpc_msg * arg1);

c_proto extern bool_t gssrpc_xdr_replymsg(XDR * arg0, struct rpc_msg * arg1);

c_proto extern void gssrpc__seterr_reply(struct rpc_msg * arg0, struct rpc_err * arg1);

c_proto extern int gssrpc_bindresvport_sa(int arg0, struct sockaddr * arg1);

c_proto extern int gssrpc__rpc_dtablesize(void);

c_pp "extern int ioctl(int, unsigned long, ...) __attribute__((nothrow));"
c_proto extern int ioctl(int __fd, unsigned long __request, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto extern u_short gssrpc_pmap_getport(struct sockaddr_in * arg0, rpcprog_t arg1, rpcvers_t arg2, rpcprot_t arg3);

c_typedef struct iovec sg_buf;

c_fn static inline int socket_connect(int fd, const struct sockaddr * addr, socklen_t addrlen) {
  int st;
  st = connect(fd, addr, addrlen);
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

c_proto static enum clnt_stat clntudp_call(CLIENT * arg0, rpcproc_t arg1, xdrproc_t arg2, void * arg3, xdrproc_t arg4, void * arg5, struct timeval arg6);

c_proto static void clntudp_abort(CLIENT * arg0);

c_proto static void clntudp_geterr(CLIENT * arg0, struct rpc_err * arg1);

c_proto static bool_t clntudp_freeres(CLIENT * arg0, xdrproc_t arg1, void * arg2);

c_proto static bool_t clntudp_control(CLIENT * arg0, int arg1, void * arg2);

c_proto static void clntudp_destroy(CLIENT * arg0);

c_global static struct clnt_ops udp_ops = { clntudp_call, clntudp_abort, clntudp_geterr, clntudp_freeres, clntudp_destroy, clntudp_control };

c_struct cu_data {
  int cu_sock;
  bool_t cu_closeit;
  struct sockaddr_in cu_raddr;
  int cu_rlen;
  struct sockaddr_in cu_laddr;
  socklen_t cu_llen;
  struct timeval cu_wait;
  struct timeval cu_total;
  struct rpc_err cu_error;
  XDR cu_outxdrs;
  u_int cu_xdrpos;
  u_int cu_sendsz;
  char * cu_outbuf;
  u_int cu_recvsz;
  char cu_inbuf[1];
};

c_fn CLIENT * gssrpc_clntudp_bufcreate(struct sockaddr_in * raddr, rpcprog_t program, rpcvers_t version, struct timeval wait, int * sockp, u_int sendsz, u_int recvsz) {
  CLIENT * cl;
  struct cu_data * cu = 0;
  struct timeval now;
  struct rpc_msg call_msg;
  cl = (CLIENT *)malloc((sizeof(CLIENT)));
  if (cl == ((void *)0)) {
    (void)fprintf(stderr, "clntudp_create: out of memory\x0a");
    gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
    gssrpc_rpc_createrr.cf_error.ru.RE_errno = (*__errno_location());
    goto fooy;
  }
  sendsz = ((sendsz + 3) / 4) * 4;
  recvsz = ((recvsz + 3) / 4) * 4;
  cu = (struct cu_data *)malloc((sizeof((*cu))) + sendsz + recvsz);
  if (cu == ((void *)0)) {
    (void)fprintf(stderr, "clntudp_create: out of memory\x0a");
    gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
    gssrpc_rpc_createrr.cf_error.ru.RE_errno = (*__errno_location());
    goto fooy;
  }
  cu->cu_outbuf = &cu->cu_inbuf[recvsz];
  (void)gettimeofday(&now, (struct timezone *)0);
  if (raddr->sin_port == 0) {
    u_short port;
    if ((port = gssrpc_pmap_getport(raddr, program, version, IPPROTO_UDP)) == 0) {
      goto fooy;
    }
    raddr->sin_port = __bswap_16(port);
  }
  cl->cl_ops = &udp_ops;
  cl->cl_private = (caddr_t)cu;
  cu->cu_raddr = *raddr;
  cu->cu_rlen = (sizeof((cu->cu_raddr)));
  cu->cu_wait = wait;
  cu->cu_total.tv_sec = -1;
  cu->cu_total.tv_usec = -1;
  cu->cu_sendsz = sendsz;
  cu->cu_recvsz = recvsz;
  call_msg.rm_xid = getpid() ^ now.tv_sec ^ now.tv_usec;
  call_msg.rm_direction = CALL;
  call_msg.ru.RM_cmb.cb_rpcvers = ((uint32_t)2);
  call_msg.ru.RM_cmb.cb_prog = program;
  call_msg.ru.RM_cmb.cb_vers = version;
  gssrpc_xdrmem_create(&(cu->cu_outxdrs), cu->cu_outbuf, sendsz, XDR_ENCODE);
  if (!gssrpc_xdr_callhdr(&(cu->cu_outxdrs), &call_msg)) {
    goto fooy;
  }
  cu->cu_xdrpos = (*(&(cu->cu_outxdrs))->x_ops->x_getpostn)(&(cu->cu_outxdrs));
  if (*sockp < 0) {
    int dontblock = 1;
    *sockp = socket(2, SOCK_DGRAM, IPPROTO_UDP);
    if (*sockp < 0) {
      gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
      gssrpc_rpc_createrr.cf_error.ru.RE_errno = (*__errno_location());
      goto fooy;
    }
    (void)gssrpc_bindresvport_sa(*sockp, ((void *)0));
    (void)ioctl(*sockp, 21537, (char *)&dontblock);
    cu->cu_closeit = (1);
  } else {
    cu->cu_closeit = (0);
  }
  if (connect(*sockp, (struct sockaddr *)raddr, (sizeof((*raddr)))) < 0)
    goto fooy;
  cu->cu_llen = (sizeof((cu->cu_laddr)));
  if (getsockname(*sockp, (struct sockaddr *)&cu->cu_laddr, &cu->cu_llen) < 0)
    goto fooy;
  cu->cu_sock = *sockp;
  cl->cl_auth = gssrpc_authnone_create();
  return (cl);
  fooy:
  if (cu)
    free((caddr_t)cu);
  if (cl)
    free((caddr_t)cl);
  return ((CLIENT *)((void *)0));
}

c_fn CLIENT * gssrpc_clntudp_create(struct sockaddr_in * raddr, rpcprog_t program, rpcvers_t version, struct timeval wait, int * sockp) {
  return (gssrpc_clntudp_bufcreate(raddr, program, version, wait, sockp, 8800, 8800));
}

c_fn static enum clnt_stat clntudp_call(CLIENT * cl, rpcproc_t proc, xdrproc_t xargs, void * argsp, xdrproc_t xresults, void * resultsp, struct timeval utimeout) {
  struct cu_data * cu = (struct cu_data *)cl->cl_private;
  XDR * xdrs;
  int outlen;
  ssize_t inlen;
  socklen_t fromlen;
  fd_set readfds;
  fd_set mask;
  struct sockaddr_in from;
  struct rpc_msg reply_msg;
  XDR reply_xdrs;
  struct timeval time_waited;
  struct timeval seltimeout;
  bool_t ok;
  int nrefreshes = 2;
  struct timeval timeout;
  long procl = proc;
  if (cu->cu_total.tv_usec == -1) {
    timeout = utimeout;
  } else {
    timeout = cu->cu_total;
  }
  time_waited.tv_sec = 0;
  time_waited.tv_usec = 0;
  call_again:
  xdrs = &(cu->cu_outxdrs);
  xdrs->x_op = XDR_ENCODE;
  (*(xdrs)->x_ops->x_setpostn)(xdrs, cu->cu_xdrpos);
  (*(uint32_t *)(void *)(cu->cu_outbuf))++;
  if ((!(*(xdrs)->x_ops->x_putlong)(xdrs, &procl)) || (!((*((cl->cl_auth)->ah_ops->ah_marshal))(cl->cl_auth, xdrs))) || (!((*((cl->cl_auth)->ah_ops->ah_wrap))(cl->cl_auth, xdrs, xargs, argsp))))
    return (cu->cu_error.re_status = RPC_CANTENCODEARGS);
  outlen = (int)(*(xdrs)->x_ops->x_getpostn)(xdrs);
  send_again:
  if (send(cu->cu_sock, cu->cu_outbuf, (u_int)outlen, 0) != outlen) {
    cu->cu_error.ru.RE_errno = (*__errno_location());
    return (cu->cu_error.re_status = RPC_CANTSEND);
  }
  if (timeout.tv_sec == 0 && timeout.tv_usec == 0) {
    return (cu->cu_error.re_status = RPC_TIMEDOUT);
  }
  reply_msg.ru.RM_rmb.ru.RP_ar.ar_verf = gssrpc__null_auth;
  reply_msg.ru.RM_rmb.ru.RP_ar.ru.AR_results.where = ((void *)0);
  reply_msg.ru.RM_rmb.ru.RP_ar.ru.AR_results.proc = gssrpc_xdr_void;
  do {
    unsigned int __i;
    fd_set * __arr = (&mask);
    for (__i = 0; __i < (sizeof(fd_set)) / (sizeof(__fd_mask)); ++__i)
      ((__arr)->__fds_bits)[__i] = 0;
  } while (0);
  ((void)(((&mask)->__fds_bits)[((cu->cu_sock) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((cu->cu_sock) % (8 * (int)(sizeof(__fd_mask))))))));
  for (; ; ) {
    readfds = mask;
    seltimeout = cu->cu_wait;
    switch (select(gssrpc__rpc_dtablesize(), &readfds, (fd_set *)((void *)0), (fd_set *)((void *)0), &seltimeout)) {
    case 0:
      time_waited.tv_sec += cu->cu_wait.tv_sec;
    time_waited.tv_usec += cu->cu_wait.tv_usec;
    while (time_waited.tv_usec >= 1000000) {
      time_waited.tv_sec++;
      time_waited.tv_usec -= 1000000;
    }
    if ((time_waited.tv_sec < timeout.tv_sec) || ((time_waited.tv_sec == timeout.tv_sec) && (time_waited.tv_usec < timeout.tv_usec)))
      goto send_again;
    return (cu->cu_error.re_status = RPC_TIMEDOUT);
    case -1:
      if ((*__errno_location()) == 4)
        continue;
    cu->cu_error.ru.RE_errno = (*__errno_location());
    return (cu->cu_error.re_status = RPC_CANTRECV);
    }
    do {
      fromlen = (sizeof(struct sockaddr));
      inlen = recvfrom(cu->cu_sock, cu->cu_inbuf, cu->cu_recvsz, 0, (struct sockaddr *)&from, &fromlen);
    } while (inlen < 0 && (*__errno_location()) == 4);
    if (inlen < 0) {
      if ((*__errno_location()) == 11)
        continue;
      cu->cu_error.ru.RE_errno = (*__errno_location());
      return (cu->cu_error.re_status = RPC_CANTRECV);
    }
    if ((size_t)inlen < (sizeof(uint32_t)))
      continue;
    if (*((uint32_t *)(void *)(cu->cu_inbuf)) != *((uint32_t *)(void *)(cu->cu_outbuf)))
      continue;
    break;
  }
  gssrpc_xdrmem_create(&reply_xdrs, cu->cu_inbuf, (u_int)inlen, XDR_DECODE);
  ok = gssrpc_xdr_replymsg(&reply_xdrs, &reply_msg);
  if (ok) {
    gssrpc__seterr_reply(&reply_msg, &(cu->cu_error));
    if (cu->cu_error.re_status == RPC_SUCCESS) {
      if (!((*((cl->cl_auth)->ah_ops->ah_validate))((cl->cl_auth), &reply_msg.ru.RM_rmb.ru.RP_ar.ar_verf))) {
        cu->cu_error.re_status = RPC_AUTHERROR;
        cu->cu_error.ru.RE_why = AUTH_INVALIDRESP;
      } else
        if (!((*((cl->cl_auth)->ah_ops->ah_unwrap))(cl->cl_auth, &reply_xdrs, xresults, resultsp))) {
          if (cu->cu_error.re_status == RPC_SUCCESS)
            cu->cu_error.re_status = RPC_CANTDECODERES;
        }
    } else {
      if (nrefreshes > 0 && ((*((cl->cl_auth)->ah_ops->ah_refresh))(cl->cl_auth, &reply_msg))) {
        nrefreshes.-;
        goto call_again;
      }
    }
    if ((reply_msg.ru.RM_rmb.rp_stat == MSG_ACCEPTED) && (reply_msg.ru.RM_rmb.ru.RP_ar.ar_verf.oa_base != ((void *)0))) {
      xdrs->x_op = XDR_FREE;
      (void)gssrpc_xdr_opaque_auth(xdrs, &(reply_msg.ru.RM_rmb.ru.RP_ar.ar_verf));
    }
  } else {
    enum xdr_op op = reply_xdrs.x_op;
    reply_xdrs.x_op = XDR_FREE;
    gssrpc_xdr_replymsg(&reply_xdrs, &reply_msg);
    reply_xdrs.x_op = op;
    cu->cu_error.re_status = RPC_CANTDECODERES;
  }
  return (cu->cu_error.re_status);
}

c_fn static void clntudp_geterr(CLIENT * cl, struct rpc_err * errp) {
  struct cu_data * cu = (struct cu_data *)cl->cl_private;
  *errp = cu->cu_error;
}

c_fn static bool_t clntudp_freeres(CLIENT * cl, xdrproc_t xdr_res, void * res_ptr) {
  struct cu_data * cu = cl->cl_private;
  XDR * xdrs = &cu->cu_outxdrs;
  xdrs->x_op = XDR_FREE;
  return ((*xdr_res)(xdrs, res_ptr));
}

c_fn static void clntudp_abort(CLIENT * h) {
}

c_fn static bool_t clntudp_control(CLIENT * cl, int request, void * info) {
  struct cu_data * cu = cl->cl_private;
  switch (request) {
  case 1:
    cu->cu_total = *(struct timeval *)info;
  break;
  case 2:
    *(struct timeval *)info = cu->cu_total;
  break;
  case 4:
    cu->cu_wait = *(struct timeval *)info;
  break;
  case 5:
    *(struct timeval *)info = cu->cu_wait;
  break;
  case 3:
    *(struct sockaddr_in *)info = cu->cu_raddr;
  break;
  case 6:
    *(struct sockaddr_in *)info = cu->cu_laddr;
  break;
  default:
    return ((0));
  }
  return ((1));
}

c_fn static void clntudp_destroy(CLIENT * cl) {
  struct cu_data * cu = (struct cu_data *)cl->cl_private;
  if (cu->cu_closeit)
    (void)close(cu->cu_sock);
  if ((&(cu->cu_outxdrs))->x_ops->x_destroy)
    (*(&(cu->cu_outxdrs))->x_ops->x_destroy)(&(cu->cu_outxdrs));
  free((caddr_t)cu);
  free((caddr_t)cl);
}

c_tu_end sourceTU

end Krb5.LibRpc.ClntUdp
