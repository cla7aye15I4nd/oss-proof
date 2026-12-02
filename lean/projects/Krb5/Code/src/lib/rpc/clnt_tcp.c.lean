import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.ClntTcp

open C99

c_tu_begin sourceTU "src/lib/rpc/clnt_tcp.c"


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

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

c_pp "extern __pid_t getpid(void) __attribute__((nothrow));"
c_proto extern __pid_t getpid(void);

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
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

c_pp "extern int getpeername(int, struct sockaddr *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getpeername(int __fd, struct sockaddr * __addr, socklen_t * __len);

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

c_proto extern void gssrpc_xdrrec_create(XDR * xdrs, u_int arg1, u_int arg2, caddr_t arg3, int (*arg4)(caddr_t, caddr_t, int), int (*arg5)(caddr_t, caddr_t, int));

c_proto extern bool_t gssrpc_xdrrec_endofrecord(XDR * arg0, bool_t arg1);

c_proto extern bool_t gssrpc_xdrrec_skiprecord(XDR * xdrs);

c_proto extern void gssrpc_xdr_free(xdrproc_t arg0, void * arg1);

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

c_proto extern CLIENT * gssrpc_clnttcp_create(struct sockaddr_in * arg0, rpcprog_t arg1, rpcvers_t arg2, int * arg3, u_int arg4, u_int arg5);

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

c_proto static enum clnt_stat clnttcp_call(CLIENT * arg0, rpcproc_t arg1, xdrproc_t arg2, void * arg3, xdrproc_t arg4, void * arg5, struct timeval arg6);

c_proto static void clnttcp_abort(CLIENT * arg0);

c_proto static void clnttcp_geterr(CLIENT * arg0, struct rpc_err * arg1);

c_proto static bool_t clnttcp_freeres(CLIENT * arg0, xdrproc_t arg1, void * arg2);

c_proto static bool_t clnttcp_control(CLIENT * arg0, int arg1, void * arg2);

c_proto static void clnttcp_destroy(CLIENT * arg0);

c_global static struct clnt_ops tcp_ops = { clnttcp_call, clnttcp_abort, clnttcp_geterr, clnttcp_freeres, clnttcp_destroy, clnttcp_control };

c_struct ct_data {
  int ct_sock;
  bool_t ct_closeit;
  struct timeval ct_wait;
  bool_t ct_waitset;
  struct sockaddr_in ct_addr;
  struct rpc_err ct_error;
  union {
    char ct_mcall[24];
    uint32_t ct_mcalli;
  } ct_u;
  u_int ct_mpos;
  XDR ct_xdrs;
};

c_proto static int readtcp(char * arg0, caddr_t arg1, int arg2);

c_proto static int writetcp(char * arg0, caddr_t arg1, int arg2);

c_fn CLIENT * gssrpc_clnttcp_create(struct sockaddr_in * raddr, rpcprog_t prog, rpcvers_t vers, int * sockp, u_int sendsz, u_int recvsz) {
  CLIENT * h;
  struct ct_data * ct = 0;
  struct timeval now;
  struct rpc_msg call_msg;
  h = (CLIENT *)malloc((sizeof((*h))));
  if (h == ((void *)0)) {
    (void)fprintf(stderr, "clnttcp_create: out of memory\x0a");
    gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
    gssrpc_rpc_createrr.cf_error.ru.RE_errno = (*__errno_location());
    goto fooy;
  }
  ct = (struct ct_data *)malloc((sizeof((*ct))));
  if (ct == ((void *)0)) {
    (void)fprintf(stderr, "clnttcp_create: out of memory\x0a");
    gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
    gssrpc_rpc_createrr.cf_error.ru.RE_errno = (*__errno_location());
    goto fooy;
  }
  if (raddr != ((void *)0) && raddr->sin_port == 0) {
    u_short port;
    if ((port = gssrpc_pmap_getport(raddr, prog, vers, IPPROTO_TCP)) == 0) {
      free((caddr_t)ct);
      free((caddr_t)h);
      return ((CLIENT *)((void *)0));
    }
    raddr->sin_port = __bswap_16(port);
  }
  if (*sockp < 0) {
    *sockp = socket(2, SOCK_STREAM, IPPROTO_TCP);
    (void)gssrpc_bindresvport_sa(*sockp, ((void *)0));
    if (*sockp < 0 || raddr == ((void *)0) || connect(*sockp, (struct sockaddr *)raddr, (sizeof((*raddr)))) < 0) {
      gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
      gssrpc_rpc_createrr.cf_error.ru.RE_errno = (*__errno_location());
      (void)close(*sockp);
      goto fooy;
    }
    ct->ct_closeit = (1);
  } else {
    ct->ct_closeit = (0);
  }
  ct->ct_sock = *sockp;
  ct->ct_wait.tv_usec = 0;
  ct->ct_waitset = (0);
  if (raddr == ((void *)0)) {
    struct sockaddr_in sin;
    socklen_t len = (sizeof((sin)));
    int ret = getpeername(ct->ct_sock, (struct sockaddr *)&sin, &len);
    if (ret == 0 && len == (sizeof((sin))) && sin.sin_family == 2)
      ct->ct_addr = sin;
    else
      memset(&ct->ct_addr, 0, (sizeof((ct->ct_addr))));
  } else
    ct->ct_addr = *raddr;
  (void)gettimeofday(&now, (struct timezone *)0);
  call_msg.rm_xid = getpid() ^ now.tv_sec ^ now.tv_usec;
  call_msg.rm_direction = CALL;
  call_msg.ru.RM_cmb.cb_rpcvers = ((uint32_t)2);
  call_msg.ru.RM_cmb.cb_prog = prog;
  call_msg.ru.RM_cmb.cb_vers = vers;
  gssrpc_xdrmem_create(&(ct->ct_xdrs), ct->ct_u.ct_mcall, 24, XDR_ENCODE);
  if (!gssrpc_xdr_callhdr(&(ct->ct_xdrs), &call_msg)) {
    if (ct->ct_closeit)
      (void)close(*sockp);
    goto fooy;
  }
  ct->ct_mpos = (*(&(ct->ct_xdrs))->x_ops->x_getpostn)(&(ct->ct_xdrs));
  if ((&(ct->ct_xdrs))->x_ops->x_destroy)
    (*(&(ct->ct_xdrs))->x_ops->x_destroy)(&(ct->ct_xdrs));
  gssrpc_xdrrec_create(&(ct->ct_xdrs), sendsz, recvsz, (caddr_t)ct, readtcp, writetcp);
  h->cl_ops = &tcp_ops;
  h->cl_private = (caddr_t)ct;
  h->cl_auth = gssrpc_authnone_create();
  return (h);
  fooy:
  free((caddr_t)ct);
  free((caddr_t)h);
  return ((CLIENT *)((void *)0));
}

c_fn static enum clnt_stat clnttcp_call(CLIENT * h, rpcproc_t proc, xdrproc_t xdr_args, void * args_ptr, xdrproc_t xdr_results, void * results_ptr, struct timeval timeout) {
  struct ct_data * ct = h->cl_private;
  XDR * xdrs = &ct->ct_xdrs;
  struct rpc_msg reply_msg = { 0, 0, { 0 } };
  uint32_t x_id;
  uint32_t * msg_x_id = &ct->ct_u.ct_mcalli;
  bool_t shipnow;
  int refreshes = 2;
  long procl = proc;
  if (!ct->ct_waitset) {
    ct->ct_wait = timeout;
  }
  shipnow = (xdr_results == (xdrproc_t)0 && timeout.tv_sec == 0 && timeout.tv_usec == 0) ? (0) : (1);
  call_again:
  xdrs->x_op = XDR_ENCODE;
  ct->ct_error.re_status = RPC_SUCCESS;
  x_id = __bswap_32(.-(*msg_x_id));
  if ((!(*(xdrs)->x_ops->x_putbytes)(xdrs, ct->ct_u.ct_mcall, ct->ct_mpos)) || (!(*(xdrs)->x_ops->x_putlong)(xdrs, &procl)) || (!((*((h->cl_auth)->ah_ops->ah_marshal))(h->cl_auth, xdrs))) || (!((*((h->cl_auth)->ah_ops->ah_wrap))(h->cl_auth, xdrs, xdr_args, args_ptr)))) {
    if (ct->ct_error.re_status == RPC_SUCCESS)
      ct->ct_error.re_status = RPC_CANTENCODEARGS;
    (void)gssrpc_xdrrec_endofrecord(xdrs, (1));
    return (ct->ct_error.re_status);
  }
  if (!gssrpc_xdrrec_endofrecord(xdrs, shipnow))
    return (ct->ct_error.re_status = RPC_CANTSEND);
  if (!shipnow)
    return (RPC_SUCCESS);
  if (timeout.tv_sec == 0 && timeout.tv_usec == 0) {
    return (ct->ct_error.re_status = RPC_TIMEDOUT);
  }
  xdrs->x_op = XDR_DECODE;
  while ((1)) {
    if (reply_msg.ru.RM_rmb.rp_stat == MSG_ACCEPTED) {
      gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_opaque_auth, &reply_msg.ru.RM_rmb.ru.RP_ar.ar_verf);
    }
    reply_msg.ru.RM_rmb.ru.RP_ar.ar_verf = gssrpc__null_auth;
    reply_msg.ru.RM_rmb.ru.RP_ar.ru.AR_results.where = ((void *)0);
    reply_msg.ru.RM_rmb.ru.RP_ar.ru.AR_results.proc = gssrpc_xdr_void;
    if (!gssrpc_xdrrec_skiprecord(xdrs))
      return (ct->ct_error.re_status);
    if (!gssrpc_xdr_replymsg(xdrs, &reply_msg)) {
      enum xdr_op op = xdrs->x_op;
      xdrs->x_op = XDR_FREE;
      gssrpc_xdr_replymsg(xdrs, &reply_msg);
      xdrs->x_op = op;
      if (ct->ct_error.re_status == RPC_SUCCESS)
        continue;
      return (ct->ct_error.re_status);
    }
    if (reply_msg.rm_xid == x_id)
      break;
  }
  gssrpc__seterr_reply(&reply_msg, &(ct->ct_error));
  if (ct->ct_error.re_status == RPC_SUCCESS) {
    if (!((*((h->cl_auth)->ah_ops->ah_validate))((h->cl_auth), &reply_msg.ru.RM_rmb.ru.RP_ar.ar_verf))) {
      ct->ct_error.re_status = RPC_AUTHERROR;
      ct->ct_error.ru.RE_why = AUTH_INVALIDRESP;
    } else
      if (!((*((h->cl_auth)->ah_ops->ah_unwrap))(h->cl_auth, xdrs, xdr_results, results_ptr))) {
        if (ct->ct_error.re_status == RPC_SUCCESS)
          ct->ct_error.re_status = RPC_CANTDECODERES;
      }
  } else {
    if (refreshes.- && ((*((h->cl_auth)->ah_ops->ah_refresh))(h->cl_auth, &reply_msg)))
      goto call_again;
  }
  if ((reply_msg.ru.RM_rmb.rp_stat == MSG_ACCEPTED) && (reply_msg.ru.RM_rmb.ru.RP_ar.ar_verf.oa_base != ((void *)0))) {
    xdrs->x_op = XDR_FREE;
    (void)gssrpc_xdr_opaque_auth(xdrs, &(reply_msg.ru.RM_rmb.ru.RP_ar.ar_verf));
  }
  return (ct->ct_error.re_status);
}

c_fn static void clnttcp_geterr(CLIENT * h, struct rpc_err * errp) {
  struct ct_data * ct = h->cl_private;
  *errp = ct->ct_error;
}

c_fn static bool_t clnttcp_freeres(CLIENT * cl, xdrproc_t xdr_res, void * res_ptr) {
  struct ct_data * ct = cl->cl_private;
  XDR * xdrs = &ct->ct_xdrs;
  xdrs->x_op = XDR_FREE;
  return ((*xdr_res)(xdrs, res_ptr));
}

c_fn static void clnttcp_abort(CLIENT * cl) {
}

c_fn static bool_t clnttcp_control(CLIENT * cl, int request, void * info) {
  struct ct_data * ct = cl->cl_private;
  socklen_t len;
  switch (request) {
  case 1:
    ct->ct_wait = *(struct timeval *)info;
  ct->ct_waitset = (1);
  break;
  case 2:
    *(struct timeval *)info = ct->ct_wait;
  break;
  case 3:
    *(struct sockaddr_in *)info = ct->ct_addr;
  break;
  case 6:
    len = (sizeof(struct sockaddr));
  if (getsockname(ct->ct_sock, (struct sockaddr *)info, &len) < 0)
    return (0);
  else
    return (1);
  default:
    return ((0));
  }
  return ((1));
}

c_fn static void clnttcp_destroy(CLIENT * h) {
  struct ct_data * ct = h->cl_private;
  if (ct->ct_closeit)
    (void)close(ct->ct_sock);
  if ((&(ct->ct_xdrs))->x_ops->x_destroy)
    (*(&(ct->ct_xdrs))->x_ops->x_destroy)(&(ct->ct_xdrs));
  free((caddr_t)ct);
  free((caddr_t)h);
}

c_fn static int readtcp(char * ctptr, caddr_t buf, int len) {
  struct ct_data * ct = (void *)ctptr;
  struct timeval tout;
  fd_set mask;
  fd_set readfds;
  if (len == 0)
    return (0);
  do {
    unsigned int __i;
    fd_set * __arr = (&mask);
    for (__i = 0; __i < (sizeof(fd_set)) / (sizeof(__fd_mask)); ++__i)
      ((__arr)->__fds_bits)[__i] = 0;
  } while (0);
  ((void)(((&mask)->__fds_bits)[((ct->ct_sock) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((ct->ct_sock) % (8 * (int)(sizeof(__fd_mask))))))));
  while ((1)) {
    readfds = mask;
    tout = ct->ct_wait;
    switch (select(gssrpc__rpc_dtablesize(), &readfds, (fd_set *)((void *)0), (fd_set *)((void *)0), &tout)) {
    case 0:
      ct->ct_error.re_status = RPC_TIMEDOUT;
    return (-1);
    case -1:
      if ((*__errno_location()) == 4)
        continue;
    ct->ct_error.re_status = RPC_CANTRECV;
    ct->ct_error.ru.RE_errno = (*__errno_location());
    return (-1);
    }
    break;
  }
  switch (len = read(ct->ct_sock, buf, (size_t)len)) {
  case 0:
    ct->ct_error.ru.RE_errno = 104;
  ct->ct_error.re_status = RPC_CANTRECV;
  len = -1;
  break;
  case -1:
    ct->ct_error.ru.RE_errno = (*__errno_location());
  ct->ct_error.re_status = RPC_CANTRECV;
  break;
  }
  return (len);
}

c_fn static int writetcp(char * ctptr, caddr_t buf, int len) {
  struct ct_data * ct = (struct ct_data *)(void *)ctptr;
  int i;
  int cnt;
  for (cnt = len; cnt > 0; cnt -= i, buf += i) {
    if ((i = write(ct->ct_sock, buf, (size_t)cnt)) == -1) {
      ct->ct_error.ru.RE_errno = (*__errno_location());
      ct->ct_error.re_status = RPC_CANTSEND;
      return (-1);
    }
  }
  return (len);
}

c_tu_end sourceTU

end Krb5.LibRpc.ClntTcp
