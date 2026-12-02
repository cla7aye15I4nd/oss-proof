import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.ClntSimple

open C99

c_tu_begin sourceTU "src/lib/rpc/clnt_simple.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __u_int;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef long __ssize_t;

c_typedef char * __caddr_t;

c_typedef unsigned int __socklen_t;

c_typedef __ssize_t ssize_t;

c_typedef __socklen_t socklen_t;

c_proto extern int close(int __fd);

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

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

c_proto extern int connect(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_proto extern ssize_t sendmsg(int __fd, const struct msghdr * __message, int __flags);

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

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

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

c_proto extern int gssrpc_callrpc(char * arg0, rpcprog_t arg1, rpcvers_t arg2, rpcproc_t arg3, xdrproc_t arg4, char * arg5, xdrproc_t arg6, char * arg7);

c_struct hostent {
  char * h_name;
  char * * h_aliases;
  int h_addrtype;
  int h_length;
  char * * h_addr_list;
};

c_proto extern struct hostent * gethostbyname(const char * __name);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_struct callrpc_private {
  CLIENT * client;
  int socket;
  rpcprog_t oldprognum;
  rpcvers_t oldversnum;
  int valid;
  char * oldhost;
};

c_global static struct callrpc_private * callrpc_private;

c_fn int gssrpc_callrpc(char * host, rpcprog_t prognum, rpcvers_t versnum, rpcproc_t procnum, xdrproc_t inproc, char * in, xdrproc_t outproc, char * out) {
  struct callrpc_private * crp = callrpc_private;
  struct sockaddr_in server_addr;
  enum clnt_stat clnt_stat;
  struct hostent * hp;
  struct timeval timeout;
  struct timeval tottimeout;
  if (crp == 0) {
    crp = (struct callrpc_private *)calloc(1, (sizeof((*crp))));
    if (crp == 0)
      return (0);
    callrpc_private = crp;
  }
  if (crp->oldhost == ((void *)0)) {
    crp->oldhost = malloc(256);
    if (crp->oldhost == 0)
      return 0;
    crp->oldhost[0] = 0;
    crp->socket = -1;
  }
  if (crp->valid && crp->oldprognum == prognum && crp->oldversnum == versnum && strcmp(crp->oldhost, host) == 0) {
  } else {
    crp->valid = 0;
    (void)close(crp->socket);
    crp->socket = -1;
    if (crp->client) {
      ((*(crp->client)->cl_ops->cl_destroy)(crp->client));
      crp->client = ((void *)0);
    }
    if ((hp = gethostbyname(host)) == ((void *)0))
      return ((int)RPC_UNKNOWNHOST);
    timeout.tv_usec = 0;
    timeout.tv_sec = 5;
    memset(&server_addr, 0, (sizeof((server_addr))));
    memmove((char *)&server_addr.sin_addr, hp->h_addr_list[0], (sizeof((server_addr.sin_addr))));
    server_addr.sin_family = 2;
    server_addr.sin_port = 0;
    if ((crp->client = gssrpc_clntudp_create(&server_addr, prognum, versnum, timeout, &crp->socket)) == ((void *)0))
      return ((int)gssrpc_rpc_createrr.cf_stat);
    crp->valid = 1;
    crp->oldprognum = prognum;
    crp->oldversnum = versnum;
    (void)strncpy(crp->oldhost, host, 255);
    crp->oldhost[255] = '\x00';
  }
  tottimeout.tv_sec = 25;
  tottimeout.tv_usec = 0;
  clnt_stat = ((*(crp->client)->cl_ops->cl_call)(crp->client, procnum, inproc, in, outproc, out, tottimeout));
  if (clnt_stat != RPC_SUCCESS)
    crp->valid = 0;
  return ((int)clnt_stat);
}

c_tu_end sourceTU

end Krb5.LibRpc.ClntSimple
