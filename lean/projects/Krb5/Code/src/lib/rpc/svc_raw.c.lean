import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.SvcRaw

open C99

c_tu_begin sourceTU "src/lib/rpc/svc_raw.c"


c_typedef unsigned short __u_short;

c_typedef unsigned int __u_int;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef unsigned short sa_family_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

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

c_proto extern SVCXPRT * gssrpc_svcraw_create(void);

c_struct svcraw_private {
  char _raw_buf[8800];
  SVCXPRT server;
  XDR xdr_stream;
  char verf_body[400];
};

c_global static struct svcraw_private * svcraw_private;

c_proto static bool_t svcraw_recv(SVCXPRT * arg0, struct rpc_msg * arg1);

c_proto static enum xprt_stat svcraw_stat(SVCXPRT * arg0);

c_proto static bool_t svcraw_getargs(SVCXPRT * arg0, xdrproc_t arg1, void * arg2);

c_proto static bool_t svcraw_reply(SVCXPRT * arg0, struct rpc_msg * arg1);

c_proto static bool_t svcraw_freeargs(SVCXPRT * arg0, xdrproc_t arg1, void * arg2);

c_proto static void svcraw_destroy(SVCXPRT * arg0);

c_global static struct xp_ops server_ops = { svcraw_recv, svcraw_stat, svcraw_getargs, svcraw_reply, svcraw_freeargs, svcraw_destroy };

c_fn SVCXPRT * gssrpc_svcraw_create(void) {
  struct svcraw_private * srp = svcraw_private;
  if (srp == 0) {
    srp = (struct svcraw_private *)calloc(1, (sizeof((*srp))));
    if (srp == 0)
      return (0);
    svcraw_private = srp;
  }
  srp->server.xp_sock = 0;
  srp->server.xp_port = 0;
  srp->server.xp_ops = &server_ops;
  srp->server.xp_verf.oa_base = srp->verf_body;
  gssrpc_xdrmem_create(&srp->xdr_stream, srp->_raw_buf, 8800, XDR_FREE);
  return (&srp->server);
}

c_fn static enum xprt_stat svcraw_stat(SVCXPRT * xprt) {
  return (XPRT_IDLE);
}

c_fn static bool_t svcraw_recv(SVCXPRT * xprt, struct rpc_msg * msg) {
  struct svcraw_private * srp = svcraw_private;
  XDR * xdrs;
  if (srp == 0)
    return (0);
  xdrs = &srp->xdr_stream;
  xdrs->x_op = XDR_DECODE;
  (*(xdrs)->x_ops->x_setpostn)(xdrs, 0);
  if (!gssrpc_xdr_callmsg(xdrs, msg))
    return ((0));
  return ((1));
}

c_fn static bool_t svcraw_reply(SVCXPRT * xprt, struct rpc_msg * msg) {
  struct svcraw_private * srp = svcraw_private;
  XDR * xdrs;
  if (srp == 0)
    return ((0));
  xdrs = &srp->xdr_stream;
  xdrs->x_op = XDR_ENCODE;
  (*(xdrs)->x_ops->x_setpostn)(xdrs, 0);
  if (!gssrpc_xdr_replymsg(xdrs, msg))
    return ((0));
  (void)(*(xdrs)->x_ops->x_getpostn)(xdrs);
  return ((1));
}

c_fn static bool_t svcraw_getargs(SVCXPRT * xprt, xdrproc_t xdr_args, void * args_ptr) {
  struct svcraw_private * srp = svcraw_private;
  if (srp == 0)
    return ((0));
  if (!(*xdr_args)(&srp->xdr_stream, args_ptr)) {
    (void)svcraw_freeargs(xprt, xdr_args, args_ptr);
    return (0);
  }
  return (1);
}

c_fn static bool_t svcraw_freeargs(SVCXPRT * xprt, xdrproc_t xdr_args, void * args_ptr) {
  struct svcraw_private * srp = svcraw_private;
  XDR * xdrs;
  if (srp == 0)
    return ((0));
  xdrs = &srp->xdr_stream;
  xdrs->x_op = XDR_FREE;
  return ((*xdr_args)(xdrs, args_ptr));
}

c_fn static void svcraw_destroy(SVCXPRT * xprt) {
}

c_tu_end sourceTU

end Krb5.LibRpc.SvcRaw
