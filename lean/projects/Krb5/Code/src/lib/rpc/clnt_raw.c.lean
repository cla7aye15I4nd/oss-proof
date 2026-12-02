import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.ClntRaw

open C99

c_tu_begin sourceTU "src/lib/rpc/clnt_raw.c"


c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef __uint32_t uint32_t;

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_typedef uint32_t rpcprog_t;

c_typedef uint32_t rpcvers_t;

c_typedef uint32_t rpcproc_t;

c_typedef int32_t rpc_inline_t;

c_typedef int bool_t;

c_typedef int enum_t;

c_pp "extern void perror(const char *) __attribute__((cold));"
c_proto extern void perror(const char * __s);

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

c_proto extern CLIENT * gssrpc_clntraw_create(rpcprog_t arg0, rpcvers_t arg1);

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

c_proto extern void gssrpc_svc_getreq(int arg0);

c_struct clntraw_private {
  CLIENT client_object;
  XDR xdr_stream;
  char _raw_buf[8800];
  union {
    struct rpc_msg mashl_rpcmsg;
    char mashl_callmsg[24];
  } u;
  u_int mcnt;
};

c_global static struct clntraw_private * clntraw_private;

c_proto static enum clnt_stat clntraw_call(CLIENT * arg0, rpcproc_t arg1, xdrproc_t arg2, void * arg3, xdrproc_t arg4, void * arg5, struct timeval arg6);

c_proto static void clntraw_abort(CLIENT * arg0);

c_proto static void clntraw_geterr(CLIENT * arg0, struct rpc_err * arg1);

c_proto static bool_t clntraw_freeres(CLIENT * arg0, xdrproc_t arg1, void * arg2);

c_proto static bool_t clntraw_control(CLIENT * arg0, int arg1, void * arg2);

c_proto static void clntraw_destroy(CLIENT * arg0);

c_global static struct clnt_ops client_ops = { clntraw_call, clntraw_abort, clntraw_geterr, clntraw_freeres, clntraw_destroy, clntraw_control };

c_fn CLIENT * gssrpc_clntraw_create(rpcprog_t prog, rpcvers_t vers) {
  struct clntraw_private * clp;
  struct rpc_msg call_msg;
  XDR * xdrs;
  CLIENT * client;
  if (clntraw_private == ((void *)0)) {
    clntraw_private = calloc(1, (sizeof((*clp))));
    if (clntraw_private == ((void *)0))
      return (((void *)0));
  }
  clp = clntraw_private;
  xdrs = &clp->xdr_stream;
  client = &clp->client_object;
  call_msg.rm_direction = CALL;
  call_msg.ru.RM_cmb.cb_rpcvers = ((uint32_t)2);
  call_msg.ru.RM_cmb.cb_prog = prog;
  call_msg.ru.RM_cmb.cb_vers = vers;
  gssrpc_xdrmem_create(xdrs, clp->u.mashl_callmsg, 24, XDR_ENCODE);
  if (!gssrpc_xdr_callhdr(xdrs, &call_msg)) {
    perror("clnt_raw.c - Fatal header serialization error.");
  }
  clp->mcnt = (*(xdrs)->x_ops->x_getpostn)(xdrs);
  if ((xdrs)->x_ops->x_destroy)
    (*(xdrs)->x_ops->x_destroy)(xdrs);
  gssrpc_xdrmem_create(xdrs, clp->_raw_buf, 8800, XDR_FREE);
  client->cl_ops = &client_ops;
  client->cl_auth = gssrpc_authnone_create();
  return (client);
}

c_fn static enum clnt_stat clntraw_call(CLIENT * h, rpcproc_t proc, xdrproc_t xargs, void * argsp, xdrproc_t xresults, void * resultsp, struct timeval timeout) {
  struct clntraw_private * clp = clntraw_private;
  XDR * xdrs = &clp->xdr_stream;
  struct rpc_msg msg;
  enum clnt_stat status;
  struct rpc_err error;
  long procl = proc;
  if (clp == 0)
    return (RPC_FAILED);
  call_again:
  xdrs->x_op = XDR_ENCODE;
  (*(xdrs)->x_ops->x_setpostn)(xdrs, 0);
  clp->u.mashl_rpcmsg.rm_xid++;
  if ((!(*(xdrs)->x_ops->x_putbytes)(xdrs, clp->u.mashl_callmsg, clp->mcnt)) || (!(*(xdrs)->x_ops->x_putlong)(xdrs, &procl)) || (!((*((h->cl_auth)->ah_ops->ah_marshal))(h->cl_auth, xdrs))) || (!(*xargs)(xdrs, argsp))) {
    return (RPC_CANTENCODEARGS);
  }
  (void)(*(xdrs)->x_ops->x_getpostn)(xdrs);
  gssrpc_svc_getreq(1);
  xdrs->x_op = XDR_DECODE;
  (*(xdrs)->x_ops->x_setpostn)(xdrs, 0);
  msg.ru.RM_rmb.ru.RP_ar.ar_verf = gssrpc__null_auth;
  msg.ru.RM_rmb.ru.RP_ar.ru.AR_results.where = resultsp;
  msg.ru.RM_rmb.ru.RP_ar.ru.AR_results.proc = xresults;
  if (!gssrpc_xdr_replymsg(xdrs, &msg)) {
    enum xdr_op op = xdrs->x_op;
    xdrs->x_op = XDR_FREE;
    gssrpc_xdr_replymsg(xdrs, &msg);
    xdrs->x_op = op;
    return (RPC_CANTDECODERES);
  }
  gssrpc__seterr_reply(&msg, &error);
  status = error.re_status;
  if (status == RPC_SUCCESS) {
    if (!((*((h->cl_auth)->ah_ops->ah_validate))((h->cl_auth), &msg.ru.RM_rmb.ru.RP_ar.ar_verf))) {
      status = RPC_AUTHERROR;
    }
  } else {
    if (((*((h->cl_auth)->ah_ops->ah_refresh))(h->cl_auth, &msg)))
      goto call_again;
  }
  if (status == RPC_SUCCESS) {
    if (!((*((h->cl_auth)->ah_ops->ah_validate))((h->cl_auth), &msg.ru.RM_rmb.ru.RP_ar.ar_verf))) {
      status = RPC_AUTHERROR;
    }
    if (msg.ru.RM_rmb.ru.RP_ar.ar_verf.oa_base != ((void *)0)) {
      xdrs->x_op = XDR_FREE;
      (void)gssrpc_xdr_opaque_auth(xdrs, &(msg.ru.RM_rmb.ru.RP_ar.ar_verf));
    }
  }
  return (status);
}

c_fn static void clntraw_geterr(CLIENT * cl, struct rpc_err * err) {
}

c_fn static bool_t clntraw_freeres(CLIENT * cl, xdrproc_t xdr_res, void * res_ptr) {
  struct clntraw_private * clp = clntraw_private;
  XDR * xdrs = &clp->xdr_stream;
  bool_t rval;
  if (clp == 0) {
    rval = (bool_t)RPC_FAILED;
    return (rval);
  }
  xdrs->x_op = XDR_FREE;
  return ((*xdr_res)(xdrs, res_ptr));
}

c_fn static void clntraw_abort(CLIENT * cl) {
}

c_fn static bool_t clntraw_control(CLIENT * cl, int request, void * info) {
  return ((0));
}

c_fn static void clntraw_destroy(CLIENT * cl) {
}

c_tu_end sourceTU

end Krb5.LibRpc.ClntRaw
