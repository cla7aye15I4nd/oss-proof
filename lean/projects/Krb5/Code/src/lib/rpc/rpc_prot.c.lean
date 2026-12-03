import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.RpcProt

open C99

c_tu_begin sourceTU "src/lib/rpc/rpc_prot.c"

c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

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

c_struct xdr_discrim {
  int value;
  xdrproc_t proc;
};

c_proto extern bool_t gssrpc_xdr_enum(XDR * arg0, enum_t * arg1);

c_proto extern bool_t gssrpc_xdr_bytes(XDR * arg0, char * * arg1, u_int * arg2, u_int arg3);

c_proto extern bool_t gssrpc_xdr_opaque(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto extern bool_t gssrpc_xdr_union(XDR * arg0, enum_t * arg1, char * arg2, struct xdr_discrim * arg3, xdrproc_t arg4);

c_proto extern bool_t gssrpc_xdr_u_int32(XDR * arg0, uint32_t * arg1);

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

c_typedef union des_block des_block;

c_proto extern bool_t gssrpc_xdr_des_block(XDR * arg0, des_block * arg1);

c_struct opaque_auth {
  enum_t oa_flavor;
  caddr_t oa_base;
  u_int oa_length;
};

c_fwd struct rpc_msg;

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

c_proto extern bool_t gssrpc_xdr_accepted_reply(XDR * arg0, struct accepted_reply * arg1);

c_proto extern bool_t gssrpc_xdr_rejected_reply(XDR * arg0, struct rejected_reply * arg1);

c_fn bool_t gssrpc_xdr_opaque_auth(XDR * xdrs, struct opaque_auth * ap) {
  if (gssrpc_xdr_enum(xdrs, &(ap->oa_flavor)))
    return (gssrpc_xdr_bytes(xdrs, &ap->oa_base, &ap->oa_length, 400));
  return ((0));
}

c_fn bool_t gssrpc_xdr_des_block(XDR * xdrs, des_block * blkp) {
  return (gssrpc_xdr_opaque(xdrs, (caddr_t)blkp, (sizeof(des_block))));
}

c_fn bool_t gssrpc_xdr_accepted_reply(XDR * xdrs, struct accepted_reply * ar) {
  if (!gssrpc_xdr_opaque_auth(xdrs, &(ar->ar_verf)))
    return ((0));
  if (!gssrpc_xdr_enum(xdrs, (enum_t *)&(ar->ar_stat)))
    return ((0));
  switch (ar->ar_stat) {
  case SUCCESS:
    return ((*(ar->ru.AR_results.proc))(xdrs, ar->ru.AR_results.where));
  case PROG_MISMATCH:
    if (!gssrpc_xdr_u_int32(xdrs, &(ar->ru.AR_versions.low)))
      return ((0));
  return (gssrpc_xdr_u_int32(xdrs, &(ar->ru.AR_versions.high)));
  case GARBAGE_ARGS:
  case SYSTEM_ERR:
  case PROC_UNAVAIL:
  case PROG_UNAVAIL:
    break;
  }
  return ((1));
}

c_fn bool_t gssrpc_xdr_rejected_reply(XDR * xdrs, struct rejected_reply * rr) {
  if (!gssrpc_xdr_enum(xdrs, (enum_t *)&(rr->rj_stat)))
    return ((0));
  switch (rr->rj_stat) {
  case RPC_MISMATCH:
    if (!gssrpc_xdr_u_int32(xdrs, &(rr->ru.RJ_versions.low)))
      return ((0));
  return (gssrpc_xdr_u_int32(xdrs, &(rr->ru.RJ_versions.high)));
  case AUTH_ERROR:
    return (gssrpc_xdr_enum(xdrs, (enum_t *)&(rr->ru.RJ_why)));
  }
  return ((0));
}

c_fn static bool_t xdr_accepted_reply_void(XDR * xdrs, void * objp) {
  return (gssrpc_xdr_accepted_reply(xdrs, (struct accepted_reply *)objp));
}

c_fn static bool_t xdr_rejected_reply_void(XDR * xdrs, void * objp) {
  return (gssrpc_xdr_rejected_reply(xdrs, (struct rejected_reply *)objp));
}

c_global static struct xdr_discrim reply_dscrm[3] = { { (int)MSG_ACCEPTED, xdr_accepted_reply_void }, { (int)MSG_DENIED, xdr_rejected_reply_void }, { -1, ((xdrproc_t)0) } };

c_fn bool_t gssrpc_xdr_replymsg(XDR * xdrs, struct rpc_msg * rmsg) {
  if (gssrpc_xdr_u_int32(xdrs, &(rmsg->rm_xid)) && gssrpc_xdr_enum(xdrs, (enum_t *)&(rmsg->rm_direction)) && (rmsg->rm_direction == REPLY))
    return (gssrpc_xdr_union(xdrs, (enum_t *)&(rmsg->ru.RM_rmb.rp_stat), (caddr_t)&(rmsg->ru.RM_rmb.ru), reply_dscrm, ((xdrproc_t)0)));
  return ((0));
}

c_fn bool_t gssrpc_xdr_callhdr(XDR * xdrs, struct rpc_msg * cmsg) {
  cmsg->rm_direction = CALL;
  cmsg->ru.RM_cmb.cb_rpcvers = ((uint32_t)2);
  if ((xdrs->x_op == XDR_ENCODE) && gssrpc_xdr_u_int32(xdrs, &(cmsg->rm_xid)) && gssrpc_xdr_enum(xdrs, (enum_t *)&(cmsg->rm_direction)) && gssrpc_xdr_u_int32(xdrs, &(cmsg->ru.RM_cmb.cb_rpcvers)) && gssrpc_xdr_u_int32(xdrs, &(cmsg->ru.RM_cmb.cb_prog)))
    return (gssrpc_xdr_u_int32(xdrs, &(cmsg->ru.RM_cmb.cb_vers)));
  return ((0));
}

c_fn static void accepted(enum accept_stat acpt_stat, struct rpc_err * error) {
  switch (acpt_stat) {
  case PROG_UNAVAIL:
    error->re_status = RPC_PROGUNAVAIL;
  return;
  case PROG_MISMATCH:
    error->re_status = RPC_PROGVERSMISMATCH;
  return;
  case PROC_UNAVAIL:
    error->re_status = RPC_PROCUNAVAIL;
  return;
  case GARBAGE_ARGS:
    error->re_status = RPC_CANTDECODEARGS;
  return;
  case SYSTEM_ERR:
    error->re_status = RPC_SYSTEMERROR;
  return;
  case SUCCESS:
    error->re_status = RPC_SUCCESS;
  return;
  }
  error->re_status = RPC_FAILED;
  error->ru.RE_lb.s1 = (int32_t)MSG_ACCEPTED;
  error->ru.RE_lb.s2 = (int32_t)acpt_stat;
}

c_fn static void rejected(enum reject_stat rjct_stat, struct rpc_err * error) {
  switch (rjct_stat) {
  case RPC_MISMATCH:
    error->re_status = RPC_VERSMISMATCH;
  return;
  case AUTH_ERROR:
    error->re_status = RPC_AUTHERROR;
  return;
  }
  error->re_status = RPC_FAILED;
  error->ru.RE_lb.s1 = (int32_t)MSG_DENIED;
  error->ru.RE_lb.s2 = (int32_t)rjct_stat;
}

c_fn void gssrpc__seterr_reply(struct rpc_msg * msg, struct rpc_err * error) {
  switch (msg->ru.RM_rmb.rp_stat) {
  case MSG_ACCEPTED:
    if (msg->ru.RM_rmb.ru.RP_ar.ar_stat == SUCCESS) {
      error->re_status = RPC_SUCCESS;
      return;
    }
  ;
  accepted(msg->ru.RM_rmb.ru.RP_ar.ar_stat, error);
  break;
  case MSG_DENIED:
    rejected(msg->ru.RM_rmb.ru.RP_dr.rj_stat, error);
  break;
  default:
    error->re_status = RPC_FAILED;
  error->ru.RE_lb.s1 = (int32_t)(msg->ru.RM_rmb.rp_stat);
  break;
  }
  switch (error->re_status) {
  case RPC_VERSMISMATCH:
    error->ru.RE_vers.low = msg->ru.RM_rmb.ru.RP_dr.ru.RJ_versions.low;
  error->ru.RE_vers.high = msg->ru.RM_rmb.ru.RP_dr.ru.RJ_versions.high;
  break;
  case RPC_AUTHERROR:
    error->ru.RE_why = msg->ru.RM_rmb.ru.RP_dr.ru.RJ_why;
  break;
  case RPC_PROGVERSMISMATCH:
    error->ru.RE_vers.low = msg->ru.RM_rmb.ru.RP_ar.ru.AR_versions.low;
  error->ru.RE_vers.high = msg->ru.RM_rmb.ru.RP_ar.ru.AR_versions.high;
  break;
  case RPC_FAILED:
  case RPC_SUCCESS:
  case RPC_PROGNOTREGISTERED:
  case RPC_PMAPFAILURE:
  case RPC_UNKNOWNPROTO:
  case RPC_UNKNOWNHOST:
  case RPC_SYSTEMERROR:
  case RPC_CANTDECODEARGS:
  case RPC_PROCUNAVAIL:
  case RPC_PROGUNAVAIL:
  case RPC_TIMEDOUT:
  case RPC_CANTRECV:
  case RPC_CANTSEND:
  case RPC_CANTDECODERES:
  case RPC_CANTENCODEARGS:
  default:
    break;
  }
}

c_tu_end sourceTU

end Krb5.LibRpc.RpcProt
