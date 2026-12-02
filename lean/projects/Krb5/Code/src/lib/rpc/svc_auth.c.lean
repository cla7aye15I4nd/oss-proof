import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.SvcAuth

open C99

c_tu_begin sourceTU "src/lib/rpc/svc_auth.c"

c_typedef unsigned short __u_short;

c_typedef unsigned int __u_int;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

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

c_global extern struct opaque_auth gssrpc__null_auth;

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

c_global extern struct svc_auth_ops gssrpc_svc_auth_gss_ops;

c_proto extern enum auth_stat gssrpc__authenticate(struct svc_req * rqst, struct rpc_msg * msg, bool_t * no_dispatch);

c_proto enum auth_stat gssrpc__svcauth_none(struct svc_req * arg0, struct rpc_msg * arg1, bool_t * arg2);

c_proto enum auth_stat gssrpc__svcauth_unix(struct svc_req * arg0, struct rpc_msg * arg1, bool_t * arg2);

c_proto enum auth_stat gssrpc__svcauth_short(struct svc_req * arg0, struct rpc_msg * arg1, bool_t * arg2);

c_proto enum auth_stat gssrpc__svcauth_gssapi(struct svc_req * arg0, struct rpc_msg * arg1, bool_t * arg2);

c_proto enum auth_stat gssrpc__svcauth_gss(struct svc_req * arg0, struct rpc_msg * arg1, bool_t * arg2);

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

c_global extern struct svc_auth_ops gssrpc_svc_auth_gss_ops;

c_struct svcauthsw_type {
  enum_t flavor;
  enum auth_stat (*authenticator)(struct svc_req *, struct rpc_msg *, bool_t *);
};

c_global static struct svcauthsw_type svcauthsw[5] = { { 300001, gssrpc__svcauth_gssapi }, { 0, gssrpc__svcauth_none }, { 1, gssrpc__svcauth_unix }, { 2, gssrpc__svcauth_short }, { 6, gssrpc__svcauth_gss } };

c_global static int svcauthnum = (sizeof((svcauthsw))) / (sizeof(struct svcauthsw_type));

c_fn enum auth_stat gssrpc__authenticate(struct svc_req * rqst, struct rpc_msg * msg, bool_t * no_dispatch) {
  int cred_flavor;
  int i;
  rqst->rq_cred = msg->ru.RM_cmb.cb_cred;
  rqst->rq_xprt->xp_verf.oa_flavor = gssrpc__null_auth.oa_flavor;
  rqst->rq_xprt->xp_verf.oa_length = 0;
  cred_flavor = rqst->rq_cred.oa_flavor;
  *no_dispatch = (0);
  if (rqst->rq_xprt->xp_auth != ((void *)0) && rqst->rq_xprt->xp_auth->svc_ah_ops == &gssrpc_svc_auth_gss_ops && cred_flavor != 6) {
    ((*((rqst->rq_xprt->xp_auth)->svc_ah_ops->svc_ah_destroy))(rqst->rq_xprt->xp_auth));
    rqst->rq_xprt->xp_auth = ((void *)0);
  }
  for (i = 0; i < svcauthnum; i++) {
    if (cred_flavor == svcauthsw[i].flavor && svcauthsw[i].authenticator != ((void *)0)) {
      return ((*(svcauthsw[i].authenticator))(rqst, msg, no_dispatch));
    }
  }
  return (AUTH_REJECTEDCRED);
}

c_tu_end sourceTU

end Krb5.LibRpc.SvcAuth
