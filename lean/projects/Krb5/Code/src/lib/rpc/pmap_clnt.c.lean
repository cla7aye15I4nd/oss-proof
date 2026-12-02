import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.PmapClnt

open C99

c_tu_begin sourceTU "src/lib/rpc/pmap_clnt.c"

c_typedef unsigned int __u_int;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef char * __caddr_t;

c_proto extern int close(int __fd);

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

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

c_typedef uint32_t rpcprot_t;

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

c_proto extern bool_t gssrpc_xdr_bool(XDR * arg0, bool_t * arg1);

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

c_proto extern CLIENT * gssrpc_clntudp_bufcreate(struct sockaddr_in * arg0, rpcprog_t arg1, rpcvers_t arg2, struct timeval arg3, int * arg4, u_int arg5, u_int arg6);

c_proto void gssrpc_clnt_perror(CLIENT * arg0, char * arg1);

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

c_proto extern int gssrpc_get_myaddress(struct sockaddr_in * arg0);

c_struct pmap {
  rpcprog_t pm_prog;
  rpcvers_t pm_vers;
  rpcprot_t pm_prot;
  rpcport_t pm_port;
};

c_proto extern bool_t gssrpc_xdr_pmap(XDR * arg0, struct pmap * arg1);

c_proto extern bool_t gssrpc_pmap_set(rpcprog_t arg0, rpcvers_t arg1, rpcprot_t arg2, u_int arg3);

c_proto extern bool_t gssrpc_pmap_unset(rpcprog_t arg0, rpcvers_t arg1);

c_global static struct timeval timeout = { 5, 0 };

c_global static struct timeval tottimeout = { 60, 0 };

c_fn bool_t gssrpc_pmap_set(rpcprog_t program, rpcvers_t version, rpcprot_t protocol, u_int port) {
  struct sockaddr_in myaddress;
  int sock = -1;
  CLIENT * client;
  struct pmap parms;
  bool_t rslt;
  gssrpc_get_myaddress(&myaddress);
  client = gssrpc_clntudp_bufcreate(&myaddress, ((rpcprog_t)100000), ((rpcvers_t)2), timeout, &sock, 400, 400);
  if (client == (CLIENT *)((void *)0))
    return ((0));
  parms.pm_prog = program;
  parms.pm_vers = version;
  parms.pm_prot = protocol;
  parms.pm_port = port;
  if (((*(client)->cl_ops->cl_call)(client, ((rpcproc_t)1), (xdrproc_t)gssrpc_xdr_pmap, &parms, (xdrproc_t)gssrpc_xdr_bool, &rslt, tottimeout)) != RPC_SUCCESS) {
    gssrpc_clnt_perror(client, "Cannot register service");
    return ((0));
  }
  ((*(client)->cl_ops->cl_destroy)(client));
  (void)close(sock);
  return (rslt);
}

c_fn bool_t gssrpc_pmap_unset(rpcprog_t program, rpcvers_t version) {
  struct sockaddr_in myaddress;
  int sock = -1;
  CLIENT * client;
  struct pmap parms;
  bool_t rslt;
  gssrpc_get_myaddress(&myaddress);
  client = gssrpc_clntudp_bufcreate(&myaddress, ((rpcprog_t)100000), ((rpcvers_t)2), timeout, &sock, 400, 400);
  if (client == (CLIENT *)((void *)0))
    return ((0));
  parms.pm_prog = program;
  parms.pm_vers = version;
  parms.pm_port = parms.pm_prot = 0;
  ((*(client)->cl_ops->cl_call)(client, ((rpcproc_t)2), (xdrproc_t)gssrpc_xdr_pmap, &parms, (xdrproc_t)gssrpc_xdr_bool, &rslt, tottimeout));
  ((*(client)->cl_ops->cl_destroy)(client));
  (void)close(sock);
  return (rslt);
}

c_tu_end sourceTU

end Krb5.LibRpc.PmapClnt
