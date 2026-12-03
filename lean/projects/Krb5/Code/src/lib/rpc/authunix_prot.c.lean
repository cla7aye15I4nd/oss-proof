import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.AuthunixProt

open C99

c_tu_begin sourceTU "src/lib/rpc/authunix_prot.c"

c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

c_typedef int32_t rpc_inline_t;

c_typedef int bool_t;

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

c_proto extern bool_t gssrpc_xdr_int(XDR * arg0, int * arg1);

c_proto extern bool_t gssrpc_xdr_array(XDR * arg0, caddr_t * arg1, u_int * arg2, u_int arg3, u_int arg4, xdrproc_t arg5);

c_proto extern bool_t gssrpc_xdr_string(XDR * arg0, char * * arg1, u_int arg2);

c_proto extern bool_t gssrpc_xdr_u_int32(XDR * arg0, uint32_t * arg1);

c_struct authunix_parms {
  uint32_t aup_time;
  char * aup_machname;
  int aup_uid;
  int aup_gid;
  u_int aup_len;
  int * aup_gids;
};

c_proto extern bool_t gssrpc_xdr_authunix_parms(XDR * arg0, struct authunix_parms * arg1);

c_fn static bool_t xdr_int_void(XDR * xdrs, void * objp) {
  return (gssrpc_xdr_int(xdrs, (int *)objp));
}

c_fn bool_t gssrpc_xdr_authunix_parms(XDR * xdrs, struct authunix_parms * p) {
  if (gssrpc_xdr_u_int32(xdrs, &(p->aup_time)) && gssrpc_xdr_string(xdrs, &(p->aup_machname), 255) && gssrpc_xdr_int(xdrs, &(p->aup_uid)) && gssrpc_xdr_int(xdrs, &(p->aup_gid)) && gssrpc_xdr_array(xdrs, (caddr_t *)&(p->aup_gids), &(p->aup_len), 16, (sizeof(int)), xdr_int_void)) {
    return ((1));
  }
  return ((0));
}

c_tu_end sourceTU

end Krb5.LibRpc.AuthunixProt
