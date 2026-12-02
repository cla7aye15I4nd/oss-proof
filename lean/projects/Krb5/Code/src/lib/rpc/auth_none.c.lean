import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.AuthNone

open C99

c_tu_begin sourceTU "src/lib/rpc/auth_none.c"


c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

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

c_proto static void authnone_verf(AUTH * arg0);

c_proto static void authnone_destroy(AUTH * arg0);

c_proto static bool_t authnone_marshal(AUTH * arg0, XDR * arg1);

c_proto static bool_t authnone_validate(AUTH * arg0, struct opaque_auth * arg1);

c_proto static bool_t authnone_refresh(AUTH * arg0, struct rpc_msg * arg1);

c_proto static bool_t authnone_wrap(AUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_global static struct auth_ops ops = { authnone_verf, authnone_marshal, authnone_validate, authnone_refresh, authnone_destroy, authnone_wrap, authnone_wrap };

c_struct authnone_private {
  AUTH no_client;
  char marshalled_client[20];
  u_int mcnt;
};

c_global static struct authnone_private * authnone_private;

c_fn AUTH * gssrpc_authnone_create(void) {
  struct authnone_private * ap = authnone_private;
  XDR xdr_stream;
  XDR * xdrs;
  if (ap == 0) {
    ap = (struct authnone_private *)calloc(1, (sizeof((*ap))));
    if (ap == 0)
      return (0);
    authnone_private = ap;
  }
  if (!ap->mcnt) {
    ap->no_client.ah_cred = ap->no_client.ah_verf = gssrpc__null_auth;
    ap->no_client.ah_ops = &ops;
    xdrs = &xdr_stream;
    gssrpc_xdrmem_create(xdrs, ap->marshalled_client, (u_int)20, XDR_ENCODE);
    (void)gssrpc_xdr_opaque_auth(xdrs, &ap->no_client.ah_cred);
    (void)gssrpc_xdr_opaque_auth(xdrs, &ap->no_client.ah_verf);
    ap->mcnt = (*(xdrs)->x_ops->x_getpostn)(xdrs);
    if ((xdrs)->x_ops->x_destroy)
      (*(xdrs)->x_ops->x_destroy)(xdrs);
  }
  return (&ap->no_client);
}

c_fn static bool_t authnone_marshal(AUTH * client, XDR * xdrs) {
  struct authnone_private * ap = authnone_private;
  if (ap == 0)
    return (0);
  return ((*xdrs->x_ops->x_putbytes)(xdrs, ap->marshalled_client, ap->mcnt));
}

c_fn static void authnone_verf(AUTH * auth) {
}

c_fn static bool_t authnone_validate(AUTH * auth, struct opaque_auth * verf) {
  return ((1));
}

c_fn static bool_t authnone_refresh(AUTH * auth, struct rpc_msg * msg) {
  return ((0));
}

c_fn static void authnone_destroy(AUTH * auth) {
}

c_fn static bool_t authnone_wrap(AUTH * auth, XDR * xdrs, xdrproc_t xfunc, caddr_t xwhere) {
  return ((*xfunc)(xdrs, xwhere));
}

c_tu_end sourceTU

end Krb5.LibRpc.AuthNone
