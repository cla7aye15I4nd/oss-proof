import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.XdrAlloc

open C99

c_tu_begin sourceTU "src/lib/rpc/xdr_alloc.c"

c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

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

c_proto extern void gssrpc_xdralloc_create(XDR * arg0, enum xdr_op arg1);

c_proto extern void gssrpc_xdralloc_release(XDR * arg0);

c_proto extern caddr_t gssrpc_xdralloc_getdata(XDR * arg0);

c_typedef char * DynPtr;

c_struct _DynObject {
  DynPtr array;
  int el_size;
  int num_el;
  int size;
  int inc;
  int debug;
  int paranoid;
  int initzero;
};

c_typedef struct _DynObject * DynObject;

c_proto DynObject gssrpcint_DynCreate(int el_size, int inc);

c_proto int gssrpcint_DynDestroy(DynObject obj);

c_proto int gssrpcint_DynRelease(DynObject obj);

c_proto int gssrpcint_DynInsert(DynObject obj, int idx, void * els, int num);

c_proto DynPtr gssrpcint_DynGet(DynObject obj, int num);

c_proto int gssrpcint_DynSize(DynObject obj);

c_proto static bool_t xdralloc_putlong(XDR * arg0, long * arg1);

c_proto static bool_t xdralloc_putbytes(XDR * arg0, caddr_t arg1, unsigned int arg2);

c_proto static unsigned int xdralloc_getpos(XDR * arg0);

c_proto static rpc_inline_t * xdralloc_inline(XDR * arg0, int arg1);

c_proto static void xdralloc_destroy(XDR * arg0);

c_proto static bool_t xdralloc_notsup_getlong(XDR * arg0, long * arg1);

c_proto static bool_t xdralloc_notsup_getbytes(XDR * arg0, caddr_t arg1, unsigned int arg2);

c_proto static bool_t xdralloc_notsup_setpos(XDR * arg0, unsigned int arg1);

c_global static struct xdr_ops xdralloc_ops = { xdralloc_notsup_getlong, xdralloc_putlong, xdralloc_notsup_getbytes, xdralloc_putbytes, xdralloc_getpos, xdralloc_notsup_setpos, xdralloc_inline, xdralloc_destroy };

c_fn void gssrpc_xdralloc_create(XDR * xdrs, enum xdr_op op) {
  xdrs->x_op = op;
  xdrs->x_ops = &xdralloc_ops;
  xdrs->x_private = (caddr_t)gssrpcint_DynCreate((sizeof(char)), -4);
}

c_fn caddr_t gssrpc_xdralloc_getdata(XDR * xdrs) {
  return (caddr_t)gssrpcint_DynGet((DynObject)xdrs->x_private, 0);
}

c_fn void gssrpc_xdralloc_release(XDR * xdrs) {
  gssrpcint_DynRelease((DynObject)xdrs->x_private);
}

c_fn static void xdralloc_destroy(XDR * xdrs) {
  gssrpcint_DynDestroy((DynObject)xdrs->x_private);
}

c_fn static bool_t xdralloc_notsup_getlong(XDR * xdrs, long * lp) {
  return (0);
}

c_fn static bool_t xdralloc_putlong(XDR * xdrs, long * lp) {
  int l = __bswap_32((uint32_t)*lp);
  if (gssrpcint_DynInsert((DynObject)xdrs->x_private, gssrpcint_DynSize((DynObject)xdrs->x_private), &l, (sizeof(int))) != -1000)
    return (0);
  return ((1));
}

c_fn static bool_t xdralloc_notsup_getbytes(XDR * xdrs, caddr_t addr, unsigned int len) {
  return (0);
}

c_fn static bool_t xdralloc_putbytes(XDR * xdrs, caddr_t addr, unsigned int len) {
  if (gssrpcint_DynInsert((DynObject)xdrs->x_private, gssrpcint_DynSize((DynObject)xdrs->x_private), addr, (int)len) != -1000)
    return (0);
  return (1);
}

c_fn static unsigned int xdralloc_getpos(XDR * xdrs) {
  return gssrpcint_DynSize((DynObject)xdrs->x_private);
}

c_fn static bool_t xdralloc_notsup_setpos(XDR * xdrs, unsigned int lp) {
  return (0);
}

c_fn static rpc_inline_t * xdralloc_inline(XDR * xdrs, int len) {
  return (rpc_inline_t *)0;
}

c_tu_end sourceTU

end Krb5.LibRpc.XdrAlloc
