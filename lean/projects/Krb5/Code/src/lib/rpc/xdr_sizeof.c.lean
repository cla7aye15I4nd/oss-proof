import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.XdrSizeof

open C99

c_tu_begin sourceTU "src/lib/rpc/xdr_sizeof.c"


c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_proto extern unsigned long gssrpc_xdr_sizeof(xdrproc_t arg0, void * arg1);

c_fn static bool_t x_putlong(XDR * xdrs, long * longp) {
  xdrs->x_handy += (4);
  return ((1));
}

c_fn static bool_t x_putbytes(XDR * xdrs, char * bp, u_int len) {
  xdrs->x_handy += len;
  return ((1));
}

c_fn static u_int x_getpostn(XDR * xdrs) {
  return (xdrs->x_handy);
}

c_fn static bool_t x_setpostn(XDR * xdrs, u_int pos) {
  return ((0));
}

c_fn static rpc_inline_t * x_inline(XDR * xdrs, int len) {
  if (len <= 0) {
    return (((void *)0));
  }
  if (xdrs->x_op != XDR_ENCODE) {
    return (((void *)0));
  }
  if (xdrs->x_base != ((void *)0) && len <= (int)((caddr_t)xdrs->x_private - xdrs->x_base)) {
    xdrs->x_handy += len;
    return ((rpc_inline_t *)(void *)xdrs->x_base);
  } else {
    if (xdrs->x_base)
      free(xdrs->x_base);
    if ((xdrs->x_base = (caddr_t)malloc(len)) == ((void *)0)) {
      xdrs->x_private = ((void *)0);
      return (((void *)0));
    }
    xdrs->x_private = xdrs->x_base + len;
    xdrs->x_handy += len;
    return ((rpc_inline_t *)(void *)xdrs->x_base);
  }
}

c_fn static bool_t x_getlong(XDR * xdrs, long * lp) {
  return ((0));
}

c_fn static bool_t x_getbytes(XDR * xdrs, caddr_t addr, u_int len) {
  return ((0));
}

c_fn static void x_destroy(XDR * xdrs) {
  xdrs->x_handy = 0;
  xdrs->x_private = ((void *)0);
  if (xdrs->x_base) {
    free(xdrs->x_base);
    xdrs->x_base = ((void *)0);
  }
  return;
}

c_fn unsigned long gssrpc_xdr_sizeof(xdrproc_t func, void * data) {
  XDR x;
  struct xdr_ops ops;
  bool_t stat;
  ops.x_putlong = x_putlong;
  ops.x_putbytes = x_putbytes;
  ops.x_inline = x_inline;
  ops.x_getpostn = x_getpostn;
  ops.x_setpostn = x_setpostn;
  ops.x_destroy = x_destroy;
  ops.x_getlong = x_getlong;
  ops.x_getbytes = x_getbytes;
  x.x_op = XDR_ENCODE;
  x.x_ops = &ops;
  x.x_handy = 0;
  x.x_private = (caddr_t)((void *)0);
  x.x_base = (caddr_t)0;
  stat = func(&x, data);
  if (x.x_base)
    free(x.x_base);
  return (stat == (1) ? (unsigned int)x.x_handy : 0);
}

c_tu_end sourceTU

end Krb5.LibRpc.XdrSizeof
