import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.XdrMem

open C99

c_tu_begin sourceTU "src/lib/rpc/xdr_mem.c"


c_typedef unsigned int __u_int;

c_typedef unsigned long __u_long;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __u_long u_long;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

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

c_proto extern void gssrpc_xdrmem_create(XDR * arg0, caddr_t arg1, u_int arg2, enum xdr_op arg3);

c_typedef unsigned long uintptr_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_proto static bool_t xdrmem_getlong(XDR * arg0, long * arg1);

c_proto static bool_t xdrmem_putlong(XDR * arg0, long * arg1);

c_proto static bool_t xdrmem_getbytes(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto static bool_t xdrmem_putbytes(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto static u_int xdrmem_getpos(XDR * arg0);

c_proto static bool_t xdrmem_setpos(XDR * arg0, u_int arg1);

c_proto static rpc_inline_t * xdrmem_inline(XDR * arg0, int arg1);

c_proto static void xdrmem_destroy(XDR * arg0);

c_global static struct xdr_ops xdrmem_ops = { xdrmem_getlong, xdrmem_putlong, xdrmem_getbytes, xdrmem_putbytes, xdrmem_getpos, xdrmem_setpos, xdrmem_inline, xdrmem_destroy };

c_fn void gssrpc_xdrmem_create(XDR * xdrs, caddr_t addr, u_int size, enum xdr_op op) {
  xdrs->x_op = op;
  xdrs->x_ops = &xdrmem_ops;
  xdrs->x_private = xdrs->x_base = addr;
  xdrs->x_handy = (size > 2147483647) ? 2147483647 : size;
}

c_fn static void xdrmem_destroy(XDR * xdrs) {
}

c_fn static bool_t xdrmem_getlong(XDR * xdrs, long * lp) {
  uint32_t mylong;
  if (xdrs->x_handy < (4))
    return ((0));
  else
    xdrs->x_handy -= (4);
  memcpy(&mylong, xdrs->x_private, (4));
  *lp = (long)(int32_t)__bswap_32(mylong);
  xdrs->x_private = (char *)xdrs->x_private + (4);
  return ((1));
}

c_fn static bool_t xdrmem_putlong(XDR * xdrs, long * lp) {
  uint32_t mylong;
  if (xdrs->x_handy < (4))
    return ((0));
  else
    xdrs->x_handy -= (4);
  mylong = __bswap_32((uint32_t)(*lp));
  memcpy(xdrs->x_private, &mylong, (4));
  xdrs->x_private = (char *)xdrs->x_private + (4);
  return ((1));
}

c_fn static bool_t xdrmem_getbytes(XDR * xdrs, caddr_t addr, u_int len) {
  if ((u_int)xdrs->x_handy < len)
    return ((0));
  else
    xdrs->x_handy -= len;
  if (len > 0)
    memmove(addr, xdrs->x_private, len);
  xdrs->x_private = (char *)xdrs->x_private + len;
  return ((1));
}

c_fn static bool_t xdrmem_putbytes(XDR * xdrs, caddr_t addr, u_int len) {
  if ((u_int)xdrs->x_handy < len)
    return ((0));
  else
    xdrs->x_handy -= len;
  if (len > 0)
    memmove(xdrs->x_private, addr, len);
  xdrs->x_private = (char *)xdrs->x_private + len;
  return ((1));
}

c_fn static u_int xdrmem_getpos(XDR * xdrs) {
  return (u_int)((u_long)xdrs->x_private - (u_long)xdrs->x_base);
}

c_fn static bool_t xdrmem_setpos(XDR * xdrs, u_int pos) {
  size_t total = (size_t)((char *)xdrs->x_private - (char *)xdrs->x_base) + (size_t)xdrs->x_handy;
  if (pos > total)
    return ((0));
  xdrs->x_private = (char *)xdrs->x_base + pos;
  xdrs->x_handy = (int)(total - pos);
  return ((1));
}

c_fn static rpc_inline_t * xdrmem_inline(XDR * xdrs, int len) {
  rpc_inline_t * buf = 0;
  if (len >= 0 && xdrs->x_handy >= len && ((uintptr_t)xdrs->x_private % (4)) == 0) {
    xdrs->x_handy -= len;
    buf = (rpc_inline_t *)xdrs->x_private;
    xdrs->x_private = (char *)xdrs->x_private + len;
  }
  return (buf);
}

c_tu_end sourceTU

end Krb5.LibRpc.XdrMem
