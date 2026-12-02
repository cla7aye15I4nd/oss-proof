import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.Xdr

open C99

c_tu_begin sourceTU "src/lib/rpc/xdr.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __u_char;

c_typedef unsigned short __u_short;

c_typedef unsigned int __u_int;

c_typedef unsigned long __u_long;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef char * __caddr_t;

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __u_char u_char;

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __u_long u_long;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_proto extern bool_t gssrpc_xdr_void(XDR * arg0, void * arg1);

c_proto extern bool_t gssrpc_xdr_int(XDR * arg0, int * arg1);

c_proto extern bool_t gssrpc_xdr_u_int(XDR * arg0, u_int * arg1);

c_proto extern bool_t gssrpc_xdr_long(XDR * arg0, long * arg1);

c_proto extern bool_t gssrpc_xdr_u_long(XDR * arg0, u_long * arg1);

c_proto extern bool_t gssrpc_xdr_short(XDR * arg0, short * arg1);

c_proto extern bool_t gssrpc_xdr_u_short(XDR * arg0, u_short * arg1);

c_proto extern bool_t gssrpc_xdr_bool(XDR * arg0, bool_t * arg1);

c_proto extern bool_t gssrpc_xdr_enum(XDR * arg0, enum_t * arg1);

c_proto extern bool_t gssrpc_xdr_bytes(XDR * arg0, char * * arg1, u_int * arg2, u_int arg3);

c_proto extern bool_t gssrpc_xdr_opaque(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto extern bool_t gssrpc_xdr_string(XDR * arg0, char * * arg1, u_int arg2);

c_proto extern bool_t gssrpc_xdr_union(XDR * arg0, enum_t * arg1, char * arg2, struct xdr_discrim * arg3, xdrproc_t arg4);

c_proto extern bool_t gssrpc_xdr_char(XDR * arg0, char * arg1);

c_proto extern bool_t gssrpc_xdr_u_char(XDR * arg0, u_char * arg1);

c_proto extern bool_t gssrpc_xdr_wrapstring(XDR * arg0, char * * arg1);

c_struct netobj {
  u_int n_len;
  char * n_bytes;
};

c_proto extern bool_t gssrpc_xdr_netobj(XDR * arg0, struct netobj * arg1);

c_proto extern bool_t gssrpc_xdr_int32(XDR * arg0, int32_t * arg1);

c_proto extern bool_t gssrpc_xdr_u_int32(XDR * arg0, uint32_t * arg1);

c_proto extern void gssrpc_xdr_free(xdrproc_t arg0, void * arg1);

c_global static char xdr_zero[4] = { 0, 0, 0, 0 };

c_fn void gssrpc_xdr_free(xdrproc_t proc, void * objp) {
  XDR x;
  x.x_op = XDR_FREE;
  (*proc)(&x, objp);
}

c_fn bool_t gssrpc_xdr_void(XDR * xdrs, void * addr) {
  return ((1));
}

c_fn bool_t gssrpc_xdr_int(XDR * xdrs, int * ip) {
  long l;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  if (*ip > 2147483647L || *ip < -2147483647L - 1L)
    return ((0));
  l = (long)*ip;
  return ((*(xdrs)->x_ops->x_putlong)(xdrs, &l));
  case XDR_DECODE:
    if (!(*(xdrs)->x_ops->x_getlong)(xdrs, &l))
      return ((0));
  if (l > 2147483647 || l < (-2147483647 - 1))
    return ((0));
  *ip = (int)l;
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_u_int(XDR * xdrs, u_int * up) {
  u_long l;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  if (*up > 4294967295UL)
    return ((0));
  l = (u_long)*up;
  return ((*(xdrs)->x_ops->x_putlong)(xdrs, (long *)&l));
  case XDR_DECODE:
    if (!(*(xdrs)->x_ops->x_getlong)(xdrs, (long *)&l))
      return ((0));
  if ((uint32_t)l > (2147483647 * 2U + 1U))
    return ((0));
  *up = (u_int)l;
  return ((1));
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_long(XDR * xdrs, long * lp) {
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  if (*lp > 2147483647L || *lp < -2147483647L - 1L)
    return ((0));
  return ((*(xdrs)->x_ops->x_putlong)(xdrs, lp));
  case XDR_DECODE:
    return ((*(xdrs)->x_ops->x_getlong)(xdrs, lp));
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_u_long(XDR * xdrs, u_long * ulp) {
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  if (*ulp > 4294967295UL)
    return ((0));
  return ((*(xdrs)->x_ops->x_putlong)(xdrs, (long *)ulp));
  case XDR_DECODE:
    return ((*(xdrs)->x_ops->x_getlong)(xdrs, (long *)ulp));
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_short(XDR * xdrs, short * sp) {
  long l;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  l = (long)*sp;
  return ((*(xdrs)->x_ops->x_putlong)(xdrs, &l));
  case XDR_DECODE:
    if (!(*(xdrs)->x_ops->x_getlong)(xdrs, &l)) {
      return ((0));
    }
  if (l > 32767 || l < (-32767 - 1))
    return ((0));
  *sp = (short)l;
  return ((1));
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_u_short(XDR * xdrs, u_short * usp) {
  u_long l;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  l = (u_long)*usp;
  return ((*(xdrs)->x_ops->x_putlong)(xdrs, (long *)&l));
  case XDR_DECODE:
    if (!(*(xdrs)->x_ops->x_getlong)(xdrs, (long *)&l)) {
      return ((0));
    }
  *usp = (u_short)l;
  return ((1));
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_char(XDR * xdrs, char * cp) {
  int i;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  break;
  default:
    break;
  }
  i = (*cp);
  if (!gssrpc_xdr_int(xdrs, &i)) {
    return ((0));
  }
  *cp = i;
  return ((1));
}

c_fn bool_t gssrpc_xdr_u_char(XDR * xdrs, u_char * cp) {
  u_int u;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  break;
  default:
    break;
  }
  u = (*cp);
  if (!gssrpc_xdr_u_int(xdrs, &u)) {
    return ((0));
  }
  *cp = u;
  return ((1));
}

c_fn bool_t gssrpc_xdr_bool(XDR * xdrs, bool_t * bp) {
  long lb;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  lb = *bp ? ((long)1) : ((long)0);
  return ((*(xdrs)->x_ops->x_putlong)(xdrs, &lb));
  case XDR_DECODE:
    if (!(*(xdrs)->x_ops->x_getlong)(xdrs, &lb)) {
      return ((0));
    }
  *bp = (lb == ((long)0)) ? (0) : (1);
  return ((1));
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_enum sizecheck { SIZEVAL };

c_fn bool_t gssrpc_xdr_enum(XDR * xdrs, enum_t * ep) {
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  break;
  default:
    break;
  }
  if ((sizeof(enum sizecheck)) == (sizeof(long))) {
    return (gssrpc_xdr_long(xdrs, (long *)(void *)ep));
  } else
    if ((sizeof(enum sizecheck)) == (sizeof(int))) {
      return (gssrpc_xdr_int(xdrs, (int *)(void *)ep));
    } else
      if ((sizeof(enum sizecheck)) == (sizeof(short))) {
        return (gssrpc_xdr_short(xdrs, (short *)(void *)ep));
      } else {
        return ((0));
      }
}

c_fn bool_t gssrpc_xdr_opaque(XDR * xdrs, caddr_t cp, u_int cnt) {
  u_int rndup;
  static int crud[4];
  if (cnt == 0)
    return ((1));
  rndup = cnt % (4);
  if (rndup > 0)
    rndup = (4) - rndup;
  if (xdrs->x_op == XDR_DECODE) {
    if (!(*(xdrs)->x_ops->x_getbytes)(xdrs, cp, cnt)) {
      return ((0));
    }
    if (rndup == 0)
      return ((1));
    return ((*(xdrs)->x_ops->x_getbytes)(xdrs, (caddr_t)(void *)crud, rndup));
  }
  if (xdrs->x_op == XDR_ENCODE) {
    ((void)0);
    if (!(*(xdrs)->x_ops->x_putbytes)(xdrs, cp, cnt)) {
      return ((0));
    }
    if (rndup == 0)
      return ((1));
    return ((*(xdrs)->x_ops->x_putbytes)(xdrs, xdr_zero, rndup));
  }
  if (xdrs->x_op == XDR_FREE) {
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_bytes(XDR * xdrs, char * * cpp, u_int * sizep, u_int maxsize) {
  char * sp = *cpp;
  u_int nodesize;
  if (!gssrpc_xdr_u_int(xdrs, sizep)) {
    return ((0));
  }
  nodesize = *sizep;
  if ((nodesize > maxsize) && (xdrs->x_op != XDR_FREE)) {
    return ((0));
  }
  switch (xdrs->x_op) {
  case XDR_DECODE:
    if (nodesize == 0) {
      return ((1));
    }
  if (sp == ((void *)0)) {
    *cpp = sp = (char *)malloc(nodesize);
  }
  if (sp == ((void *)0)) {
    (void)fprintf(stderr, "xdr_bytes: out of memory\x0a");
    return ((0));
  }
  case XDR_ENCODE:
    return (gssrpc_xdr_opaque(xdrs, sp, nodesize));
  case XDR_FREE:
    if (sp != ((void *)0)) {
      free(sp);
      *cpp = ((void *)0);
    }
  return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_netobj(XDR * xdrs, struct netobj * np) {
  return (gssrpc_xdr_bytes(xdrs, &np->n_bytes, &np->n_len, 2048));
}

c_fn bool_t gssrpc_xdr_int32(XDR * xdrs, int32_t * ip) {
  long l;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  l = *ip;
  return (gssrpc_xdr_long(xdrs, &l));
  case XDR_DECODE:
    if (!gssrpc_xdr_long(xdrs, &l)) {
      return ((0));
    }
  *ip = l;
  return ((1));
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_u_int32(XDR * xdrs, uint32_t * up) {
  u_long ul;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    ((void)0);
  ul = *up;
  return (gssrpc_xdr_u_long(xdrs, &ul));
  case XDR_DECODE:
    if (!gssrpc_xdr_u_long(xdrs, &ul)) {
      return ((0));
    }
  *up = ul;
  return ((1));
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_union(XDR * xdrs, enum_t * dscmp, char * unp, struct xdr_discrim * choices, xdrproc_t dfault) {
  enum_t dscm;
  if (!gssrpc_xdr_enum(xdrs, dscmp)) {
    return ((0));
  }
  dscm = *dscmp;
  for (; choices->proc != ((xdrproc_t)0); choices++) {
    if (choices->value == dscm)
      return choices->proc(xdrs, unp);
  }
  return ((dfault == ((xdrproc_t)0)) ? (0) : (*dfault)(xdrs, unp));
}

c_fn bool_t gssrpc_xdr_string(XDR * xdrs, char * * cpp, u_int maxsize) {
  char * sp = *cpp;
  u_int size;
  u_int nodesize;
  switch (xdrs->x_op) {
  case XDR_FREE:
    if (sp == ((void *)0)) {
      return ((1));
    }
  case XDR_ENCODE:
    size = strlen(sp);
  break;
  case XDR_DECODE:
    break;
  }
  if (!gssrpc_xdr_u_int(xdrs, &size)) {
    return ((0));
  }
  if (size >= maxsize) {
    return ((0));
  }
  nodesize = size + 1;
  switch (xdrs->x_op) {
  case XDR_DECODE:
    if (nodesize == 0) {
      return ((1));
    }
  if (sp == ((void *)0))
    *cpp = sp = (char *)malloc(nodesize);
  if (sp == ((void *)0)) {
    (void)fprintf(stderr, "xdr_string: out of memory\x0a");
    return ((0));
  }
  sp[size] = 0;
  case XDR_ENCODE:
    return (gssrpc_xdr_opaque(xdrs, sp, size));
  case XDR_FREE:
    free(sp);
  *cpp = ((void *)0);
  return ((1));
  }
  return ((0));
}

c_fn bool_t gssrpc_xdr_wrapstring(XDR * xdrs, char * * cpp) {
  if (gssrpc_xdr_string(xdrs, cpp, (64U * 1024U))) {
    return ((1));
  }
  return ((0));
}

c_tu_end sourceTU

end Krb5.LibRpc.Xdr
