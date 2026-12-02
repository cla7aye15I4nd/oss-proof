import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.XdrStdio

open C99

c_tu_begin sourceTU "src/lib/rpc/xdr_stdio.c"


c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_typedef __uint32_t uint32_t;

c_typedef int32_t rpc_inline_t;

c_typedef int bool_t;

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

c_proto extern int fflush(FILE * __stream);

c_pp "extern unsigned long fread(void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fread(void * __ptr, size_t __size, size_t __n, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

c_pp "extern int fseek(FILE *, long, int) __attribute__((nonnull(1)));"
c_proto extern int fseek(FILE * __stream, long __off, int __whence);

c_pp "extern long ftell(FILE *) __attribute__((nonnull(1)));"
c_proto extern long ftell(FILE * __stream);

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

c_proto extern void gssrpc_xdrstdio_create(XDR * arg0, FILE * arg1, enum xdr_op arg2);

c_proto static bool_t xdrstdio_getlong(XDR * arg0, long * arg1);

c_proto static bool_t xdrstdio_putlong(XDR * arg0, long * arg1);

c_proto static bool_t xdrstdio_getbytes(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto static bool_t xdrstdio_putbytes(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto static u_int xdrstdio_getpos(XDR * arg0);

c_proto static bool_t xdrstdio_setpos(XDR * arg0, u_int arg1);

c_proto static rpc_inline_t * xdrstdio_inline(XDR * arg0, int arg1);

c_proto static void xdrstdio_destroy(XDR * arg0);

c_global static struct xdr_ops xdrstdio_ops = { xdrstdio_getlong, xdrstdio_putlong, xdrstdio_getbytes, xdrstdio_putbytes, xdrstdio_getpos, xdrstdio_setpos, xdrstdio_inline, xdrstdio_destroy };

c_fn void gssrpc_xdrstdio_create(XDR * xdrs, FILE * file, enum xdr_op op) {
  xdrs->x_op = op;
  xdrs->x_ops = &xdrstdio_ops;
  xdrs->x_private = (caddr_t)file;
  xdrs->x_handy = 0;
  xdrs->x_base = 0;
}

c_fn static void xdrstdio_destroy(XDR * xdrs) {
  (void)fflush((FILE *)xdrs->x_private);
}

c_fn static bool_t xdrstdio_getlong(XDR * xdrs, long * lp) {
  uint32_t tmp;
  if (fread((caddr_t)&tmp, (sizeof(uint32_t)), 1, (FILE *)xdrs->x_private) != 1)
    return ((0));
  *lp = (long)__bswap_32(tmp);
  return ((1));
}

c_fn static bool_t xdrstdio_putlong(XDR * xdrs, long * lp) {
  uint32_t mycopy = __bswap_32((uint32_t)*lp);
  if (fwrite((caddr_t)&mycopy, (sizeof(uint32_t)), 1, (FILE *)xdrs->x_private) != 1)
    return ((0));
  return ((1));
}

c_fn static bool_t xdrstdio_getbytes(XDR * xdrs, caddr_t addr, u_int len) {
  if ((len != 0) && (fread(addr, (size_t)len, 1, (FILE *)xdrs->x_private) != 1))
    return ((0));
  return ((1));
}

c_fn static bool_t xdrstdio_putbytes(XDR * xdrs, caddr_t addr, u_int len) {
  if ((len != 0) && (fwrite(addr, (size_t)len, 1, (FILE *)xdrs->x_private) != 1))
    return ((0));
  return ((1));
}

c_fn static u_int xdrstdio_getpos(XDR * xdrs) {
  return ((u_int)ftell((FILE *)xdrs->x_private));
}

c_fn static bool_t xdrstdio_setpos(XDR * xdrs, u_int pos) {
  return ((fseek((FILE *)xdrs->x_private, (long)pos, 0) < 0) ? (0) : (1));
}

c_fn static rpc_inline_t * xdrstdio_inline(XDR * xdrs, int len) {
  return (((void *)0));
}

c_tu_end sourceTU

end Krb5.LibRpc.XdrStdio
