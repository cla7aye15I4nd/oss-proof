import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.XdrReference

open C99

c_tu_begin sourceTU "src/lib/rpc/xdr_reference.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __u_int;

c_typedef int __int32_t;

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

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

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

c_proto extern bool_t gssrpc_xdr_bool(XDR * arg0, bool_t * arg1);

c_proto extern bool_t gssrpc_xdr_reference(XDR * arg0, caddr_t * arg1, u_int arg2, xdrproc_t arg3);

c_proto extern bool_t gssrpc_xdr_pointer(XDR * arg0, char * * arg1, u_int arg2, xdrproc_t arg3);

c_fn bool_t gssrpc_xdr_reference(XDR * xdrs, caddr_t * pp, u_int size, xdrproc_t proc) {
  caddr_t loc = *pp;
  bool_t stat;
  if (loc == ((void *)0))
    switch (xdrs->x_op) {
    case XDR_FREE:
      return ((1));
    case XDR_DECODE:
      *pp = loc = (caddr_t)malloc(size);
    if (loc == ((void *)0)) {
      (void)fprintf(stderr, "xdr_reference: out of memory\x0a");
      return ((0));
    }
    memset(loc, 0, size);
    break;
    case XDR_ENCODE:
      break;
    }
  stat = (*proc)(xdrs, loc);
  if (xdrs->x_op == XDR_FREE) {
    free(loc);
    *pp = ((void *)0);
  }
  return (stat);
}

c_fn bool_t gssrpc_xdr_pointer(XDR * xdrs, char * * objpp, u_int obj_size, xdrproc_t xdr_obj) {
  bool_t more_data;
  more_data = (*objpp != ((void *)0));
  if (!gssrpc_xdr_bool(xdrs, &more_data)) {
    return ((0));
  }
  if (!more_data) {
    *objpp = ((void *)0);
    return ((1));
  }
  return (gssrpc_xdr_reference(xdrs, objpp, obj_size, xdr_obj));
}

c_tu_end sourceTU

end Krb5.LibRpc.XdrReference
