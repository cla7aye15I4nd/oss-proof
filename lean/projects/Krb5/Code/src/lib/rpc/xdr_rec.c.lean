import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.XdrRec

open C99

c_tu_begin sourceTU "src/lib/rpc/xdr_rec.c"


c_typedef unsigned long size_t;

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

c_typedef __u_int u_int;

c_typedef __u_long u_long;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_typedef __uint32_t uint32_t;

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

c_proto extern void gssrpc_xdrrec_create(XDR * xdrs, u_int arg1, u_int arg2, caddr_t arg3, int (*arg4)(caddr_t, caddr_t, int), int (*arg5)(caddr_t, caddr_t, int));

c_proto extern bool_t gssrpc_xdrrec_endofrecord(XDR * arg0, bool_t arg1);

c_proto extern bool_t gssrpc_xdrrec_skiprecord(XDR * xdrs);

c_proto extern bool_t gssrpc_xdrrec_eof(XDR * xdrs);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_typedef unsigned long uintptr_t;

c_proto static bool_t xdrrec_getlong(XDR * arg0, long * arg1);

c_proto static bool_t xdrrec_putlong(XDR * arg0, long * arg1);

c_proto static bool_t xdrrec_getbytes(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto static bool_t xdrrec_putbytes(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto static u_int xdrrec_getpos(XDR * arg0);

c_proto static bool_t xdrrec_setpos(XDR * arg0, u_int arg1);

c_proto static rpc_inline_t * xdrrec_inline(XDR * arg0, int arg1);

c_proto static void xdrrec_destroy(XDR * arg0);

c_global static struct xdr_ops xdrrec_ops = { xdrrec_getlong, xdrrec_putlong, xdrrec_getbytes, xdrrec_putbytes, xdrrec_getpos, xdrrec_setpos, xdrrec_inline, xdrrec_destroy };

c_struct rec_strm {
  caddr_t tcp_handle;
  caddr_t the_buffer;
  int (*writeit)(caddr_t, caddr_t, int);
  caddr_t out_base;
  caddr_t out_finger;
  caddr_t out_boundry;
  caddr_t frag_header;
  bool_t frag_sent;
  int (*readit)(caddr_t, caddr_t, int);
  uint32_t in_size;
  caddr_t in_base;
  caddr_t in_finger;
  caddr_t in_boundry;
  int32_t fbtbc;
  bool_t last_frag;
  u_int sendsize;
  u_int recvsize;
};

c_typedef struct rec_strm RECSTREAM;

c_proto static u_int fix_buf_size(u_int arg0);

c_proto static bool_t flush_out(RECSTREAM * arg0, bool_t arg1);

c_proto static bool_t get_input_bytes(RECSTREAM * arg0, caddr_t arg1, int arg2);

c_proto static bool_t set_input_fragment(RECSTREAM * arg0);

c_proto static bool_t skip_input_bytes(RECSTREAM * arg0, int32_t arg1);

c_fn void gssrpc_xdrrec_create(XDR * xdrs, u_int sendsize, u_int recvsize, caddr_t tcp_handle, int (*readit)(caddr_t, caddr_t, int), int (*writeit)(caddr_t, caddr_t, int)) {
  RECSTREAM * rstrm = malloc((sizeof(RECSTREAM)));
  if (rstrm == ((void *)0)) {
    (void)fprintf(stderr, "xdrrec_create: out of memory\x0a");
    return;
  }
  rstrm->sendsize = sendsize = fix_buf_size(sendsize);
  rstrm->recvsize = recvsize = fix_buf_size(recvsize);
  rstrm->the_buffer = malloc(sendsize + recvsize + (4));
  if (rstrm->the_buffer == ((void *)0)) {
    (void)fprintf(stderr, "xdrrec_create: out of memory\x0a");
    free((caddr_t)rstrm);
    return;
  }
  for (rstrm->out_base = rstrm->the_buffer; (u_long)rstrm->out_base % (4) != 0; rstrm->out_base++)
    ;
  rstrm->in_base = rstrm->out_base + sendsize;
  xdrs->x_ops = &xdrrec_ops;
  xdrs->x_private = (caddr_t)rstrm;
  rstrm->tcp_handle = tcp_handle;
  rstrm->readit = readit;
  rstrm->writeit = writeit;
  rstrm->out_finger = rstrm->out_boundry = rstrm->out_base;
  rstrm->frag_header = rstrm->out_base;
  rstrm->out_finger += (4);
  rstrm->out_boundry += sendsize;
  rstrm->frag_sent = (0);
  rstrm->in_size = recvsize;
  rstrm->in_boundry = rstrm->in_base;
  rstrm->in_finger = (rstrm->in_boundry += recvsize);
  rstrm->fbtbc = 0;
  rstrm->last_frag = (1);
}

c_fn static bool_t xdrrec_getlong(XDR * xdrs, long * lp) {
  RECSTREAM * rstrm = xdrs->x_private;
  uint32_t mylong;
  if ((rstrm->fbtbc >= (4)) && (((long)rstrm->in_boundry - (long)rstrm->in_finger) >= (4))) {
    memcpy(&mylong, rstrm->in_finger, (4));
    *lp = (long)(int32_t)__bswap_32(mylong);
    rstrm->fbtbc -= (4);
    rstrm->in_finger += (4);
  } else {
    if (!xdrrec_getbytes(xdrs, (caddr_t)&mylong, (4)))
      return ((0));
    *lp = (long)(int32_t)__bswap_32(mylong);
  }
  return ((1));
}

c_fn static bool_t xdrrec_putlong(XDR * xdrs, long * lp) {
  RECSTREAM * rstrm = xdrs->x_private;
  uint32_t mylong;
  if (rstrm->out_boundry - rstrm->out_finger < (4)) {
    rstrm->frag_sent = (1);
    if (!flush_out(rstrm, (0)))
      return ((0));
  }
  mylong = __bswap_32((uint32_t)(*lp));
  memcpy(rstrm->out_finger, &mylong, (4));
  rstrm->out_finger += (4);
  return ((1));
}

c_fn static bool_t xdrrec_getbytes(XDR * xdrs, caddr_t addr, u_int len) {
  RECSTREAM * rstrm = xdrs->x_private;
  u_int current;
  while (len > 0) {
    current = rstrm->fbtbc;
    if (current == 0) {
      if (rstrm->last_frag)
        return ((0));
      if (!set_input_fragment(rstrm))
        return ((0));
      continue;
    }
    current = (len < current) ? len : current;
    if (!get_input_bytes(rstrm, addr, current))
      return ((0));
    addr += current;
    rstrm->fbtbc -= current;
    len -= current;
  }
  return ((1));
}

c_fn static bool_t xdrrec_putbytes(XDR * xdrs, caddr_t addr, u_int len) {
  RECSTREAM * rstrm = xdrs->x_private;
  size_t current;
  while (len > 0) {
    current = (size_t)((long)rstrm->out_boundry - (long)rstrm->out_finger);
    current = (len < current) ? len : current;
    memmove(rstrm->out_finger, addr, current);
    rstrm->out_finger += current;
    addr += current;
    len -= current;
    if (rstrm->out_finger == rstrm->out_boundry) {
      rstrm->frag_sent = (1);
      if (!flush_out(rstrm, (0)))
        return ((0));
    }
  }
  return ((1));
}

c_fn static u_int xdrrec_getpos(XDR * xdrs) {
  RECSTREAM * rstrm = xdrs->x_private;
  int pos;
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    pos = rstrm->out_finger - rstrm->out_base - (4);
  break;
  case XDR_DECODE:
    pos = rstrm->in_boundry - rstrm->in_finger - (4);
  break;
  default:
    pos = -1;
  break;
  }
  return ((u_int)pos);
}

c_fn static bool_t xdrrec_setpos(XDR * xdrs, u_int pos) {
  RECSTREAM * rstrm = xdrs->x_private;
  u_int currpos = xdrrec_getpos(xdrs);
  int delta = currpos - pos;
  caddr_t newpos;
  if ((int)currpos != -1)
    switch (xdrs->x_op) {
    case XDR_ENCODE:
      newpos = rstrm->out_finger - delta;
    if ((newpos > (caddr_t)(rstrm->frag_header)) && (newpos < rstrm->out_boundry)) {
      rstrm->out_finger = newpos;
      return ((1));
    }
    break;
    case XDR_DECODE:
      newpos = rstrm->in_finger - delta;
    if ((delta < (int)(rstrm->fbtbc)) && (newpos <= rstrm->in_boundry) && (newpos >= rstrm->in_base)) {
      rstrm->in_finger = newpos;
      rstrm->fbtbc -= delta;
      return ((1));
    }
    break;
    case XDR_FREE:
      break;
    }
  return ((0));
}

c_fn static rpc_inline_t * xdrrec_inline(XDR * xdrs, int len) {
  RECSTREAM * rstrm = xdrs->x_private;
  rpc_inline_t * buf = ((void *)0);
  if (len < 0)
    return ((0));
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    if (len <= (rstrm->out_boundry - rstrm->out_finger) && ((uintptr_t)rstrm->out_finger % (4)) == 0) {
      buf = (rpc_inline_t *)(void *)rstrm->out_finger;
      rstrm->out_finger += len;
    }
  break;
  case XDR_DECODE:
    if ((len <= rstrm->fbtbc) && (len <= (rstrm->in_boundry - rstrm->in_finger)) && ((uintptr_t)rstrm->in_finger % (4)) == 0) {
      buf = (rpc_inline_t *)(void *)rstrm->in_finger;
      rstrm->fbtbc -= len;
      rstrm->in_finger += len;
    }
  break;
  case XDR_FREE:
    break;
  }
  return (buf);
}

c_fn static void xdrrec_destroy(XDR * xdrs) {
  RECSTREAM * rstrm = xdrs->x_private;
  free(rstrm->the_buffer);
  free((caddr_t)rstrm);
}

c_fn bool_t gssrpc_xdrrec_skiprecord(XDR * xdrs) {
  RECSTREAM * rstrm = xdrs->x_private;
  while (rstrm->fbtbc > 0 || (!rstrm->last_frag)) {
    if (!skip_input_bytes(rstrm, rstrm->fbtbc))
      return ((0));
    rstrm->fbtbc = 0;
    if ((!rstrm->last_frag) && (!set_input_fragment(rstrm)))
      return ((0));
  }
  rstrm->last_frag = (0);
  return ((1));
}

c_fn bool_t gssrpc_xdrrec_eof(XDR * xdrs) {
  RECSTREAM * rstrm = xdrs->x_private;
  while (rstrm->fbtbc > 0 || (!rstrm->last_frag)) {
    if (!skip_input_bytes(rstrm, rstrm->fbtbc))
      return ((1));
    rstrm->fbtbc = 0;
    if ((!rstrm->last_frag) && (!set_input_fragment(rstrm)))
      return ((1));
  }
  if (rstrm->in_finger == rstrm->in_boundry)
    return ((1));
  return ((0));
}

c_fn bool_t gssrpc_xdrrec_endofrecord(XDR * xdrs, bool_t sendnow) {
  RECSTREAM * rstrm = xdrs->x_private;
  uint32_t len;
  uint32_t hdr;
  if (sendnow || rstrm->frag_sent || ((long)rstrm->out_finger + (4) >= (long)rstrm->out_boundry)) {
    rstrm->frag_sent = (0);
    return (flush_out(rstrm, (1)));
  }
  len = (long)(rstrm->out_finger) - (long)(rstrm->frag_header) - (4);
  hdr = __bswap_32((uint32_t)len | ((uint32_t)(1UL << 31)));
  memcpy(rstrm->frag_header, &hdr, (sizeof((hdr))));
  rstrm->frag_header = rstrm->out_finger;
  rstrm->out_finger += (4);
  return ((1));
}

c_fn static bool_t flush_out(RECSTREAM * rstrm, bool_t eor) {
  uint32_t eormask = (eor == (1)) ? ((uint32_t)(1UL << 31)) : 0;
  uint32_t len = (u_long)(rstrm->out_finger) - (u_long)(rstrm->frag_header) - (4);
  uint32_t hdr = __bswap_32(len | eormask);
  memcpy(rstrm->frag_header, &hdr, (sizeof((hdr))));
  len = (u_long)(rstrm->out_finger) - (u_long)(rstrm->out_base);
  if ((*(rstrm->writeit))(rstrm->tcp_handle, rstrm->out_base, (int)len) != (int)len)
    return ((0));
  rstrm->frag_header = rstrm->out_base;
  rstrm->out_finger = (caddr_t)rstrm->out_base + (4);
  return ((1));
}

c_fn static bool_t fill_input_buf(RECSTREAM * rstrm) {
  caddr_t where;
  u_int i;
  int len;
  where = rstrm->in_base;
  i = (u_int)((u_long)rstrm->in_boundry % (4));
  where += i;
  len = rstrm->in_size - i;
  if ((len = (*(rstrm->readit))(rstrm->tcp_handle, where, len)) == -1)
    return ((0));
  rstrm->in_finger = where;
  where += len;
  rstrm->in_boundry = where;
  return ((1));
}

c_fn static bool_t get_input_bytes(RECSTREAM * rstrm, caddr_t addr, int len) {
  size_t current;
  while (len > 0) {
    current = (size_t)((long)rstrm->in_boundry - (long)rstrm->in_finger);
    if (current == 0) {
      if (!fill_input_buf(rstrm))
        return ((0));
      continue;
    }
    current = ((size_t)len < current) ? (size_t)len : current;
    memmove(addr, rstrm->in_finger, current);
    rstrm->in_finger += current;
    addr += current;
    len -= current;
  }
  return ((1));
}

c_fn static bool_t set_input_fragment(RECSTREAM * rstrm) {
  uint32_t header;
  if (!get_input_bytes(rstrm, (caddr_t)&header, (sizeof((header)))))
    return ((0));
  header = __bswap_32(header);
  rstrm->last_frag = ((header & ((uint32_t)(1UL << 31))) == 0) ? (0) : (1);
  rstrm->fbtbc = header & (~((uint32_t)(1UL << 31)));
  return ((1));
}

c_fn static bool_t skip_input_bytes(RECSTREAM * rstrm, int32_t cnt) {
  int current;
  while (cnt > 0) {
    current = (int)((long)rstrm->in_boundry - (long)rstrm->in_finger);
    if (current == 0) {
      if (!fill_input_buf(rstrm))
        return ((0));
      continue;
    }
    current = (cnt < current) ? cnt : current;
    rstrm->in_finger += current;
    cnt -= current;
  }
  return ((1));
}

c_fn static u_int fix_buf_size(u_int s) {
  if (s < 100)
    s = 4000;
  return (((((s) + (4) - 1) / (4)) * (4)));
}

c_tu_end sourceTU

end Krb5.LibRpc.XdrRec
