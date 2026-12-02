import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.AuthgssProt

open C99

c_tu_begin sourceTU "src/lib/rpc/authgss_prot.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __u_char;

c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_char u_char;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef __uint32_t uint32_t;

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

c_proto extern bool_t gssrpc_xdr_void(XDR * arg0, void * arg1);

c_proto extern bool_t gssrpc_xdr_u_int(XDR * arg0, u_int * arg1);

c_proto extern bool_t gssrpc_xdr_enum(XDR * arg0, enum_t * arg1);

c_proto extern bool_t gssrpc_xdr_bytes(XDR * arg0, char * * arg1, u_int * arg2, u_int arg3);

c_proto extern bool_t gssrpc_xdr_u_int32(XDR * arg0, uint32_t * arg1);

c_proto extern void gssrpc_xdralloc_create(XDR * arg0, enum xdr_op arg1);

c_proto extern caddr_t gssrpc_xdralloc_getdata(XDR * arg0);

c_proto extern void gssrpc_xdrmem_create(XDR * arg0, caddr_t arg1, u_int arg2, enum xdr_op arg3);

c_proto extern void gssrpc_xdr_free(xdrproc_t arg0, void * arg1);

c_fwd struct gss_ctx_id_struct;

c_typedef struct gss_ctx_id_struct * gss_ctx_id_t;

c_typedef uint32_t gss_uint32;

c_typedef gss_uint32 OM_uint32;

c_struct gss_buffer_desc_struct {
  size_t length;
  void * value;
};

c_typedef struct gss_buffer_desc_struct gss_buffer_desc;

c_typedef struct gss_buffer_desc_struct * gss_buffer_t;

c_typedef OM_uint32 gss_qop_t;

c_proto OM_uint32 gss_get_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 gss_verify_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_qop_t * arg4);

c_proto OM_uint32 gss_wrap(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, gss_buffer_t arg4, int * arg5, gss_buffer_t arg6);

c_proto OM_uint32 gss_unwrap(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, int * arg4, gss_qop_t * arg5);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_typedef enum { RPCSEC_GSS_DATA = 0, RPCSEC_GSS_INIT = 1, RPCSEC_GSS_CONTINUE_INIT = 2, RPCSEC_GSS_DESTROY = 3 } rpc_gss_proc_t;

c_typedef enum { RPCSEC_GSS_SVC_NONE = 1, RPCSEC_GSS_SVC_INTEGRITY = 2, RPCSEC_GSS_SVC_PRIVACY = 3 } rpc_gss_svc_t;

c_struct rpc_gss_cred {
  u_int gc_v;
  rpc_gss_proc_t gc_proc;
  uint32_t gc_seq;
  rpc_gss_svc_t gc_svc;
  gss_buffer_desc gc_ctx;
};

c_struct rpc_gss_init_res {
  gss_buffer_desc gr_ctx;
  uint32_t gr_major;
  uint32_t gr_minor;
  uint32_t gr_win;
  gss_buffer_desc gr_token;
};

c_proto bool_t gssrpc_xdr_rpc_gss_buf(XDR * xdrs, gss_buffer_t arg1, u_int maxsize);

c_proto bool_t gssrpc_xdr_rpc_gss_cred(XDR * xdrs, struct rpc_gss_cred * p);

c_proto bool_t gssrpc_xdr_rpc_gss_init_args(XDR * xdrs, gss_buffer_desc * p);

c_proto bool_t gssrpc_xdr_rpc_gss_init_res(XDR * xdrs, struct rpc_gss_init_res * p);

c_proto bool_t gssrpc_xdr_rpc_gss_data(XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr, gss_ctx_id_t ctx, gss_qop_t qop, rpc_gss_svc_t svc, uint32_t seq);

c_proto bool_t gssrpc_xdr_rpc_gss_wrap_data(XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr, gss_ctx_id_t ctx, gss_qop_t qop, rpc_gss_svc_t svc, uint32_t seq);

c_proto bool_t gssrpc_xdr_rpc_gss_unwrap_data(XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr, gss_ctx_id_t ctx, gss_qop_t qop, rpc_gss_svc_t svc, uint32_t seq);

c_proto void gssrpc_log_debug(const char * fmt, ...);

c_proto void gssrpc_log_status(char * m, OM_uint32 major, OM_uint32 minor);

c_proto void gssrpc_log_hexdump(const u_char * buf, int len, int offset);

c_fn bool_t gssrpc_xdr_rpc_gss_buf(XDR * xdrs, gss_buffer_t buf, u_int maxsize) {
  bool_t xdr_stat;
  u_int tmplen;
  char * cp;
  if (xdrs->x_op != XDR_DECODE) {
    if (buf->length > (2147483647 * 2U + 1U))
      return ((0));
    else
      tmplen = buf->length;
  }
  cp = buf->value;
  xdr_stat = gssrpc_xdr_bytes(xdrs, &cp, &tmplen, maxsize);
  buf->value = cp;
  if (xdr_stat && xdrs->x_op == XDR_DECODE)
    buf->length = tmplen;
  return (xdr_stat);
}

c_fn bool_t gssrpc_xdr_rpc_gss_cred(XDR * xdrs, struct rpc_gss_cred * p) {
  bool_t xdr_stat;
  xdr_stat = (gssrpc_xdr_u_int(xdrs, &p->gc_v) && gssrpc_xdr_enum(xdrs, (enum_t *)&p->gc_proc) && gssrpc_xdr_u_int32(xdrs, &p->gc_seq) && gssrpc_xdr_enum(xdrs, (enum_t *)&p->gc_svc) && gssrpc_xdr_rpc_gss_buf(xdrs, &p->gc_ctx, 400));
  gssrpc_log_debug("xdr_rpc_gss_cred: %s %s (v %d, proc %d, seq %d, svc %d, ctx %p:%d)", (xdrs->x_op == XDR_ENCODE) ? "encode" : "decode", (xdr_stat == (1)) ? "success" : "failure", p->gc_v, p->gc_proc, p->gc_seq, p->gc_svc, p->gc_ctx.value, p->gc_ctx.length);
  return (xdr_stat);
}

c_fn bool_t gssrpc_xdr_rpc_gss_init_args(XDR * xdrs, gss_buffer_desc * p) {
  bool_t xdr_stat;
  xdr_stat = gssrpc_xdr_rpc_gss_buf(xdrs, p, 2048);
  gssrpc_log_debug("xdr_rpc_gss_init_args: %s %s (token %p:%d)", (xdrs->x_op == XDR_ENCODE) ? "encode" : "decode", (xdr_stat == (1)) ? "success" : "failure", p->value, p->length);
  return (xdr_stat);
}

c_fn bool_t gssrpc_xdr_rpc_gss_init_res(XDR * xdrs, struct rpc_gss_init_res * p) {
  bool_t xdr_stat;
  xdr_stat = (gssrpc_xdr_rpc_gss_buf(xdrs, &p->gr_ctx, 2048) && gssrpc_xdr_u_int32(xdrs, &p->gr_major) && gssrpc_xdr_u_int32(xdrs, &p->gr_minor) && gssrpc_xdr_u_int32(xdrs, &p->gr_win) && gssrpc_xdr_rpc_gss_buf(xdrs, &p->gr_token, 2048));
  gssrpc_log_debug("xdr_rpc_gss_init_res %s %s (ctx %p:%d, maj %d, min %d, win %d, token %p:%d)", (xdrs->x_op == XDR_ENCODE) ? "encode" : "decode", (xdr_stat == (1)) ? "success" : "failure", p->gr_ctx.value, p->gr_ctx.length, p->gr_major, p->gr_minor, p->gr_win, p->gr_token.value, p->gr_token.length);
  return (xdr_stat);
}

c_fn bool_t gssrpc_xdr_rpc_gss_wrap_data(XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr, gss_ctx_id_t ctx, gss_qop_t qop, rpc_gss_svc_t svc, uint32_t seq) {
  XDR tmpxdrs;
  gss_buffer_desc databuf;
  gss_buffer_desc wrapbuf;
  OM_uint32 maj_stat;
  OM_uint32 min_stat;
  int conf_state;
  bool_t xdr_stat;
  gssrpc_xdralloc_create(&tmpxdrs, XDR_ENCODE);
  xdr_stat = (0);
  if (!gssrpc_xdr_u_int32(&tmpxdrs, &seq) || !(*xdr_func)(&tmpxdrs, xdr_ptr))
    goto errout;
  databuf.length = (*(&tmpxdrs)->x_ops->x_getpostn)(&tmpxdrs);
  databuf.value = gssrpc_xdralloc_getdata(&tmpxdrs);
  if (svc == RPCSEC_GSS_SVC_INTEGRITY) {
    u_int mem_budget = (64U * 1024U * 1024U);
    if (!gssrpc_xdr_rpc_gss_buf(xdrs, &databuf, mem_budget))
      goto errout;
    mem_budget -= databuf.length;
    maj_stat = gss_get_mic(&min_stat, ctx, qop, &databuf, &wrapbuf);
    if (maj_stat != 0) {
      gssrpc_log_debug("gss_get_mic failed");
      goto errout;
    }
    xdr_stat = gssrpc_xdr_rpc_gss_buf(xdrs, &wrapbuf, mem_budget);
    gss_release_buffer(&min_stat, &wrapbuf);
  } else
    if (svc == RPCSEC_GSS_SVC_PRIVACY) {
      maj_stat = gss_wrap(&min_stat, ctx, (1), qop, &databuf, &conf_state, &wrapbuf);
      if (maj_stat != 0) {
        gssrpc_log_status("gss_wrap", maj_stat, min_stat);
        goto errout;
      }
      xdr_stat = gssrpc_xdr_rpc_gss_buf(xdrs, &wrapbuf, (64U * 1024U * 1024U));
      gss_release_buffer(&min_stat, &wrapbuf);
    }
  errout:
  if ((&tmpxdrs)->x_ops->x_destroy)
    (*(&tmpxdrs)->x_ops->x_destroy)(&tmpxdrs);
  return (xdr_stat);
}

c_fn bool_t gssrpc_xdr_rpc_gss_unwrap_data(XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr, gss_ctx_id_t ctx, gss_qop_t qop, rpc_gss_svc_t svc, uint32_t seq) {
  XDR tmpxdrs;
  gss_buffer_desc databuf;
  gss_buffer_desc wrapbuf;
  OM_uint32 maj_stat;
  OM_uint32 min_stat;
  uint32_t seq_num;
  int conf_state;
  gss_qop_t qop_state;
  bool_t xdr_stat;
  if (xdr_func == gssrpc_xdr_void || xdr_ptr == ((void *)0))
    return ((1));
  memset(&databuf, 0, (sizeof((databuf))));
  memset(&wrapbuf, 0, (sizeof((wrapbuf))));
  if (svc == RPCSEC_GSS_SVC_INTEGRITY) {
    u_int mem_budget = (64U * 1024U * 1024U);
    if (!gssrpc_xdr_rpc_gss_buf(xdrs, &databuf, mem_budget)) {
      gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_rpc_gss_buf, &databuf);
      gssrpc_log_debug("xdr decode databody_integ failed");
      return ((0));
    }
    mem_budget -= databuf.length;
    if (!gssrpc_xdr_rpc_gss_buf(xdrs, &wrapbuf, mem_budget)) {
      gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_rpc_gss_buf, &wrapbuf);
      gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_rpc_gss_buf, &databuf);
      gssrpc_log_debug("xdr decode checksum failed");
      return ((0));
    }
    maj_stat = gss_verify_mic(&min_stat, ctx, &databuf, &wrapbuf, &qop_state);
    free(wrapbuf.value);
    if (maj_stat != 0 || qop_state != qop) {
      gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_rpc_gss_buf, &databuf);
      gssrpc_log_status("gss_verify_mic", maj_stat, min_stat);
      return ((0));
    }
  } else
    if (svc == RPCSEC_GSS_SVC_PRIVACY) {
      if (!gssrpc_xdr_rpc_gss_buf(xdrs, &wrapbuf, (64U * 1024U * 1024U))) {
        gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_rpc_gss_buf, &wrapbuf);
        gssrpc_log_debug("xdr decode databody_priv failed");
        return ((0));
      }
      maj_stat = gss_unwrap(&min_stat, ctx, &wrapbuf, &databuf, &conf_state, &qop_state);
      free(wrapbuf.value);
      if (maj_stat != 0 || qop_state != qop || conf_state != (1)) {
        gss_release_buffer(&min_stat, &databuf);
        gssrpc_log_status("gss_unwrap", maj_stat, min_stat);
        return ((0));
      }
    }
  gssrpc_xdrmem_create(&tmpxdrs, databuf.value, databuf.length, XDR_DECODE);
  xdr_stat = (gssrpc_xdr_u_int32(&tmpxdrs, &seq_num) && (*xdr_func)(&tmpxdrs, xdr_ptr));
  if ((&tmpxdrs)->x_ops->x_destroy)
    (*(&tmpxdrs)->x_ops->x_destroy)(&tmpxdrs);
  if (svc == RPCSEC_GSS_SVC_INTEGRITY)
    gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_rpc_gss_buf, &databuf);
  else
    if (svc == RPCSEC_GSS_SVC_PRIVACY)
      gss_release_buffer(&min_stat, &databuf);
  if (xdr_stat == (1) && seq_num != seq) {
    gssrpc_log_debug("wrong sequence number in databody");
    return ((0));
  }
  return (xdr_stat);
}

c_fn bool_t gssrpc_xdr_rpc_gss_data(XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr, gss_ctx_id_t ctx, gss_qop_t qop, rpc_gss_svc_t svc, uint32_t seq) {
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    return (gssrpc_xdr_rpc_gss_wrap_data(xdrs, xdr_func, xdr_ptr, ctx, qop, svc, seq));
  case XDR_DECODE:
    return (gssrpc_xdr_rpc_gss_unwrap_data(xdrs, xdr_func, xdr_ptr, ctx, qop, svc, seq));
  case XDR_FREE:
    return ((1));
  }
  return ((0));
}

c_fn void gssrpc_log_debug(const char * fmt, ...) {
}

c_fn void gssrpc_log_status(char * m, OM_uint32 maj_stat, OM_uint32 min_stat) {
}

c_fn void gssrpc_log_hexdump(const u_char * buf, int len, int offset) {
}

c_tu_end sourceTU

end Krb5.LibRpc.AuthgssProt
