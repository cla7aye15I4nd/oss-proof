import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.AuthGssapiMisc

open C99

c_tu_begin sourceTU "src/lib/rpc/auth_gssapi_misc.c"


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

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int putc(int, FILE *) __attribute__((nonnull(2)));"
c_proto extern int putc(int __c, FILE * __stream);

c_pp "extern int fputs(const char *restrict, FILE *restrict) __attribute__((nonnull(2)));"
c_proto extern int fputs(const char * __s, FILE * __stream);

c_pp "extern unsigned long fwrite(const void *restrict, size_t, size_t, FILE *restrict) __attribute__((nonnull(4)));"
c_proto extern unsigned long fwrite(const void * __ptr, size_t __size, size_t __n, FILE * __s);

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

c_proto extern bool_t gssrpc_xdr_bytes(XDR * arg0, char * * arg1, u_int * arg2, u_int arg3);

c_proto extern bool_t gssrpc_xdr_u_int32(XDR * arg0, uint32_t * arg1);

c_proto extern void gssrpc_xdralloc_create(XDR * arg0, enum xdr_op arg1);

c_proto extern caddr_t gssrpc_xdralloc_getdata(XDR * arg0);

c_proto extern void gssrpc_xdrmem_create(XDR * arg0, caddr_t arg1, u_int arg2, enum xdr_op arg3);

c_fwd struct gss_ctx_id_struct;

c_typedef struct gss_ctx_id_struct * gss_ctx_id_t;

c_typedef uint32_t gss_uint32;

c_typedef gss_uint32 OM_uint32;

c_struct gss_OID_desc_struct {
  OM_uint32 length;
  void * elements;
};

c_typedef struct gss_OID_desc_struct * gss_OID;

c_struct gss_buffer_desc_struct {
  size_t length;
  void * value;
};

c_typedef struct gss_buffer_desc_struct gss_buffer_desc;

c_typedef struct gss_buffer_desc_struct * gss_buffer_t;

c_proto OM_uint32 gss_display_status(OM_uint32 * arg0, OM_uint32 arg1, int arg2, gss_OID arg3, OM_uint32 * arg4, gss_buffer_t arg5);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_proto OM_uint32 gss_seal(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, int arg3, gss_buffer_t arg4, int * arg5, gss_buffer_t arg6);

c_proto OM_uint32 gss_unseal(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, int * arg4, int * arg5);

c_struct _auth_gssapi_creds {
  uint32_t version;
  bool_t auth_msg;
  gss_buffer_desc client_handle;
};

c_typedef struct _auth_gssapi_creds auth_gssapi_creds;

c_struct _auth_gssapi_init_arg {
  uint32_t version;
  gss_buffer_desc token;
};

c_typedef struct _auth_gssapi_init_arg auth_gssapi_init_arg;

c_struct _auth_gssapi_init_res {
  uint32_t version;
  gss_buffer_desc client_handle;
  OM_uint32 gss_major;
  OM_uint32 gss_minor;
  gss_buffer_desc token;
  gss_buffer_desc signed_isn;
};

c_typedef struct _auth_gssapi_init_res auth_gssapi_init_res;

c_proto bool_t gssrpc_xdr_gss_buf(XDR * arg0, gss_buffer_t arg1);

c_proto bool_t gssrpc_xdr_authgssapi_creds(XDR * arg0, auth_gssapi_creds * arg1);

c_proto bool_t gssrpc_xdr_authgssapi_init_arg(XDR * arg0, auth_gssapi_init_arg * arg1);

c_proto bool_t gssrpc_xdr_authgssapi_init_res(XDR * arg0, auth_gssapi_init_res * arg1);

c_proto bool_t gssrpc_auth_gssapi_wrap_data(OM_uint32 * major, OM_uint32 * minor, gss_ctx_id_t context, uint32_t seq_num, XDR * out_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr);

c_proto bool_t gssrpc_auth_gssapi_unwrap_data(OM_uint32 * major, OM_uint32 * minor, gss_ctx_id_t context, uint32_t seq_num, XDR * in_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr);

c_proto void gssrpc_auth_gssapi_display_status(char * msg, OM_uint32 major, OM_uint32 minor);

c_proto bool_t gssrpc_auth_gssapi_seal_seq(gss_ctx_id_t context, uint32_t seq_num, gss_buffer_t out_buf);

c_proto bool_t gssrpc_auth_gssapi_unseal_seq(gss_ctx_id_t context, gss_buffer_t in_buf, uint32_t * seq_num);

c_proto extern void gssrpcint_printf(const char * format, ...);

c_global int gssrpc_misc_debug_gssapi = 0;

c_proto static void auth_gssapi_display_status_1(char * arg0, OM_uint32 arg1, int arg2, int arg3);

c_fn bool_t gssrpc_xdr_gss_buf(XDR * xdrs, gss_buffer_t buf) {
  bool_t result;
  unsigned int length = buf->length;
  char * cp = buf->value;
  result = gssrpc_xdr_bytes(xdrs, &cp, &length, (xdrs->x_op == XDR_DECODE && buf->value == ((void *)0)) ? (64U * 1024U * 1024U) : (unsigned int)buf->length);
  buf->value = cp;
  buf->length = length;
  return result;
}

c_fn bool_t gssrpc_xdr_authgssapi_creds(XDR * xdrs, auth_gssapi_creds * creds) {
  if (!gssrpc_xdr_u_int32(xdrs, &creds->version) || !gssrpc_xdr_bool(xdrs, &creds->auth_msg) || !gssrpc_xdr_gss_buf(xdrs, &creds->client_handle))
    return (0);
  return (1);
}

c_fn bool_t gssrpc_xdr_authgssapi_init_arg(XDR * xdrs, auth_gssapi_init_arg * init_arg) {
  if (!gssrpc_xdr_u_int32(xdrs, &init_arg->version) || !gssrpc_xdr_gss_buf(xdrs, &init_arg->token))
    return (0);
  return (1);
}

c_fn bool_t gssrpc_xdr_authgssapi_init_res(XDR * xdrs, auth_gssapi_init_res * init_res) {
  if (!gssrpc_xdr_u_int32(xdrs, &init_res->version) || !gssrpc_xdr_gss_buf(xdrs, &init_res->client_handle) || !gssrpc_xdr_u_int32(xdrs, &init_res->gss_major) || !gssrpc_xdr_u_int32(xdrs, &init_res->gss_minor) || !gssrpc_xdr_gss_buf(xdrs, &init_res->token) || !gssrpc_xdr_gss_buf(xdrs, &init_res->signed_isn))
    return (0);
  return (1);
}

c_fn bool_t gssrpc_auth_gssapi_seal_seq(gss_ctx_id_t context, uint32_t seq_num, gss_buffer_t out_buf) {
  gss_buffer_desc in_buf;
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  uint32_t nl_seq_num;
  nl_seq_num = __bswap_32(seq_num);
  in_buf.length = (sizeof(uint32_t));
  in_buf.value = (char *)&nl_seq_num;
  gssstat = gss_seal(&minor_stat, context, 0, 0, &in_buf, ((void *)0), out_buf);
  if (gssstat != 0) {
    if (gssrpc_misc_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_seal_seq: failed\x0a");
    if (gssrpc_misc_debug_gssapi)
      gssrpc_auth_gssapi_display_status("sealing sequence number", gssstat, minor_stat);
    return (0);
  }
  return (1);
}

c_fn bool_t gssrpc_auth_gssapi_unseal_seq(gss_ctx_id_t context, gss_buffer_t in_buf, uint32_t * seq_num) {
  gss_buffer_desc out_buf;
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  uint32_t nl_seq_num;
  gssstat = gss_unseal(&minor_stat, context, in_buf, &out_buf, ((void *)0), ((void *)0));
  if (gssstat != 0) {
    if (gssrpc_misc_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_unseal_seq: failed\x0a");
    if (gssrpc_misc_debug_gssapi)
      gssrpc_auth_gssapi_display_status("unsealing sequence number", gssstat, minor_stat);
    return (0);
  } else
    if (out_buf.length != (sizeof(uint32_t))) {
      if (gssrpc_misc_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_unseal_seq: unseal gave %d bytes\x0a", (int)out_buf.length);
      gss_release_buffer(&minor_stat, &out_buf);
      return (0);
    }
  nl_seq_num = *((uint32_t *)out_buf.value);
  *seq_num = (uint32_t)__bswap_32(nl_seq_num);
  gss_release_buffer(&minor_stat, &out_buf);
  return (1);
}

c_fn void gssrpc_auth_gssapi_display_status(char * msg, OM_uint32 major, OM_uint32 minor) {
  auth_gssapi_display_status_1(msg, major, 1, 0);
  auth_gssapi_display_status_1(msg, minor, 2, 0);
}

c_fn static void auth_gssapi_display_status_1(char * m, OM_uint32 code, int type, int rec) {
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  gss_buffer_desc msg;
  OM_uint32 msg_ctx;
  msg_ctx = 0;
  while (1) {
    gssstat = gss_display_status(&minor_stat, code, type, ((gss_OID)0), &msg_ctx, &msg);
    if (gssstat != 0) {
      if (!rec) {
        auth_gssapi_display_status_1(m, gssstat, 1, 1);
        auth_gssapi_display_status_1(m, minor_stat, 2, 1);
      } else {
        fputs("GSS-API authentication error ", stderr);
        fwrite(msg.value, msg.length, 1, stderr);
        fputs(": recursive failure!\x0a", stderr);
      }
      return;
    }
    fprintf(stderr, "GSS-API authentication error %s: ", m);
    fwrite(msg.value, msg.length, 1, stderr);
    putc('\x0a', stderr);
    if (gssrpc_misc_debug_gssapi)
      gssrpcint_printf("GSS-API authentication error %s: %*s\x0a", m, (int)msg.length, (char *)msg.value);
    (void)gss_release_buffer(&minor_stat, &msg);
    if (!msg_ctx)
      break;
  }
}

c_fn bool_t gssrpc_auth_gssapi_wrap_data(OM_uint32 * major, OM_uint32 * minor, gss_ctx_id_t context, uint32_t seq_num, XDR * out_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  gss_buffer_desc in_buf;
  gss_buffer_desc out_buf = { 0, 0 };
  XDR temp_xdrs;
  int conf_state;
  unsigned int length;
  char * cp;
  bool_t success = (0);
  if (gssrpc_misc_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_wrap_data: starting\x0a");
  *major = 0;
  *minor = 0;
  gssrpc_xdralloc_create(&temp_xdrs, XDR_ENCODE);
  if (gssrpc_misc_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_wrap_data: encoding seq_num %d\x0a", seq_num);
  if (!gssrpc_xdr_u_int32(&temp_xdrs, &seq_num)) {
    if (gssrpc_misc_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_wrap_data: serializing seq_num failed\x0a");
    goto cleanup;
  }
  if (!(*xdr_func)(&temp_xdrs, xdr_ptr)) {
    if (gssrpc_misc_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_wrap_data: serializing arguments failed\x0a");
    goto cleanup;
  }
  in_buf.length = (*(&temp_xdrs)->x_ops->x_getpostn)(&temp_xdrs);
  in_buf.value = gssrpc_xdralloc_getdata(&temp_xdrs);
  *major = gss_seal(minor, context, 1, 0, &in_buf, &conf_state, &out_buf);
  if (*major != 0)
    goto cleanup;
  if (gssrpc_misc_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_wrap_data: %d bytes data, %d bytes sealed\x0a", (int)in_buf.length, (int)out_buf.length);
  length = out_buf.length;
  cp = out_buf.value;
  if (!gssrpc_xdr_bytes(out_xdrs, &cp, &length, out_buf.length)) {
    if (gssrpc_misc_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_wrap_data: serializing encrypted data failed\x0a");
    goto cleanup;
  }
  out_buf.value = cp;
  if (gssrpc_misc_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_wrap_data: succeeding\x0a\x0a");
  success = (1);
  cleanup:
  gss_release_buffer(minor, &out_buf);
  if ((&temp_xdrs)->x_ops->x_destroy)
    (*(&temp_xdrs)->x_ops->x_destroy)(&temp_xdrs);
  return success;
}

c_fn bool_t gssrpc_auth_gssapi_unwrap_data(OM_uint32 * major, OM_uint32 * minor, gss_ctx_id_t context, uint32_t seq_num, XDR * in_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  gss_buffer_desc in_buf;
  gss_buffer_desc out_buf;
  XDR temp_xdrs;
  uint32_t verf_seq_num;
  int conf;
  int qop;
  unsigned int length;
  char * cp;
  if (gssrpc_misc_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_unwrap_data: starting\x0a");
  *major = 0;
  *minor = 0;
  in_buf.value = ((void *)0);
  out_buf.value = ((void *)0);
  cp = in_buf.value;
  if (!gssrpc_xdr_bytes(in_xdrs, &cp, &length, (64U * 1024U * 1024U))) {
    if (gssrpc_misc_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_unwrap_data: deserializing encrypted data failed\x0a");
    temp_xdrs.x_op = XDR_FREE;
    (void)gssrpc_xdr_bytes(&temp_xdrs, &cp, &length, (64U * 1024U * 1024U));
    in_buf.value = ((void *)0);
    return (0);
  }
  in_buf.value = cp;
  in_buf.length = length;
  *major = gss_unseal(minor, context, &in_buf, &out_buf, &conf, &qop);
  free(in_buf.value);
  if (*major != 0)
    return (0);
  if (gssrpc_misc_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_unwrap_data: %llu bytes data, %llu bytes sealed\x0a", (unsigned long long)out_buf.length, (unsigned long long)in_buf.length);
  gssrpc_xdrmem_create(&temp_xdrs, out_buf.value, out_buf.length, XDR_DECODE);
  if (!gssrpc_xdr_u_int32(&temp_xdrs, &verf_seq_num)) {
    if (gssrpc_misc_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_unwrap_data: deserializing verf_seq_num failed\x0a");
    gss_release_buffer(minor, &out_buf);
    if ((&temp_xdrs)->x_ops->x_destroy)
      (*(&temp_xdrs)->x_ops->x_destroy)(&temp_xdrs);
    return (0);
  }
  if (verf_seq_num != seq_num) {
    if (gssrpc_misc_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_unwrap_data: seq %d specified, read %d\x0a", seq_num, verf_seq_num);
    gss_release_buffer(minor, &out_buf);
    if ((&temp_xdrs)->x_ops->x_destroy)
      (*(&temp_xdrs)->x_ops->x_destroy)(&temp_xdrs);
    return (0);
  }
  if (gssrpc_misc_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_unwrap_data: unwrap seq_num %d okay\x0a", verf_seq_num);
  if (!(*xdr_func)(&temp_xdrs, xdr_ptr)) {
    if (gssrpc_misc_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_unwrap_data: deserializing arguments failed\x0a");
    gss_release_buffer(minor, &out_buf);
    if ((&temp_xdrs)->x_ops->x_destroy)
      (*(&temp_xdrs)->x_ops->x_destroy)(&temp_xdrs);
    return (0);
  }
  if (gssrpc_misc_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_unwrap_data: succeeding\x0a\x0a");
  gss_release_buffer(minor, &out_buf);
  if ((&temp_xdrs)->x_ops->x_destroy)
    (*(&temp_xdrs)->x_ops->x_destroy)(&temp_xdrs);
  return (1);
}

c_tu_end sourceTU

end Krb5.LibRpc.AuthGssapiMisc
