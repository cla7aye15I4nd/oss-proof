import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.AuthGss

open C99

c_tu_begin sourceTU "src/lib/rpc/auth_gss.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __u_char;

c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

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

c_typedef __u_char u_char;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint32_t uint32_t;

c_typedef uint32_t rpcprog_t;

c_typedef uint32_t rpcvers_t;

c_typedef uint32_t rpcproc_t;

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

c_proto extern void gssrpc_xdrmem_create(XDR * arg0, caddr_t arg1, u_int arg2, enum xdr_op arg3);

c_enum auth_stat {
  AUTH_OK = 0,
  AUTH_BADCRED = 1,
  AUTH_REJECTEDCRED = 2,
  AUTH_BADVERF = 3,
  AUTH_REJECTEDVERF = 4,
  AUTH_TOOWEAK = 5,
  AUTH_INVALIDRESP = 6,
  AUTH_FAILED = 7,
  RPCSEC_GSS_CREDPROBLEM = 13,
  RPCSEC_GSS_CTXPROBLEM = 14
};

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

c_proto extern bool_t gssrpc_xdr_opaque_auth(XDR * arg0, struct opaque_auth * arg1);

c_enum clnt_stat {
  RPC_SUCCESS = 0,
  RPC_CANTENCODEARGS = 1,
  RPC_CANTDECODERES = 2,
  RPC_CANTSEND = 3,
  RPC_CANTRECV = 4,
  RPC_TIMEDOUT = 5,
  RPC_VERSMISMATCH = 6,
  RPC_AUTHERROR = 7,
  RPC_PROGUNAVAIL = 8,
  RPC_PROGVERSMISMATCH = 9,
  RPC_PROCUNAVAIL = 10,
  RPC_CANTDECODEARGS = 11,
  RPC_SYSTEMERROR = 12,
  RPC_UNKNOWNHOST = 13,
  RPC_UNKNOWNPROTO = 17,
  RPC_PMAPFAILURE = 14,
  RPC_PROGNOTREGISTERED = 15,
  RPC_FAILED = 16
};

c_struct rpc_err {
  enum clnt_stat re_status;
  union {
    int RE_errno;
    enum auth_stat RE_why;
    struct {
      rpcvers_t low;
      rpcvers_t high;
    } RE_vers;
    struct {
      int32_t s1;
      int32_t s2;
    } RE_lb;
  } ru;
};

c_fwd struct clnt_ops;

c_fwd struct CLIENT;

c_struct clnt_ops {
  enum clnt_stat (*cl_call)(struct CLIENT *, rpcproc_t, xdrproc_t, void *, xdrproc_t, void *, struct timeval);
  void (*cl_abort)(struct CLIENT *);
  void (*cl_geterr)(struct CLIENT *, struct rpc_err *);
  bool_t (*cl_freeres)(struct CLIENT *, xdrproc_t, void *);
  void (*cl_destroy)(struct CLIENT *);
  bool_t (*cl_control)(struct CLIENT *, int, void *);
};

c_struct CLIENT {
  AUTH * cl_auth;
  struct clnt_ops * cl_ops;
  void * cl_private;
};

c_typedef struct CLIENT CLIENT;

c_proto char * gssrpc_clnt_sperror(CLIENT * arg0, char * arg1);

c_struct gssrpc_rpc_createrr {
  enum clnt_stat cf_stat;
  struct rpc_err cf_error;
};

c_global extern struct gssrpc_rpc_createrr gssrpc_rpc_createrr;

c_enum msg_type { CALL = 0, REPLY = 1 };

c_enum reply_stat { MSG_ACCEPTED = 0, MSG_DENIED = 1 };

c_enum accept_stat {
  SUCCESS = 0,
  PROG_UNAVAIL = 1,
  PROG_MISMATCH = 2,
  PROC_UNAVAIL = 3,
  GARBAGE_ARGS = 4,
  SYSTEM_ERR = 5
};

c_enum reject_stat { RPC_MISMATCH = 0, AUTH_ERROR = 1 };

c_struct accepted_reply {
  struct opaque_auth ar_verf;
  enum accept_stat ar_stat;
  union {
    struct {
      rpcvers_t low;
      rpcvers_t high;
    } AR_versions;
    struct {
      caddr_t where;
      xdrproc_t proc;
    } AR_results;
  } ru;
};

c_struct rejected_reply {
  enum reject_stat rj_stat;
  union {
    struct {
      rpcvers_t low;
      rpcvers_t high;
    } RJ_versions;
    enum auth_stat RJ_why;
  } ru;
};

c_struct reply_body {
  enum reply_stat rp_stat;
  union {
    struct accepted_reply RP_ar;
    struct rejected_reply RP_dr;
  } ru;
};

c_struct call_body {
  rpcvers_t cb_rpcvers;
  rpcprog_t cb_prog;
  rpcvers_t cb_vers;
  rpcproc_t cb_proc;
  struct opaque_auth cb_cred;
  struct opaque_auth cb_verf;
};

c_struct rpc_msg {
  uint32_t rm_xid;
  enum msg_type rm_direction;
  union {
    struct call_body RM_cmb;
    struct reply_body RM_rmb;
  } ru;
};

c_fwd struct gss_name_struct;

c_typedef struct gss_name_struct * gss_name_t;

c_fwd struct gss_cred_id_struct;

c_typedef struct gss_cred_id_struct * gss_cred_id_t;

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

c_struct gss_channel_bindings_struct {
  OM_uint32 initiator_addrtype;
  gss_buffer_desc initiator_address;
  OM_uint32 acceptor_addrtype;
  gss_buffer_desc acceptor_address;
  gss_buffer_desc application_data;
};

c_typedef struct gss_channel_bindings_struct * gss_channel_bindings_t;

c_typedef OM_uint32 gss_qop_t;

c_proto OM_uint32 gss_init_sec_context(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12);

c_proto OM_uint32 gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_get_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 gss_verify_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_qop_t * arg4);

c_proto OM_uint32 gss_import_name(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID arg2, gss_name_t * arg3);

c_proto OM_uint32 gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_proto OM_uint32 gss_duplicate_name(OM_uint32 * arg0, const gss_name_t arg1, gss_name_t * arg2);

c_typedef enum { RPCSEC_GSS_DATA = 0, RPCSEC_GSS_INIT = 1, RPCSEC_GSS_CONTINUE_INIT = 2, RPCSEC_GSS_DESTROY = 3 } rpc_gss_proc_t;

c_typedef enum { RPCSEC_GSS_SVC_NONE = 1, RPCSEC_GSS_SVC_INTEGRITY = 2, RPCSEC_GSS_SVC_PRIVACY = 3 } rpc_gss_svc_t;

c_struct rpc_gss_sec {
  gss_OID mech;
  gss_qop_t qop;
  rpc_gss_svc_t svc;
  gss_cred_id_t cred;
  uint32_t req_flags;
};

c_struct authgss_private_data {
  gss_ctx_id_t pd_ctx;
  gss_buffer_desc pd_ctx_hndl;
  uint32_t pd_seq_win;
};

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

c_proto bool_t gssrpc_xdr_rpc_gss_cred(XDR * xdrs, struct rpc_gss_cred * p);

c_proto bool_t gssrpc_xdr_rpc_gss_init_args(XDR * xdrs, gss_buffer_desc * p);

c_proto bool_t gssrpc_xdr_rpc_gss_init_res(XDR * xdrs, struct rpc_gss_init_res * p);

c_proto bool_t gssrpc_xdr_rpc_gss_data(XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr, gss_ctx_id_t ctx, gss_qop_t qop, rpc_gss_svc_t svc, uint32_t seq);

c_proto AUTH * gssrpc_authgss_create(CLIENT * arg0, gss_name_t arg1, struct rpc_gss_sec * arg2);

c_proto AUTH * gssrpc_authgss_create_default(CLIENT * arg0, char * arg1, struct rpc_gss_sec * arg2);

c_proto bool_t gssrpc_authgss_service(AUTH * auth, int svc);

c_proto bool_t gssrpc_authgss_get_private_data(AUTH * auth, struct authgss_private_data * arg1);

c_proto void gssrpc_log_debug(const char * fmt, ...);

c_proto void gssrpc_log_status(char * m, OM_uint32 major, OM_uint32 minor);

c_global extern gss_OID gss_nt_service_name;

c_global int gssrpc_auth_debug_gss = 0;

c_global int gssrpc_misc_debug_gss = 0;

c_proto static void authgss_nextverf(AUTH * arg0);

c_proto static bool_t authgss_marshal(AUTH * arg0, XDR * arg1);

c_proto static bool_t authgss_refresh(AUTH * arg0, struct rpc_msg * arg1);

c_proto static bool_t authgss_validate(AUTH * arg0, struct opaque_auth * arg1);

c_proto static void authgss_destroy(AUTH * arg0);

c_proto static void authgss_destroy_context(AUTH * arg0);

c_proto static bool_t authgss_wrap(AUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_proto static bool_t authgss_unwrap(AUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_struct gss_union_ctx_id_t {
  gss_OID mech_type;
  gss_ctx_id_t internal_ctx_id;
};

c_typedef struct gss_union_ctx_id_t gss_union_ctx_id_desc;

c_typedef struct gss_union_ctx_id_t * gss_union_ctx_id_t;

c_global static struct auth_ops authgss_ops = { authgss_nextverf, authgss_marshal, authgss_validate, authgss_refresh, authgss_destroy, authgss_wrap, authgss_unwrap };

c_struct rpc_gss_data {
  bool_t established;
  bool_t inprogress;
  gss_buffer_desc gc_wire_verf;
  CLIENT * clnt;
  gss_name_t name;
  struct rpc_gss_sec sec;
  gss_ctx_id_t ctx;
  struct rpc_gss_cred gc;
  uint32_t win;
};

c_global static struct timeval AUTH_TIMEOUT = { 25, 0 };

c_fn AUTH * gssrpc_authgss_create(CLIENT * clnt, gss_name_t name, struct rpc_gss_sec * sec) {
  AUTH * auth;
  AUTH * save_auth;
  struct rpc_gss_data * gd;
  OM_uint32 min_stat = 0;
  gssrpc_log_debug("in authgss_create()");
  memset(&gssrpc_rpc_createrr, 0, (sizeof((gssrpc_rpc_createrr))));
  if ((auth = calloc((sizeof((*auth))), 1)) == ((void *)0)) {
    gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
    gssrpc_rpc_createrr.cf_error.ru.RE_errno = 12;
    return (((void *)0));
  }
  if ((gd = calloc((sizeof((*gd))), 1)) == ((void *)0)) {
    gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
    gssrpc_rpc_createrr.cf_error.ru.RE_errno = 12;
    free(auth);
    return (((void *)0));
  }
  if (name != ((gss_name_t)0)) {
    if (gss_duplicate_name(&min_stat, name, &gd->name) != 0) {
      gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
      gssrpc_rpc_createrr.cf_error.ru.RE_errno = 12;
      free(auth);
      free(gd);
      return (((void *)0));
    }
  } else
    gd->name = name;
  gd->clnt = clnt;
  gd->ctx = ((gss_ctx_id_t)0);
  gd->sec = *sec;
  gd->gc.gc_v = 1;
  gd->gc.gc_proc = RPCSEC_GSS_INIT;
  gd->gc.gc_svc = gd->sec.svc;
  auth->ah_ops = &authgss_ops;
  auth->ah_private = (caddr_t)gd;
  save_auth = clnt->cl_auth;
  clnt->cl_auth = auth;
  if (!authgss_refresh(auth, ((void *)0)))
    auth = ((void *)0);
  clnt->cl_auth = save_auth;
  gssrpc_log_debug("authgss_create returning auth 0x%08x", auth);
  return (auth);
}

c_fn AUTH * gssrpc_authgss_create_default(CLIENT * clnt, char * service, struct rpc_gss_sec * sec) {
  AUTH * auth;
  OM_uint32 maj_stat = 0;
  OM_uint32 min_stat = 0;
  gss_buffer_desc sname;
  gss_name_t name;
  gssrpc_log_debug("in authgss_create_default()");
  sname.value = service;
  sname.length = strlen(service);
  maj_stat = gss_import_name(&min_stat, &sname, (gss_OID)gss_nt_service_name, &name);
  if (maj_stat != 0) {
    gssrpc_log_status("gss_import_name", maj_stat, min_stat);
    gssrpc_rpc_createrr.cf_stat = RPC_AUTHERROR;
    return (((void *)0));
  }
  auth = gssrpc_authgss_create(clnt, name, sec);
  if (name != ((gss_name_t)0))
    gss_release_name(&min_stat, &name);
  gssrpc_log_debug("authgss_create_default returning auth 0x%08x", auth);
  return (auth);
}

c_fn bool_t gssrpc_authgss_get_private_data(AUTH * auth, struct authgss_private_data * pd) {
  struct rpc_gss_data * gd;
  gssrpc_log_debug("in authgss_get_private_data()");
  if (!auth || !pd)
    return ((0));
  gd = ((struct rpc_gss_data *)auth->ah_private);
  if (!gd || !gd->established)
    return ((0));
  pd->pd_ctx = gd->ctx;
  pd->pd_ctx_hndl = gd->gc.gc_ctx;
  pd->pd_seq_win = gd->win;
  return ((1));
}

c_fn static void authgss_nextverf(AUTH * auth) {
  gssrpc_log_debug("in authgss_nextverf()\x0a");
}

c_fn static bool_t authgss_marshal(AUTH * auth, XDR * xdrs) {
  XDR tmpxdrs;
  char tmp[400];
  struct rpc_gss_data * gd;
  gss_buffer_desc rpcbuf;
  gss_buffer_desc checksum;
  OM_uint32 maj_stat;
  OM_uint32 min_stat;
  bool_t xdr_stat;
  gssrpc_log_debug("in authgss_marshal()");
  gd = ((struct rpc_gss_data *)auth->ah_private);
  if (gd->established)
    gd->gc.gc_seq++;
  gssrpc_xdrmem_create(&tmpxdrs, tmp, (sizeof((tmp))), XDR_ENCODE);
  if (!gssrpc_xdr_rpc_gss_cred(&tmpxdrs, &gd->gc)) {
    if ((&tmpxdrs)->x_ops->x_destroy)
      (*(&tmpxdrs)->x_ops->x_destroy)(&tmpxdrs);
    return ((0));
  }
  auth->ah_cred.oa_flavor = 6;
  auth->ah_cred.oa_base = tmp;
  auth->ah_cred.oa_length = (*(&tmpxdrs)->x_ops->x_getpostn)(&tmpxdrs);
  if ((&tmpxdrs)->x_ops->x_destroy)
    (*(&tmpxdrs)->x_ops->x_destroy)(&tmpxdrs);
  if (!gssrpc_xdr_opaque_auth(xdrs, &auth->ah_cred))
    return ((0));
  if (gd->gc.gc_proc == RPCSEC_GSS_INIT || gd->gc.gc_proc == RPCSEC_GSS_CONTINUE_INIT) {
    return (gssrpc_xdr_opaque_auth(xdrs, &gssrpc__null_auth));
  }
  rpcbuf.length = (*(xdrs)->x_ops->x_getpostn)(xdrs);
  (*(xdrs)->x_ops->x_setpostn)(xdrs, 0);
  rpcbuf.value = (*(xdrs)->x_ops->x_inline)(xdrs, (int)rpcbuf.length);
  maj_stat = gss_get_mic(&min_stat, gd->ctx, gd->sec.qop, &rpcbuf, &checksum);
  if (maj_stat != 0) {
    gssrpc_log_status("gss_get_mic", maj_stat, min_stat);
    if (maj_stat == (((OM_uint32)12UL) << 16)) {
      gd->established = (0);
      authgss_destroy_context(auth);
    }
    return ((0));
  }
  auth->ah_verf.oa_flavor = 6;
  auth->ah_verf.oa_base = checksum.value;
  auth->ah_verf.oa_length = checksum.length;
  xdr_stat = gssrpc_xdr_opaque_auth(xdrs, &auth->ah_verf);
  gss_release_buffer(&min_stat, &checksum);
  return (xdr_stat);
}

c_fn static bool_t authgss_validate(AUTH * auth, struct opaque_auth * verf) {
  struct rpc_gss_data * gd;
  uint32_t num;
  gss_qop_t qop_state;
  gss_buffer_desc signbuf;
  gss_buffer_desc checksum;
  OM_uint32 maj_stat;
  OM_uint32 min_stat;
  gssrpc_log_debug("in authgss_validate()");
  gd = ((struct rpc_gss_data *)auth->ah_private);
  if (gd->established == (0)) {
    if ((gd->gc_wire_verf.value = malloc(verf->oa_length)) == ((void *)0)) {
      fprintf(stderr, "gss_validate: out of memory\x0a");
      return ((0));
    }
    memcpy(gd->gc_wire_verf.value, verf->oa_base, verf->oa_length);
    gd->gc_wire_verf.length = verf->oa_length;
    return ((1));
  }
  if (gd->gc.gc_proc == RPCSEC_GSS_INIT || gd->gc.gc_proc == RPCSEC_GSS_CONTINUE_INIT) {
    num = __bswap_32(gd->win);
  } else
    num = __bswap_32(gd->gc.gc_seq);
  signbuf.value = &num;
  signbuf.length = (sizeof((num)));
  checksum.value = verf->oa_base;
  checksum.length = verf->oa_length;
  maj_stat = gss_verify_mic(&min_stat, gd->ctx, &signbuf, &checksum, &qop_state);
  if (maj_stat != 0 || qop_state != gd->sec.qop) {
    gssrpc_log_status("gss_verify_mic", maj_stat, min_stat);
    if (maj_stat == (((OM_uint32)12UL) << 16)) {
      gd->established = (0);
      authgss_destroy_context(auth);
    }
    return ((0));
  }
  return ((1));
}

c_fn static bool_t authgss_refresh(AUTH * auth, struct rpc_msg * msg) {
  struct rpc_gss_data * gd;
  struct rpc_gss_init_res gr;
  gss_buffer_desc * recv_tokenp;
  gss_buffer_desc send_token;
  OM_uint32 maj_stat;
  OM_uint32 min_stat;
  OM_uint32 call_stat;
  OM_uint32 ret_flags;
  gssrpc_log_debug("in authgss_refresh()");
  gd = ((struct rpc_gss_data *)auth->ah_private);
  if (gd->established || gd->inprogress)
    return ((1));
  memset(&gr, 0, (sizeof((gr))));
  recv_tokenp = ((gss_buffer_t)0);
  for (; ; ) {
    gd->inprogress = (1);
    maj_stat = gss_init_sec_context(&min_stat, gd->sec.cred, &gd->ctx, gd->name, gd->sec.mech, gd->sec.req_flags, 0, ((gss_channel_bindings_t)0), recv_tokenp, ((void *)0), &send_token, &ret_flags, ((void *)0));
    gssrpc_log_status("gss_init_sec_context", maj_stat, min_stat);
    if (recv_tokenp != ((gss_buffer_t)0)) {
      free(gr.gr_token.value);
      gr.gr_token.value = ((void *)0);
      recv_tokenp = ((gss_buffer_t)0);
    }
    if (maj_stat != 0 && maj_stat != (1 << (0 + 0))) {
      gssrpc_log_status("gss_init_sec_context (error)", maj_stat, min_stat);
      break;
    }
    if (send_token.length != 0) {
      memset(&gr, 0, (sizeof((gr))));
      call_stat = ((*(gd->clnt)->cl_ops->cl_call)(gd->clnt, ((rpcproc_t)0), (xdrproc_t)gssrpc_xdr_rpc_gss_init_args, &send_token, (xdrproc_t)gssrpc_xdr_rpc_gss_init_res, (caddr_t)&gr, AUTH_TIMEOUT));
      gss_release_buffer(&min_stat, &send_token);
      gssrpc_log_debug("authgss_refresh: call_stat=%d", call_stat);
      gssrpc_log_debug("%s", gssrpc_clnt_sperror(gd->clnt, "authgss_refresh"));
      if (call_stat != RPC_SUCCESS || (gr.gr_major != 0 && gr.gr_major != (1 << (0 + 0))))
        break;
      if (gr.gr_ctx.length != 0) {
        free(gd->gc.gc_ctx.value);
        gd->gc.gc_ctx = gr.gr_ctx;
      }
      if (gr.gr_token.length != 0) {
        if (maj_stat != (1 << (0 + 0)))
          break;
        recv_tokenp = &gr.gr_token;
      }
      gd->gc.gc_proc = RPCSEC_GSS_CONTINUE_INIT;
    }
    if (maj_stat == 0) {
      gss_buffer_desc bufin;
      gss_buffer_desc bufout;
      uint32_t seq;
      gss_qop_t qop_state = 0;
      seq = __bswap_32(gr.gr_win);
      bufin.value = (u_char *)&seq;
      bufin.length = (sizeof((seq)));
      bufout.value = (u_char *)gd->gc_wire_verf.value;
      bufout.length = gd->gc_wire_verf.length;
      gssrpc_log_debug("authgss_refresh: GSS_S_COMPLETE: calling verify_mic");
      maj_stat = gss_verify_mic(&min_stat, gd->ctx, &bufin, &bufout, &qop_state);
      free(gd->gc_wire_verf.value);
      gd->gc_wire_verf.length = 0;
      gd->gc_wire_verf.value = ((void *)0);
      if (maj_stat != 0 || qop_state != gd->sec.qop) {
        gssrpc_log_status("gss_verify_mic", maj_stat, min_stat);
        if (maj_stat == (((OM_uint32)12UL) << 16)) {
          gd->established = (0);
          authgss_destroy_context(auth);
        }
        return ((0));
      }
      gd->established = (1);
      gd->inprogress = (0);
      gd->gc.gc_proc = RPCSEC_GSS_DATA;
      gd->gc.gc_seq = 0;
      gd->win = gr.gr_win;
      break;
    }
  }
  gssrpc_log_status("authgss_refresh: at end of context negotiation", maj_stat, min_stat);
  if (gd->gc.gc_proc != RPCSEC_GSS_DATA) {
    gssrpc_log_debug("authgss_refresh: returning ERROR (gc_proc %d)", gd->gc.gc_proc);
    free(gr.gr_token.value);
    authgss_destroy(auth);
    auth = ((void *)0);
    gssrpc_rpc_createrr.cf_stat = RPC_AUTHERROR;
    return ((0));
  }
  gssrpc_log_debug("authgss_refresh: returning SUCCESS");
  return ((1));
}

c_fn bool_t gssrpc_authgss_service(AUTH * auth, int svc) {
  struct rpc_gss_data * gd;
  gssrpc_log_debug("in authgss_service()");
  if (!auth)
    return ((0));
  gd = ((struct rpc_gss_data *)auth->ah_private);
  if (!gd || !gd->established)
    return ((0));
  gd->sec.svc = svc;
  gd->gc.gc_svc = svc;
  return ((1));
}

c_fn static void authgss_destroy_context(AUTH * auth) {
  struct rpc_gss_data * gd;
  OM_uint32 min_stat;
  gssrpc_log_debug("in authgss_destroy_context()");
  gd = ((struct rpc_gss_data *)auth->ah_private);
  if (gd->gc.gc_ctx.length != 0) {
    if (gd->established) {
      gd->gc.gc_proc = RPCSEC_GSS_DESTROY;
      (void)((*(gd->clnt)->cl_ops->cl_call)(gd->clnt, ((rpcproc_t)0), gssrpc_xdr_void, ((void *)0), gssrpc_xdr_void, ((void *)0), AUTH_TIMEOUT));
      gssrpc_log_debug("%s", gssrpc_clnt_sperror(gd->clnt, "authgss_destroy_context"));
    }
    free(gd->gc.gc_ctx.value);
    memset(&gd->gc.gc_ctx, 0, (sizeof((gd->gc.gc_ctx))));
  }
  if (gd->ctx != ((gss_ctx_id_t)0)) {
    gss_delete_sec_context(&min_stat, &gd->ctx, ((void *)0));
    gd->ctx = ((gss_ctx_id_t)0);
  }
  gd->established = (0);
  gssrpc_log_debug("finished authgss_destroy_context()");
}

c_fn static void authgss_destroy(AUTH * auth) {
  struct rpc_gss_data * gd;
  OM_uint32 min_stat;
  gssrpc_log_debug("in authgss_destroy()");
  gd = ((struct rpc_gss_data *)auth->ah_private);
  authgss_destroy_context(auth);
  if (gd->name != ((gss_name_t)0))
    gss_release_name(&min_stat, &gd->name);
  free(gd);
  free(auth);
}

c_fn static bool_t authgss_wrap(AUTH * auth, XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  struct rpc_gss_data * gd;
  gssrpc_log_debug("in authgss_wrap()");
  gd = ((struct rpc_gss_data *)auth->ah_private);
  if (!gd->established || gd->sec.svc == RPCSEC_GSS_SVC_NONE) {
    return ((*xdr_func)(xdrs, xdr_ptr));
  }
  return (gssrpc_xdr_rpc_gss_data(xdrs, xdr_func, xdr_ptr, gd->ctx, gd->sec.qop, gd->sec.svc, gd->gc.gc_seq));
}

c_fn static bool_t authgss_unwrap(AUTH * auth, XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  struct rpc_gss_data * gd;
  gssrpc_log_debug("in authgss_unwrap()");
  gd = ((struct rpc_gss_data *)auth->ah_private);
  if (!gd->established || gd->sec.svc == RPCSEC_GSS_SVC_NONE) {
    return ((*xdr_func)(xdrs, xdr_ptr));
  }
  return (gssrpc_xdr_rpc_gss_data(xdrs, xdr_func, xdr_ptr, gd->ctx, gd->sec.qop, gd->sec.svc, gd->gc.gc_seq));
}

c_tu_end sourceTU

end Krb5.LibRpc.AuthGss
