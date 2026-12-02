import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.AuthGssapi

open C99

c_tu_begin sourceTU "src/lib/rpc/auth_gssapi.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __u_int;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef char * __caddr_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __int32_t int32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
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

c_proto OM_uint32 gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 gss_init_sec_context(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12);

c_proto OM_uint32 gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_import_name(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID arg2, gss_name_t * arg3);

c_proto OM_uint32 gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_proto OM_uint32 gss_unseal(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, int * arg4, int * arg5);

c_global extern gss_OID gss_nt_service_name;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_global extern const gss_OID gss_mech_krb5;

c_global extern const gss_OID gss_mech_krb5_old;

c_typedef unsigned short sa_family_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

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

c_proto extern void gssrpc_xdr_free(xdrproc_t arg0, void * arg1);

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

c_proto bool_t gssrpc_xdr_authgssapi_creds(XDR * arg0, auth_gssapi_creds * arg1);

c_proto bool_t gssrpc_xdr_authgssapi_init_arg(XDR * arg0, auth_gssapi_init_arg * arg1);

c_proto bool_t gssrpc_xdr_authgssapi_init_res(XDR * arg0, auth_gssapi_init_res * arg1);

c_proto bool_t gssrpc_auth_gssapi_wrap_data(OM_uint32 * major, OM_uint32 * minor, gss_ctx_id_t context, uint32_t seq_num, XDR * out_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr);

c_proto bool_t gssrpc_auth_gssapi_unwrap_data(OM_uint32 * major, OM_uint32 * minor, gss_ctx_id_t context, uint32_t seq_num, XDR * in_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr);

c_proto AUTH * gssrpc_auth_gssapi_create(CLIENT * clnt, OM_uint32 * major_status, OM_uint32 * minor_status, gss_cred_id_t claimant_cred_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_OID * actual_mech_type, OM_uint32 * ret_flags, OM_uint32 * time_rec);

c_proto AUTH * gssrpc_auth_gssapi_create_default(CLIENT * clnt, char * service_name);

c_proto void gssrpc_auth_gssapi_display_status(char * msg, OM_uint32 major, OM_uint32 minor);

c_proto bool_t gssrpc_auth_gssapi_seal_seq(gss_ctx_id_t context, uint32_t seq_num, gss_buffer_t out_buf);

c_proto bool_t gssrpc_auth_gssapi_unseal_seq(gss_ctx_id_t context, gss_buffer_t in_buf, uint32_t * seq_num);

c_proto extern void gssrpcint_printf(const char * format, ...);

c_global int gssrpc_auth_debug_gssapi = 0;

c_proto static void auth_gssapi_nextverf(AUTH * arg0);

c_proto static bool_t auth_gssapi_marshall(AUTH * arg0, XDR * arg1);

c_proto static bool_t auth_gssapi_validate(AUTH * arg0, struct opaque_auth * arg1);

c_proto static bool_t auth_gssapi_refresh(AUTH * arg0, struct rpc_msg * arg1);

c_proto static bool_t auth_gssapi_wrap(AUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_proto static bool_t auth_gssapi_unwrap(AUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_proto static void auth_gssapi_destroy(AUTH * arg0);

c_proto static bool_t marshall_new_creds(AUTH * arg0, bool_t arg1, gss_buffer_t arg2);

c_global static struct auth_ops auth_gssapi_ops = { auth_gssapi_nextverf, auth_gssapi_marshall, auth_gssapi_validate, auth_gssapi_refresh, auth_gssapi_destroy, auth_gssapi_wrap, auth_gssapi_unwrap };

c_struct auth_gssapi_data {
  bool_t established;
  CLIENT * clnt;
  gss_ctx_id_t context;
  gss_buffer_desc client_handle;
  uint32_t seq_num;
  int def_cred;
  unsigned char cred_buf[400];
  uint32_t cred_len;
};

c_fn AUTH * gssrpc_auth_gssapi_create_default(CLIENT * clnt, char * service_name) {
  AUTH * auth;
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  gss_buffer_desc input_name;
  gss_name_t target_name;
  input_name.value = service_name;
  input_name.length = strlen(service_name) + 1;
  gssstat = gss_import_name(&minor_stat, &input_name, gss_nt_service_name, &target_name);
  if (gssstat != 0) {
    if (gssrpc_auth_debug_gssapi)
      gssrpc_auth_gssapi_display_status("parsing name", gssstat, minor_stat);
    gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
    gssrpc_rpc_createrr.cf_error.ru.RE_errno = 12;
    return ((void *)0);
  }
  auth = gssrpc_auth_gssapi_create(clnt, &gssstat, &minor_stat, ((gss_cred_id_t)0), target_name, ((gss_OID)0), 2 | 4, 0, ((void *)0), ((void *)0), ((void *)0));
  gss_release_name(&minor_stat, &target_name);
  return auth;
}

c_fn AUTH * gssrpc_auth_gssapi_create(CLIENT * clnt, OM_uint32 * gssstat, OM_uint32 * minor_stat, gss_cred_id_t claimant_cred_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_OID * actual_mech_type, OM_uint32 * ret_flags, OM_uint32 * time_rec) {
  AUTH * auth;
  AUTH * save_auth;
  struct auth_gssapi_data * pdata;
  struct gss_channel_bindings_struct bindings;
  struct gss_channel_bindings_struct * bindp;
  struct sockaddr_in laddr;
  struct sockaddr_in raddr;
  enum clnt_stat callstat;
  struct timeval timeout;
  int bindings_failed;
  rpcproc_t init_func;
  auth_gssapi_init_arg call_arg;
  auth_gssapi_init_res call_res;
  gss_buffer_desc * input_token;
  gss_buffer_desc isn_buf;
  memset(&gssrpc_rpc_createrr, 0, (sizeof((gssrpc_rpc_createrr))));
  timeout.tv_sec = 30;
  timeout.tv_usec = 0;
  auth = ((void *)0);
  pdata = ((void *)0);
  save_auth = clnt->cl_auth;
  auth = (AUTH *)malloc((sizeof((*auth))));
  pdata = (struct auth_gssapi_data *)malloc((sizeof((*pdata))));
  if (auth == ((void *)0) || pdata == ((void *)0)) {
    free(auth);
    free(pdata);
    auth = ((void *)0);
    pdata = ((void *)0);
    gssrpc_rpc_createrr.cf_stat = RPC_SYSTEMERROR;
    gssrpc_rpc_createrr.cf_error.ru.RE_errno = 12;
    goto cleanup;
  }
  memset(auth, 0, (sizeof((*auth))));
  memset(pdata, 0, (sizeof((*pdata))));
  auth->ah_ops = &auth_gssapi_ops;
  auth->ah_private = (caddr_t)pdata;
  marshall_new_creds(auth, 1, ((void *)0));
  auth->ah_verf.oa_flavor = 300001;
  auth->ah_verf.oa_base = ((void *)0);
  auth->ah_verf.oa_length = 0;
  ((struct auth_gssapi_data *)auth->ah_private)->established = 0;
  ((struct auth_gssapi_data *)auth->ah_private)->clnt = clnt;
  ((struct auth_gssapi_data *)auth->ah_private)->def_cred = (claimant_cred_handle == ((gss_cred_id_t)0));
  clnt->cl_auth = auth;
  call_arg.version = 4;
  bindings_failed = 0;
  try_new_version:
  input_token = ((gss_buffer_t)0);
  ((struct auth_gssapi_data *)auth->ah_private)->context = ((gss_ctx_id_t)0);
  init_func = 1;
  if (call_arg.version < 4 && (mech_type == gss_mech_krb5 || mech_type == ((gss_OID)0)))
    mech_type = (gss_OID)gss_mech_krb5_old;
  if (!bindings_failed && call_arg.version >= 3) {
    if (((*(clnt)->cl_ops->cl_control)(clnt, 6, &laddr)) == 0) {
      if (gssrpc_auth_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_create: CLGET_LOCAL_ADDR failed");
      goto cleanup;
    }
    if (((*(clnt)->cl_ops->cl_control)(clnt, 3, &raddr)) == 0) {
      if (gssrpc_auth_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_create: CLGET_SERVER_ADDR failed");
      goto cleanup;
    }
    memset(&bindings, 0, (sizeof((bindings))));
    bindings.application_data.length = 0;
    bindings.initiator_addrtype = 2;
    bindings.initiator_address.length = 4;
    bindings.initiator_address.value = &laddr.sin_addr.s_addr;
    bindings.acceptor_addrtype = 2;
    bindings.acceptor_address.length = 4;
    bindings.acceptor_address.value = &raddr.sin_addr.s_addr;
    bindp = &bindings;
  } else {
    bindp = ((void *)0);
  }
  memset(&call_res, 0, (sizeof((call_res))));
  next_token:
  *gssstat = gss_init_sec_context(minor_stat, claimant_cred_handle, &((struct auth_gssapi_data *)auth->ah_private)->context, target_name, mech_type, req_flags, time_req, bindp, input_token, actual_mech_type, &call_arg.token, ret_flags, time_rec);
  if (*gssstat != 0 && *gssstat != (1 << (0 + 0))) {
    if (gssrpc_auth_debug_gssapi)
      gssrpc_auth_gssapi_display_status("initializing context", *gssstat, *minor_stat);
    goto cleanup;
  }
  if (call_arg.token.length != 0) {
    if (call_res.signed_isn.length != 0) {
      if (gssrpc_auth_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_create: unexpected token from init_sec\x0a");
      goto cleanup;
    }
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_create: calling GSSAPI_INIT (%d)\x0a", init_func);
    gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_init_res, &call_res);
    memset(&call_res, 0, (sizeof((call_res))));
    callstat = ((*(clnt)->cl_ops->cl_call)(clnt, init_func, (xdrproc_t)gssrpc_xdr_authgssapi_init_arg, &call_arg, (xdrproc_t)gssrpc_xdr_authgssapi_init_res, &call_res, timeout));
    gss_release_buffer(minor_stat, &call_arg.token);
    if (callstat != RPC_SUCCESS) {
      struct rpc_err err;
      ((*(clnt)->cl_ops->cl_geterr)(clnt, &err));
      if (callstat == RPC_AUTHERROR && (err.ru.RE_why == AUTH_BADCRED || err.ru.RE_why == AUTH_FAILED) && call_arg.version >= 1) {
        if (gssrpc_auth_debug_gssapi >= 1)
          gssrpcint_printf("call_arg protocol version %d rejected, trying %d.\x0a", call_arg.version, call_arg.version - 1);
        call_arg.version.-;
        goto try_new_version;
      } else {
        if (gssrpc_auth_debug_gssapi >= 99)
          gssrpcint_printf("gssapi_create: GSSAPI_INIT (%d) failed, stat %d\x0a", init_func, callstat);
      }
      goto cleanup;
    } else
      if (call_res.version != call_arg.version && !(call_arg.version == 2 && call_res.version == 1)) {
        if (call_arg.version > 2 && call_res.version == 1) {
          if (gssrpc_auth_debug_gssapi >= 1)
            gssrpcint_printf("Talking to Secure 1.1 server, using version 1.\x0a");
          call_arg.version = 1;
          goto try_new_version;
        }
        if (gssrpc_auth_debug_gssapi >= 99)
          gssrpcint_printf("gssapi_create: invalid call_res vers %d\x0a", call_res.version);
        goto cleanup;
      } else
        if (call_res.gss_major != 0) {
          if (gssrpc_auth_debug_gssapi)
            gssrpc_auth_gssapi_display_status("in response from server", call_res.gss_major, call_res.gss_minor);
          goto cleanup;
        }
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_create: GSSAPI_INIT (%d) succeeded\x0a", init_func);
    init_func = 2;
    if (((struct auth_gssapi_data *)auth->ah_private)->client_handle.length == 0) {
      if (call_res.client_handle.length == 0) {
        if (gssrpc_auth_debug_gssapi >= 99)
          gssrpcint_printf("gssapi_create: expected client_handle\x0a");
        goto cleanup;
      } else {
        if (gssrpc_auth_debug_gssapi >= 99)
          gssrpcint_printf("gssapi_create: got client_handle %d\x0a", *((uint32_t *)call_res.client_handle.value));
        {
          (((struct auth_gssapi_data *)auth->ah_private)->client_handle).length = (call_res.client_handle).length;
          (((struct auth_gssapi_data *)auth->ah_private)->client_handle).value = (void *)malloc((((struct auth_gssapi_data *)auth->ah_private)->client_handle).length);
          memcpy((((struct auth_gssapi_data *)auth->ah_private)->client_handle).value, (call_res.client_handle).value, (((struct auth_gssapi_data *)auth->ah_private)->client_handle).length);
        }
        ;
        marshall_new_creds(auth, 1, &((struct auth_gssapi_data *)auth->ah_private)->client_handle);
      }
    } else
      if (!(((((struct auth_gssapi_data *)auth->ah_private)->client_handle).length == (call_res.client_handle).length) && !memcmp((((struct auth_gssapi_data *)auth->ah_private)->client_handle).value, (call_res.client_handle).value, (((struct auth_gssapi_data *)auth->ah_private)->client_handle.length)))) {
        if (gssrpc_auth_debug_gssapi >= 99)
          gssrpcint_printf("gssapi_create: got different client_handle\x0a");
        goto cleanup;
      }
    if (call_res.token.length == 0 && *gssstat == (1 << (0 + 0))) {
      if (gssrpc_auth_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_create: expected token\x0a");
      goto cleanup;
    } else
      if (call_res.token.length != 0) {
        if (*gssstat == 0) {
          if (gssrpc_auth_debug_gssapi >= 99)
            gssrpcint_printf("gssapi_create: got unexpected token\x0a");
          goto cleanup;
        } else {
          input_token = &call_res.token;
          if (gssrpc_auth_debug_gssapi >= 99)
            gssrpcint_printf("gssapi_create: got new token\x0a");
        }
      }
  }
  if (*gssstat == 0) {
    if (call_res.signed_isn.length == 0) {
      if (gssrpc_auth_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_created: expected signed isn\x0a");
      goto cleanup;
    } else {
      if (gssrpc_auth_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_create: processing signed isn\x0a");
      *gssstat = gss_unseal(minor_stat, ((struct auth_gssapi_data *)auth->ah_private)->context, &call_res.signed_isn, &isn_buf, ((void *)0), ((void *)0));
      if (*gssstat != 0) {
        if (gssrpc_auth_debug_gssapi)
          gssrpc_auth_gssapi_display_status("unsealing isn", *gssstat, *minor_stat);
        goto cleanup;
      } else
        if (isn_buf.length != (sizeof(uint32_t))) {
          if (gssrpc_auth_debug_gssapi >= 99)
            gssrpcint_printf("gssapi_create: gss_unseal gave %d bytes\x0a", (int)isn_buf.length);
          goto cleanup;
        }
      ((struct auth_gssapi_data *)auth->ah_private)->seq_num = (uint32_t)__bswap_32(*((uint32_t *)isn_buf.value));
      *gssstat = gss_release_buffer(minor_stat, &isn_buf);
      if (*gssstat != 0) {
        if (gssrpc_auth_debug_gssapi)
          gssrpc_auth_gssapi_display_status("releasing unsealed isn", *gssstat, *minor_stat);
        goto cleanup;
      }
      if (gssrpc_auth_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_create: isn is %d\x0a", ((struct auth_gssapi_data *)auth->ah_private)->seq_num);
    }
  } else
    if (call_res.signed_isn.length != 0) {
      if (gssrpc_auth_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_create: got signed isn, can't check yet\x0a");
    }
  if (*gssstat == (1 << (0 + 0))) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_create: not done, continuing\x0a");
    goto next_token;
  }
  ((struct auth_gssapi_data *)auth->ah_private)->established = 1;
  marshall_new_creds(auth, 0, &((struct auth_gssapi_data *)auth->ah_private)->client_handle);
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_create: done. client_handle %#x, isn %d\x0a\x0a", *((uint32_t *)((struct auth_gssapi_data *)auth->ah_private)->client_handle.value), ((struct auth_gssapi_data *)auth->ah_private)->seq_num);
  clnt->cl_auth = save_auth;
  gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_init_res, &call_res);
  return auth;
  cleanup:
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_create: bailing\x0a\x0a");
  if (auth) {
    if (((struct auth_gssapi_data *)auth->ah_private))
      auth_gssapi_destroy(auth);
    else
      free(auth);
    auth = ((void *)0);
  }
  clnt->cl_auth = save_auth;
  if (gssrpc_rpc_createrr.cf_stat == 0)
    gssrpc_rpc_createrr.cf_stat = RPC_AUTHERROR;
  gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_init_res, &call_res);
  return auth;
}

c_fn static bool_t marshall_new_creds(AUTH * auth, bool_t auth_msg, gss_buffer_t client_handle) {
  auth_gssapi_creds creds;
  XDR xdrs;
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("marshall_new_creds: starting\x0a");
  creds.version = 2;
  creds.auth_msg = auth_msg;
  if (client_handle) {
    (creds.client_handle).length = (*client_handle).length;
    (creds.client_handle).value = (*client_handle).value;
  } else {
    creds.client_handle.length = 0;
    creds.client_handle.value = ((void *)0);
  }
  gssrpc_xdrmem_create(&xdrs, (caddr_t)((struct auth_gssapi_data *)auth->ah_private)->cred_buf, 400, XDR_ENCODE);
  if (!gssrpc_xdr_authgssapi_creds(&xdrs, &creds)) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("marshall_new_creds: failed encoding auth_gssapi_creds\x0a");
    if ((&xdrs)->x_ops->x_destroy)
      (*(&xdrs)->x_ops->x_destroy)(&xdrs);
    return 0;
  }
  ((struct auth_gssapi_data *)auth->ah_private)->cred_len = (*(&xdrs)->x_ops->x_getpostn)(&xdrs);
  if ((&xdrs)->x_ops->x_destroy)
    (*(&xdrs)->x_ops->x_destroy)(&xdrs);
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("marshall_new_creds: auth_gssapi_creds is %d bytes\x0a", ((struct auth_gssapi_data *)auth->ah_private)->cred_len);
  auth->ah_cred.oa_flavor = 300001;
  auth->ah_cred.oa_base = (char *)((struct auth_gssapi_data *)auth->ah_private)->cred_buf;
  auth->ah_cred.oa_length = ((struct auth_gssapi_data *)auth->ah_private)->cred_len;
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("marshall_new_creds: succeeding\x0a");
  return 1;
}

c_fn static void auth_gssapi_nextverf(AUTH * auth) {
}

c_fn static bool_t auth_gssapi_marshall(AUTH * auth, XDR * xdrs) {
  OM_uint32 minor_stat;
  gss_buffer_desc out_buf;
  uint32_t seq_num;
  if (((struct auth_gssapi_data *)auth->ah_private)->established == 1) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_marshall: starting\x0a");
    seq_num = ((struct auth_gssapi_data *)auth->ah_private)->seq_num + 1;
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_marshall: sending seq_num %d\x0a", seq_num);
    if (gssrpc_auth_gssapi_seal_seq(((struct auth_gssapi_data *)auth->ah_private)->context, seq_num, &out_buf) == 0) {
      if (gssrpc_auth_debug_gssapi >= 99)
        gssrpcint_printf("gssapi_marhshall: seal failed\x0a");
    }
    auth->ah_verf.oa_base = out_buf.value;
    auth->ah_verf.oa_length = out_buf.length;
    if (!gssrpc_xdr_opaque_auth(xdrs, &auth->ah_cred) || !gssrpc_xdr_opaque_auth(xdrs, &auth->ah_verf)) {
      (void)gss_release_buffer(&minor_stat, &out_buf);
      return 0;
    }
    (void)gss_release_buffer(&minor_stat, &out_buf);
  } else {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_marshall: not established, sending null verf\x0a");
    auth->ah_verf.oa_base = ((void *)0);
    auth->ah_verf.oa_length = 0;
    if (!gssrpc_xdr_opaque_auth(xdrs, &auth->ah_cred) || !gssrpc_xdr_opaque_auth(xdrs, &auth->ah_verf)) {
      return 0;
    }
  }
  return 1;
}

c_fn static bool_t auth_gssapi_validate(AUTH * auth, struct opaque_auth * verf) {
  gss_buffer_desc in_buf;
  uint32_t seq_num;
  if (((struct auth_gssapi_data *)auth->ah_private)->established == 0) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_validate: not established, noop\x0a");
    return 1;
  }
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_validate: starting\x0a");
  in_buf.length = verf->oa_length;
  in_buf.value = verf->oa_base;
  if (gssrpc_auth_gssapi_unseal_seq(((struct auth_gssapi_data *)auth->ah_private)->context, &in_buf, &seq_num) == 0) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_validate: failed unsealing verifier\x0a");
    return 0;
  }
  if (((struct auth_gssapi_data *)auth->ah_private)->seq_num + 2 != seq_num) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_validate: expecting seq_num %d, got %d (%#x)\x0a", ((struct auth_gssapi_data *)auth->ah_private)->seq_num + 2, seq_num, seq_num);
    return 0;
  }
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_validate: seq_num %d okay\x0a", seq_num);
  ((struct auth_gssapi_data *)auth->ah_private)->seq_num += 2;
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_validate: succeeding\x0a");
  return 1;
}

c_fn static bool_t auth_gssapi_refresh(AUTH * auth, struct rpc_msg * msg) {
  if (msg->ru.RM_rmb.ru.RP_dr.rj_stat == AUTH_ERROR && msg->ru.RM_rmb.ru.RP_dr.ru.RJ_why == AUTH_REJECTEDVERF) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_refresh: rejected verifier, incrementing\x0a");
    ((struct auth_gssapi_data *)auth->ah_private)->seq_num++;
    return 1;
  } else {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_refresh: failing\x0a");
    return 0;
  }
}

c_fn static void auth_gssapi_destroy(AUTH * auth) {
  struct timeval timeout;
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  gss_cred_id_t cred;
  int callstat;
  if (((struct auth_gssapi_data *)auth->ah_private)->client_handle.length == 0) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_destroy: no client_handle, not calling destroy\x0a");
    goto skip_call;
  }
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_destroy: marshalling new creds\x0a");
  if (!marshall_new_creds(auth, 1, &((struct auth_gssapi_data *)auth->ah_private)->client_handle)) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_destroy: marshall_new_creds failed\x0a");
    goto skip_call;
  }
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_destroy: calling GSSAPI_DESTROY\x0a");
  timeout.tv_sec = 1;
  timeout.tv_usec = 0;
  callstat = ((*(((struct auth_gssapi_data *)auth->ah_private)->clnt)->cl_ops->cl_call)(((struct auth_gssapi_data *)auth->ah_private)->clnt, 4, gssrpc_xdr_void, ((void *)0), gssrpc_xdr_void, ((void *)0), timeout));
  if (callstat != RPC_SUCCESS)
    gssrpc_clnt_sperror(((struct auth_gssapi_data *)auth->ah_private)->clnt, "gssapi_destroy: GSSAPI_DESTROY failed");
  skip_call:
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_destroy: deleting context\x0a");
  gssstat = gss_delete_sec_context(&minor_stat, &((struct auth_gssapi_data *)auth->ah_private)->context, ((void *)0));
  if (gssstat != 0)
    if (gssrpc_auth_debug_gssapi)
      gssrpc_auth_gssapi_display_status("deleting context", gssstat, minor_stat);
  if (((struct auth_gssapi_data *)auth->ah_private)->def_cred) {
    cred = ((gss_cred_id_t)0);
    gssstat = gss_release_cred(&minor_stat, &cred);
    if (gssstat != 0)
      if (gssrpc_auth_debug_gssapi)
        gssrpc_auth_gssapi_display_status("deleting default credential", gssstat, minor_stat);
  }
  free(((struct auth_gssapi_data *)auth->ah_private)->client_handle.value);
  free(auth->ah_private);
  free(auth);
  if (gssrpc_auth_debug_gssapi >= 99)
    gssrpcint_printf("gssapi_destroy: done\x0a");
}

c_fn static bool_t auth_gssapi_wrap(AUTH * auth, XDR * out_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  if (!((struct auth_gssapi_data *)auth->ah_private)->established) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_wrap: context not established, noop\x0a");
    return (*xdr_func)(out_xdrs, xdr_ptr);
  } else
    if (!gssrpc_auth_gssapi_wrap_data(&gssstat, &minor_stat, ((struct auth_gssapi_data *)auth->ah_private)->context, ((struct auth_gssapi_data *)auth->ah_private)->seq_num + 1, out_xdrs, xdr_func, xdr_ptr)) {
      if (gssstat != 0)
        if (gssrpc_auth_debug_gssapi)
          gssrpc_auth_gssapi_display_status("encrypting function arguments", gssstat, minor_stat);
      return 0;
    } else
      return 1;
}

c_fn static bool_t auth_gssapi_unwrap(AUTH * auth, XDR * in_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  if (!((struct auth_gssapi_data *)auth->ah_private)->established) {
    if (gssrpc_auth_debug_gssapi >= 99)
      gssrpcint_printf("gssapi_unwrap: context not established, noop\x0a");
    return (*xdr_func)(in_xdrs, xdr_ptr);
  } else
    if (!gssrpc_auth_gssapi_unwrap_data(&gssstat, &minor_stat, ((struct auth_gssapi_data *)auth->ah_private)->context, ((struct auth_gssapi_data *)auth->ah_private)->seq_num, in_xdrs, xdr_func, xdr_ptr)) {
      if (gssstat != 0)
        if (gssrpc_auth_debug_gssapi)
          gssrpc_auth_gssapi_display_status("decrypting function arguments", gssstat, minor_stat);
      return 0;
    } else
      return 1;
}

c_tu_end sourceTU

end Krb5.LibRpc.AuthGssapi
