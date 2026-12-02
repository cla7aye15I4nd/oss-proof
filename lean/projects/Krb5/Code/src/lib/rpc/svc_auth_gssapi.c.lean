import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.SvcAuthGssapi

open C99

c_tu_begin sourceTU "src/lib/rpc/svc_auth_gssapi.c"

c_include "stdarg.h"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_fwd struct __va_list_tag;

c_typedef unsigned short __u_short;

c_typedef unsigned int __u_int;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef char * __caddr_t;

c_typedef __int32_t int32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __time_t time_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern int rand(void) __attribute__((nothrow));"
c_proto extern int rand(void);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_pp "extern void exit(int) __attribute__((nothrow, noreturn));"
c_proto extern void exit(int __status);

c_pp "extern char * secure_getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * secure_getenv(const char * __name);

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

c_global extern FILE * stdout;

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_pp "extern int vfprintf(FILE *restrict, const char *restrict, __builtin_va_list ) __attribute__((nonnull(1)));"
c_proto extern int vfprintf(FILE * __s, const char * __format, va_list __arg);

c_proto extern int vprintf(const char * __format, va_list __arg);

c_pp "extern inline int vprintf(const char *restrict, __builtin_va_list ) __attribute__((gnu_inline));"
c_pp "extern inline __attribute__((gnu_inline)) int vprintf(const char *restrict __fmt, __builtin_va_list __arg) {"
c_pp "  return vfprintf(stdout, __fmt, __arg);"
c_pp "}"

c_typedef char k5_os_nothread_mutex;

c_fn static inline int k5_os_nothread_mutex_finish_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_destroy(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_lock(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_unlock(k5_os_nothread_mutex * m) {
  return 0;
}

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

c_proto int k5_os_mutex_lock(k5_os_mutex * m);

c_proto int k5_os_mutex_unlock(k5_os_mutex * m);

c_typedef k5_os_mutex k5_mutex_t;

c_fn static inline int k5_mutex_init(k5_mutex_t * m) {
  return k5_os_mutex_init(m);
}

c_fn static inline int k5_mutex_finish_init(k5_mutex_t * m) {
  return (0);
}

c_fn static inline void k5_mutex_lock(k5_mutex_t * m) {
  int r = k5_os_mutex_lock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_lock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_struct c2lean_cast_1 {
  uint16_t i;
} c_packed;

c_fn static inline void store_16_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (__bswap_16(val)));
}

c_struct c2lean_cast_2 {
  uint32_t i;
} c_packed;

c_fn static inline void store_32_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (__bswap_32(val)));
}

c_struct c2lean_cast_3 {
  uint64_t i;
} c_packed;

c_fn static inline void store_64_be(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (__bswap_64(val)));
}

c_fn static inline unsigned short load_16_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_16((((const struct c2lean_cast_1 *)(p))->i));
}

c_fn static inline unsigned int load_32_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_32((((const struct c2lean_cast_2 *)(p))->i));
}

c_fn static inline uint64_t load_64_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_64((((const struct c2lean_cast_3 *)(p))->i));
}

c_fn static inline void store_16_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (val));
}

c_fn static inline void store_32_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (val));
}

c_fn static inline void store_64_le(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (val));
}

c_fn static inline unsigned short load_16_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_1 *)(p))->i);
}

c_fn static inline unsigned int load_32_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_2 *)(p))->i);
}

c_fn static inline uint64_t load_64_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_3 *)(p))->i);
}

c_fn static inline void store_16_n(unsigned int val, void * vp) {
  uint16_t n = val;
  memcpy(vp, &n, 2);
}

c_fn static inline void store_32_n(unsigned int val, void * vp) {
  uint32_t n = val;
  memcpy(vp, &n, 4);
}

c_fn static inline void store_64_n(uint64_t val, void * vp) {
  uint64_t n = val;
  memcpy(vp, &n, 8);
}

c_fn static inline unsigned short load_16_n(const void * p) {
  uint16_t n;
  memcpy(&n, p, 2);
  return n;
}

c_fn static inline unsigned int load_32_n(const void * p) {
  uint32_t n;
  memcpy(&n, p, 4);
  return n;
}

c_fn static inline uint64_t load_64_n(const void * p) {
  uint64_t n;
  memcpy(&n, p, 8);
  return n;
}

c_fn static inline uint64_t k5_htonll(uint64_t val) {
  return __bswap_64(val);
}

c_fn static inline uint64_t k5_ntohll(uint64_t val) {
  return k5_htonll(val);
}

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

c_struct opaque_auth {
  enum_t oa_flavor;
  caddr_t oa_base;
  u_int oa_length;
};

c_fwd struct rpc_msg;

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

c_struct gss_OID_set_desc_struct {
  size_t count;
  gss_OID elements;
};

c_typedef struct gss_OID_set_desc_struct * gss_OID_set;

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

c_typedef int gss_cred_usage_t;

c_proto OM_uint32 gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 gss_accept_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10);

c_proto OM_uint32 gss_process_context_token(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_import_name(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID arg2, gss_name_t * arg3);

c_proto OM_uint32 gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_fwd struct svc_req;

c_fwd struct svc_auth_ops;

c_fwd struct SVCAUTH;

c_struct svc_auth_ops {
  int (*svc_ah_wrap)(struct SVCAUTH *, XDR *, xdrproc_t, caddr_t);
  int (*svc_ah_unwrap)(struct SVCAUTH *, XDR *, xdrproc_t, caddr_t);
  int (*svc_ah_destroy)(struct SVCAUTH *);
};

c_struct SVCAUTH {
  struct svc_auth_ops * svc_ah_ops;
  void * svc_ah_private;
};

c_typedef struct SVCAUTH SVCAUTH;

c_global extern SVCAUTH gssrpc_svc_auth_none;

c_global extern struct svc_auth_ops gssrpc_svc_auth_gssapi_ops;

c_proto enum auth_stat gssrpc__svcauth_gssapi(struct svc_req * arg0, struct rpc_msg * arg1, bool_t * arg2);

c_enum xprt_stat { XPRT_DIED, XPRT_MOREREQS, XPRT_IDLE };

c_fwd struct xp_ops;

c_fwd struct SVCXPRT;

c_struct xp_ops {
  bool_t (*xp_recv)(struct SVCXPRT *, struct rpc_msg *);
  enum xprt_stat (*xp_stat)(struct SVCXPRT *);
  bool_t (*xp_getargs)(struct SVCXPRT *, xdrproc_t, void *);
  bool_t (*xp_reply)(struct SVCXPRT *, struct rpc_msg *);
  bool_t (*xp_freeargs)(struct SVCXPRT *, xdrproc_t, void *);
  void (*xp_destroy)(struct SVCXPRT *);
};

c_struct SVCXPRT {
  int xp_sock;
  u_short xp_port;
  struct xp_ops * xp_ops;
  int xp_addrlen;
  struct sockaddr_in xp_raddr;
  struct opaque_auth xp_verf;
  SVCAUTH * xp_auth;
  void * xp_p1;
  void * xp_p2;
  int xp_laddrlen;
  struct sockaddr_in xp_laddr;
};

c_typedef struct SVCXPRT SVCXPRT;

c_struct svc_req {
  rpcprog_t rq_prog;
  rpcvers_t rq_vers;
  rpcproc_t rq_proc;
  struct opaque_auth rq_cred;
  void * rq_clntcred;
  void * rq_svccred;
  void * rq_clntname;
  SVCXPRT * rq_xprt;
};

c_proto extern bool_t gssrpc_svc_sendreply(SVCXPRT * arg0, xdrproc_t arg1, caddr_t arg2);

c_struct _auth_gssapi_name {
  char * name;
  gss_OID type;
};

c_typedef struct _auth_gssapi_name auth_gssapi_name;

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

c_typedef void (*auth_gssapi_log_badauth_func)(OM_uint32, OM_uint32, struct sockaddr_in *, caddr_t);

c_typedef void (*auth_gssapi_log_badauth2_func)(OM_uint32, OM_uint32, SVCXPRT *, caddr_t);

c_typedef void (*auth_gssapi_log_badverf_func)(gss_name_t, gss_name_t, struct svc_req *, struct rpc_msg *, caddr_t);

c_typedef void (*auth_gssapi_log_miscerr_func)(struct svc_req *, struct rpc_msg *, char *, caddr_t);

c_proto bool_t gssrpc_xdr_authgssapi_creds(XDR * arg0, auth_gssapi_creds * arg1);

c_proto bool_t gssrpc_xdr_authgssapi_init_arg(XDR * arg0, auth_gssapi_init_arg * arg1);

c_proto bool_t gssrpc_xdr_authgssapi_init_res(XDR * arg0, auth_gssapi_init_res * arg1);

c_proto bool_t gssrpc_auth_gssapi_wrap_data(OM_uint32 * major, OM_uint32 * minor, gss_ctx_id_t context, uint32_t seq_num, XDR * out_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr);

c_proto bool_t gssrpc_auth_gssapi_unwrap_data(OM_uint32 * major, OM_uint32 * minor, gss_ctx_id_t context, uint32_t seq_num, XDR * in_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr);

c_proto void gssrpc_auth_gssapi_display_status(char * msg, OM_uint32 major, OM_uint32 minor);

c_proto bool_t gssrpc_auth_gssapi_seal_seq(gss_ctx_id_t context, uint32_t seq_num, gss_buffer_t out_buf);

c_proto bool_t gssrpc_auth_gssapi_unseal_seq(gss_ctx_id_t context, gss_buffer_t in_buf, uint32_t * seq_num);

c_proto bool_t gssrpc_svcauth_gssapi_set_names(auth_gssapi_name * names, int num);

c_proto void gssrpc_svcauth_gssapi_unset_names(void);

c_proto void gssrpc_svcauth_gssapi_set_log_badauth_func(auth_gssapi_log_badauth_func func, caddr_t data);

c_proto void gssrpc_svcauth_gssapi_set_log_badauth2_func(auth_gssapi_log_badauth2_func func, caddr_t data);

c_proto void gssrpc_svcauth_gssapi_set_log_badverf_func(auth_gssapi_log_badverf_func func, caddr_t data);

c_proto void gssrpc_svcauth_gssapi_set_log_miscerr_func(auth_gssapi_log_miscerr_func func, caddr_t data);

c_proto extern void gssrpcint_printf(const char * format, ...);

c_typedef int32_t krb5_int32;

c_typedef krb5_int32 krb5_error_code;

c_global int gssrpc_svc_debug_gssapi = 0;

c_fn void gssrpcint_printf(const char * format, ...) {
  va_list ap;
  __builtin_va_start(ap, format);
  vprintf(format, ap);
  __builtin_va_end(ap);
}

c_struct _svc_auth_gssapi_data {
  bool_t established;
  gss_ctx_id_t context;
  gss_name_t client_name;
  gss_name_t server_name;
  gss_cred_id_t server_creds;
  uint32_t expiration;
  uint32_t seq_num;
  uint32_t key;
  SVCAUTH svcauth;
  gss_buffer_desc prev_verf;
};

c_typedef struct _svc_auth_gssapi_data svc_auth_gssapi_data;

c_proto static bool_t svc_auth_gssapi_wrap(SVCAUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_proto static bool_t svc_auth_gssapi_unwrap(SVCAUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_proto static bool_t svc_auth_gssapi_destroy(SVCAUTH * arg0);

c_proto static svc_auth_gssapi_data * create_client(void);

c_proto static svc_auth_gssapi_data * get_client(gss_buffer_t client_handle);

c_proto static void destroy_client(svc_auth_gssapi_data * client_data);

c_proto static void clean_client(void);

c_proto static void cleanup(void);

c_proto static void client_expire(svc_auth_gssapi_data * client_data, uint32_t exp);

c_proto static void dump_db(char * msg);

c_global struct svc_auth_ops gssrpc_svc_auth_gssapi_ops = { svc_auth_gssapi_wrap, svc_auth_gssapi_unwrap, svc_auth_gssapi_destroy };

c_global static gss_cred_id_t * server_creds_list = ((void *)0);

c_global static gss_name_t * server_name_list = ((void *)0);

c_global static int server_creds_count = 0;

c_global static auth_gssapi_log_badauth_func log_badauth = ((void *)0);

c_global static caddr_t log_badauth_data = ((void *)0);

c_global static auth_gssapi_log_badauth2_func log_badauth2 = ((void *)0);

c_global static caddr_t log_badauth2_data = ((void *)0);

c_global static auth_gssapi_log_badverf_func log_badverf = ((void *)0);

c_global static caddr_t log_badverf_data = ((void *)0);

c_global static auth_gssapi_log_miscerr_func log_miscerr = ((void *)0);

c_global static caddr_t log_miscerr_data = ((void *)0);

c_struct _client_list {
  svc_auth_gssapi_data * client;
  struct _client_list * next;
};

c_typedef struct _client_list client_list;

c_global static client_list * clients = ((void *)0);

c_fn static void badauth(OM_uint32 maj, OM_uint32 minor, SVCXPRT * xprt) {
  if (log_badauth != ((void *)0))
    (*log_badauth)(maj, minor, &xprt->xp_raddr, log_badauth_data);
  if (log_badauth2 != ((void *)0))
    (*log_badauth2)(maj, minor, xprt, log_badauth2_data);
}

c_fn enum auth_stat gssrpc__svcauth_gssapi(struct svc_req * rqst, struct rpc_msg * msg, bool_t * no_dispatch) {
  XDR xdrs;
  auth_gssapi_creds creds;
  auth_gssapi_init_arg call_arg;
  auth_gssapi_init_res call_res;
  gss_buffer_desc output_token;
  gss_buffer_desc in_buf;
  gss_buffer_desc out_buf;
  gss_cred_id_t server_creds;
  struct gss_channel_bindings_struct bindings;
  struct gss_channel_bindings_struct * bindp;
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  OM_uint32 time_rec;
  struct opaque_auth * cred;
  struct opaque_auth * verf;
  svc_auth_gssapi_data * client_data;
  int i;
  enum auth_stat ret;
  OM_uint32 ret_flags;
  uint32_t seq_num;
  if (secure_getenv("GSSRPC_ALLOW_AUTH_GSSAPI") == ((void *)0))
    return AUTH_REJECTEDCRED;
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("svcauth_gssapi: starting\x0a");
  clean_client();
  rqst->rq_xprt->xp_auth = &gssrpc_svc_auth_none;
  memset(&call_arg, 0, (sizeof((call_arg))));
  memset(&call_res, 0, (sizeof((call_res))));
  creds.client_handle.length = 0;
  creds.client_handle.value = ((void *)0);
  cred = &msg->ru.RM_cmb.cb_cred;
  verf = &msg->ru.RM_cmb.cb_verf;
  if (cred->oa_length == 0) {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: empty creds, failing\x0a");
    if (log_miscerr)
      (*log_miscerr)(rqst, msg, "empty client credentials", log_miscerr_data);
    ret = AUTH_BADCRED;
    goto error;
  }
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("svcauth_gssapi: decoding credentials\x0a");
  gssrpc_xdrmem_create(&xdrs, cred->oa_base, cred->oa_length, XDR_DECODE);
  memset(&creds, 0, (sizeof((creds))));
  if (!gssrpc_xdr_authgssapi_creds(&xdrs, &creds)) {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: failed decoding creds\x0a");
    if (log_miscerr)
      (*log_miscerr)(rqst, msg, "protocol error in client credentials", log_miscerr_data);
    gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_creds, &creds);
    if ((&xdrs)->x_ops->x_destroy)
      (*(&xdrs)->x_ops->x_destroy)(&xdrs);
    ret = AUTH_BADCRED;
    goto error;
  }
  if ((&xdrs)->x_ops->x_destroy)
    (*(&xdrs)->x_ops->x_destroy)(&xdrs);
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("svcauth_gssapi: got credentials, version %d, client_handle len %d\x0a", creds.version, (int)creds.client_handle.length);
  if (creds.version != 2) {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: bad credential version\x0a");
    if (log_miscerr)
      (*log_miscerr)(rqst, msg, "unsupported client credentials version", log_miscerr_data);
    ret = AUTH_BADCRED;
    goto error;
  }
  if (gssrpc_svc_debug_gssapi) {
    if (creds.auth_msg && rqst->rq_proc == 0) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: GSSAPI_EXIT, cleaning up\x0a");
      gssrpc_svc_sendreply(rqst->rq_xprt, gssrpc_xdr_void, ((void *)0));
      gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_creds, &creds);
      cleanup();
      exit(0);
    }
  }
  if (creds.auth_msg && rqst->rq_proc == 1) {
    if (creds.client_handle.length != 0) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: non-empty handle on GSSAPI_INIT\x0a");
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "protocol error in client handle", log_miscerr_data);
      ret = AUTH_FAILED;
      goto error;
    }
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: GSSAPI_INIT, creating client.\x0a");
    client_data = create_client();
    if (client_data == ((void *)0)) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: create_client failed\x0a");
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "internal error creating client record", log_miscerr_data);
      ret = AUTH_FAILED;
      goto error;
    }
  } else {
    if (creds.client_handle.length < 4) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: expected creds length at least 4\x0a");
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "protocol error in client credentials", log_miscerr_data);
      ret = AUTH_FAILED;
      goto error;
    }
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: incoming client_handle %d, len %d\x0a", *((uint32_t *)creds.client_handle.value), (int)creds.client_handle.length);
    client_data = get_client(&creds.client_handle);
    if (client_data == ((void *)0)) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: client_handle lookup failed\x0a");
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "invalid client handle received", log_miscerr_data);
      ret = AUTH_BADCRED;
      goto error;
    }
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: client_handle lookup succeeded\x0a");
  }
  call_res.client_handle.length = (sizeof((client_data->key)));
  call_res.client_handle.value = (char *)&client_data->key;
  rqst->rq_xprt->xp_auth = &client_data->svcauth;
  if (client_data->established == (0)) {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: context is not established\x0a");
    if (creds.auth_msg == (0)) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: expected auth_msg TRUE\x0a");
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "protocol error on incomplete connection", log_miscerr_data);
      ret = AUTH_REJECTEDCRED;
      goto error;
    }
    if (rqst->rq_proc != 1 && rqst->rq_proc != 2) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: unacceptable procedure %d\x0a", rqst->rq_proc);
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "protocol error on incomplete connection", log_miscerr_data);
      ret = AUTH_FAILED;
      goto error;
    }
    if (!(*(rqst->rq_xprt)->xp_ops->xp_getargs)((rqst->rq_xprt), ((xdrproc_t)gssrpc_xdr_authgssapi_init_arg), (&call_arg))) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: cannot decode args\x0a");
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "protocol error in procedure arguments", log_miscerr_data);
      ret = AUTH_BADCRED;
      goto error;
    }
    switch (call_arg.version) {
    case 1:
    case 2:
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "Warning: Accepted old RPC protocol request", log_miscerr_data);
    call_res.version = 1;
    break;
    case 3:
    case 4:
      call_res.version = call_arg.version;
    break;
    default:
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: bad GSSAPI_INIT version\x0a");
    if (log_miscerr)
      (*log_miscerr)(rqst, msg, "unsupported GSSAPI_INIT version", log_miscerr_data);
    ret = AUTH_BADCRED;
    goto error;
    }
    if (call_arg.version >= 3) {
      memset(&bindings, 0, (sizeof((bindings))));
      bindings.application_data.length = 0;
      bindings.initiator_addrtype = 2;
      bindings.initiator_address.length = 4;
      bindings.initiator_address.value = &(&(rqst->rq_xprt)->xp_raddr)->sin_addr.s_addr;
      if (rqst->rq_xprt->xp_laddrlen > 0) {
        bindings.acceptor_addrtype = 2;
        bindings.acceptor_address.length = 4;
        bindings.acceptor_address.value = &rqst->rq_xprt->xp_laddr.sin_addr.s_addr;
      } else {
        if (log_miscerr)
          (*log_miscerr)(rqst, msg, "cannot get local address", log_miscerr_data);
        ret = AUTH_FAILED;
        goto error;
      }
      bindp = &bindings;
    } else {
      bindp = ((gss_channel_bindings_t)0);
    }
    for (i = 0; i < server_creds_count; i++) {
      if (client_data->server_creds != ((void *)0)) {
        if (gssrpc_svc_debug_gssapi >= 99)
          gssrpcint_printf("svcauth_gssapi: using's clients server_creds\x0a");
        server_creds = client_data->server_creds;
      } else {
        if (gssrpc_svc_debug_gssapi >= 99)
          gssrpcint_printf("svcauth_gssapi: trying creds %d\x0a", i);
        server_creds = server_creds_list[i];
      }
      if (i != 0)
        gss_release_buffer(&minor_stat, &output_token);
      call_res.gss_major = gss_accept_sec_context(&call_res.gss_minor, &client_data->context, server_creds, &call_arg.token, bindp, &client_data->client_name, ((void *)0), &output_token, &ret_flags, &time_rec, ((void *)0));
      if (server_creds == client_data->server_creds)
        break;
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("accept_sec_context returned 0x%x 0x%x not-us=%#x\x0a", call_res.gss_major, call_res.gss_minor, (int)(-1765328349L));
      if (call_res.gss_major == 0 || call_res.gss_major == (1 << (0 + 0))) {
        if (gssrpc_svc_debug_gssapi >= 99)
          gssrpcint_printf("svcauth_gssapi: creds are correct, storing\x0a");
        client_data->server_creds = server_creds;
        client_data->server_name = server_name_list[i];
        break;
      } else
        if (call_res.gss_major != (((OM_uint32)13UL) << 16) || ((krb5_error_code)call_res.gss_minor != (krb5_error_code)(-1765328349L))) {
          break;
        }
    }
    gssstat = call_res.gss_major;
    minor_stat = call_res.gss_minor;
    gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_init_arg, &call_arg);
    memset(&call_arg, 0, (sizeof((call_arg))));
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: accept_sec_context returned %#x %#x\x0a", call_res.gss_major, call_res.gss_minor);
    if (call_res.gss_major != 0 && call_res.gss_major != (1 << (0 + 0))) {
      if (gssrpc_svc_debug_gssapi)
        gssrpc_auth_gssapi_display_status("accepting context", call_res.gss_major, call_res.gss_minor);
      badauth(call_res.gss_major, call_res.gss_minor, rqst->rq_xprt);
      gss_release_buffer(&minor_stat, &output_token);
      gssrpc_svc_sendreply(rqst->rq_xprt, (xdrproc_t)gssrpc_xdr_authgssapi_init_res, (caddr_t)&call_res);
      *no_dispatch = (1);
      ret = AUTH_OK;
      goto error;
    }
    if (output_token.length != 0) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: got new output token\x0a");
      {
        (call_res.token).length = (output_token).length;
        (call_res.token).value = (output_token).value;
      }
      ;
    }
    if (gssstat == 0) {
      client_data->seq_num = rand();
      client_expire(client_data, (time_rec == ((OM_uint32)4294967295UL) ? 60 * 60 * 24 : time_rec) + time(0));
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: context established, isn %d\x0a", client_data->seq_num);
      if (gssrpc_auth_gssapi_seal_seq(client_data->context, client_data->seq_num, &call_res.signed_isn) == (0)) {
        ret = AUTH_FAILED;
        if (log_miscerr)
          (*log_miscerr)(rqst, msg, "internal error sealing sequence number", log_miscerr_data);
        gss_release_buffer(&minor_stat, &output_token);
        goto error;
      }
    }
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: sending reply\x0a");
    gssrpc_svc_sendreply(rqst->rq_xprt, (xdrproc_t)gssrpc_xdr_authgssapi_init_res, (caddr_t)&call_res);
    *no_dispatch = (1);
    if (gssstat == 0) {
      gss_release_buffer(&minor_stat, &call_res.signed_isn);
      client_data->established = (1);
    }
    gss_release_buffer(&minor_stat, &output_token);
  } else {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: context is established\x0a");
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: checking verifier, len %d\x0a", verf->oa_length);
    in_buf.length = verf->oa_length;
    in_buf.value = verf->oa_base;
    if (gssrpc_auth_gssapi_unseal_seq(client_data->context, &in_buf, &seq_num) == (0)) {
      ret = AUTH_BADVERF;
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "internal error unsealing sequence number", log_miscerr_data);
      goto error;
    }
    if (seq_num != client_data->seq_num + 1) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: expected isn %d, got %d\x0a", client_data->seq_num + 1, seq_num);
      if (log_badverf != ((void *)0))
        (*log_badverf)(client_data->client_name, client_data->server_name, rqst, msg, log_badverf_data);
      ret = AUTH_REJECTEDVERF;
      goto error;
    }
    client_data->seq_num++;
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: seq_num %d okay\x0a", seq_num);
    if (client_data->prev_verf.length != 0) {
      gss_release_buffer(&minor_stat, &client_data->prev_verf);
      client_data->prev_verf.length = 0;
    }
    seq_num = client_data->seq_num + 1;
    if (gssrpc_auth_gssapi_seal_seq(client_data->context, seq_num, &out_buf) == (0)) {
      ret = AUTH_FAILED;
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "internal error sealing sequence number", log_miscerr_data);
      goto error;
    }
    client_data->seq_num++;
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi; response seq_num %d\x0a", seq_num);
    rqst->rq_xprt->xp_verf.oa_flavor = 300001;
    rqst->rq_xprt->xp_verf.oa_base = out_buf.value;
    rqst->rq_xprt->xp_verf.oa_length = out_buf.length;
    client_data->prev_verf.value = out_buf.value;
    client_data->prev_verf.length = out_buf.length;
    if (creds.auth_msg == (1)) {
      switch (rqst->rq_proc) {
      case 3:
        if (gssrpc_svc_debug_gssapi >= 99)
          gssrpcint_printf("svcauth_gssapi: GSSAPI_MSG, getting args\x0a");
      if (!(*(rqst->rq_xprt)->xp_ops->xp_getargs)((rqst->rq_xprt), ((xdrproc_t)gssrpc_xdr_authgssapi_init_arg), (&call_arg))) {
        if (gssrpc_svc_debug_gssapi >= 99)
          gssrpcint_printf("svcauth_gssapi: cannot decode args\x0a");
        if (log_miscerr)
          (*log_miscerr)(rqst, msg, "protocol error in call arguments", log_miscerr_data);
        ret = AUTH_BADCRED;
        goto error;
      }
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: processing token\x0a");
      gssstat = gss_process_context_token(&minor_stat, client_data->context, &call_arg.token);
      gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_init_arg, &call_arg);
      if (gssstat != 0) {
        if (gssrpc_svc_debug_gssapi)
          gssrpc_auth_gssapi_display_status("processing token", gssstat, minor_stat);
        ret = AUTH_FAILED;
        goto error;
      }
      gssrpc_svc_sendreply(rqst->rq_xprt, gssrpc_xdr_void, ((void *)0));
      *no_dispatch = (1);
      break;
      case 4:
        if (gssrpc_svc_debug_gssapi >= 99)
          gssrpcint_printf("svcauth_gssapi: GSSAPI_DESTROY\x0a");
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("svcauth_gssapi: sending reply\x0a");
      gssrpc_svc_sendreply(rqst->rq_xprt, gssrpc_xdr_void, ((void *)0));
      *no_dispatch = (1);
      destroy_client(client_data);
      rqst->rq_xprt->xp_auth = ((void *)0);
      break;
      default:
        if (gssrpc_svc_debug_gssapi >= 99)
          gssrpcint_printf("svcauth_gssapi: unacceptable procedure %d\x0a", rqst->rq_proc);
      if (log_miscerr)
        (*log_miscerr)(rqst, msg, "invalid call procedure number", log_miscerr_data);
      ret = AUTH_FAILED;
      goto error;
      }
    } else {
      rqst->rq_clntcred = (char *)client_data->client_name;
      rqst->rq_svccred = (char *)client_data->context;
    }
  }
  if (creds.client_handle.length != 0) {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: freeing client_handle len %d\x0a", (int)creds.client_handle.length);
    gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_creds, &creds);
  }
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("\x0a");
  return AUTH_OK;
  error:
  gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_init_arg, &call_arg);
  if (creds.client_handle.length != 0) {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi: freeing client_handle len %d\x0a", (int)creds.client_handle.length);
    gssrpc_xdr_free((xdrproc_t)gssrpc_xdr_authgssapi_creds, &creds);
  }
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("\x0a");
  return ret;
}

c_fn static void cleanup(void) {
  client_list * c;
  client_list * c2;
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("cleanup_and_exit: starting\x0a");
  c = clients;
  while (c) {
    c2 = c;
    c = c->next;
    destroy_client(c2->client);
    free(c2);
  }
  exit(0);
}

c_fn static svc_auth_gssapi_data * create_client(void) {
  client_list * c;
  svc_auth_gssapi_data * client_data;
  static int client_key = 1;
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("svcauth_gssapi: empty creds, creating\x0a");
  client_data = (svc_auth_gssapi_data *)malloc((sizeof((*client_data))));
  if (client_data == ((void *)0))
    return ((void *)0);
  memset(client_data, 0, (sizeof((*client_data))));
  if (gssrpc_svc_debug_gssapi >= 2)
    gssrpcint_printf("create_client: new client_data = %p\x0a", (void *)client_data);
  client_data->established = 0;
  client_data->context = ((gss_ctx_id_t)0);
  client_data->expiration = time(0) + 60 * 15;
  client_data->svcauth.svc_ah_ops = &gssrpc_svc_auth_gssapi_ops;
  client_data->svcauth.svc_ah_private = (caddr_t)client_data;
  client_data->key = client_key++;
  c = (client_list *)malloc((sizeof(client_list)));
  if (c == ((void *)0))
    return ((void *)0);
  c->client = client_data;
  c->next = ((void *)0);
  if (clients == ((void *)0))
    clients = c;
  else {
    c->next = clients;
    clients = c;
  }
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("svcauth_gssapi: new handle %d\x0a", client_data->key);
  if (gssrpc_svc_debug_gssapi >= 2)
    gssrpcint_printf("create_client: done\x0a");
  return client_data;
}

c_fn static void client_expire(svc_auth_gssapi_data * client_data, uint32_t exp) {
  client_data->expiration = exp;
}

c_fn static svc_auth_gssapi_data * get_client(gss_buffer_t client_handle) {
  client_list * c;
  uint32_t handle;
  memcpy(&handle, client_handle->value, 4);
  if (gssrpc_svc_debug_gssapi >= 2)
    gssrpcint_printf("get_client: looking for client %d\x0a", handle);
  c = clients;
  while (c) {
    if (c->client->key == handle)
      return c->client;
    c = c->next;
  }
  if (gssrpc_svc_debug_gssapi >= 2)
    gssrpcint_printf("get_client: client_handle lookup failed\x0a");
  return ((void *)0);
}

c_fn static void destroy_client(svc_auth_gssapi_data * client_data) {
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  gss_buffer_desc out_buf;
  client_list * c;
  client_list * c2;
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("destroy_client: destroying client_data\x0a");
  if (gssrpc_svc_debug_gssapi >= 2)
    gssrpcint_printf("destroy_client: client_data = %p\x0a", (void *)client_data);
  if (gssrpc_svc_debug_gssapi >= 3)
    dump_db("before frees");
  gssstat = gss_delete_sec_context(&minor_stat, &client_data->context, &out_buf);
  if (gssstat != 0)
    if (gssrpc_svc_debug_gssapi)
      gssrpc_auth_gssapi_display_status("deleting context", gssstat, minor_stat);
  gss_release_buffer(&minor_stat, &out_buf);
  gss_release_name(&minor_stat, &client_data->client_name);
  if (client_data->prev_verf.length != 0)
    gss_release_buffer(&minor_stat, &client_data->prev_verf);
  if (clients == ((void *)0)) {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("destroy_client: called on empty database\x0a");
    abort();
  } else
    if (clients->client == client_data) {
      c = clients;
      clients = clients->next;
      free(c);
    } else {
      c2 = clients;
      c = clients->next;
      while (c) {
        if (c->client == client_data) {
          c2->next = c->next;
          free(c);
          goto done;
        } else {
          c2 = c;
          c = c->next;
        }
      }
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("destroy_client: client_handle delete failed\x0a");
      abort();
    }
  done:
  if (gssrpc_svc_debug_gssapi >= 2)
    gssrpcint_printf("destroy_client: client %d destroyed\x0a", client_data->key);
  free(client_data);
}

c_fn static void dump_db(char * msg) {
  svc_auth_gssapi_data * client_data;
  client_list * c;
  if (gssrpc_svc_debug_gssapi >= 3)
    gssrpcint_printf("dump_db: %s:\x0a", msg);
  c = clients;
  while (c) {
    client_data = c->client;
    if (gssrpc_svc_debug_gssapi >= 3)
      gssrpcint_printf("\x09client_data = %p, exp = %d\x0a", (void *)client_data, client_data->expiration);
    c = c->next;
  }
  if (gssrpc_svc_debug_gssapi >= 3)
    gssrpcint_printf("\x0a");
}

c_fn static void clean_client(void) {
  svc_auth_gssapi_data * client_data;
  client_list * c;
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("clean_client: starting\x0a");
  c = clients;
  while (c) {
    client_data = c->client;
    if (gssrpc_svc_debug_gssapi >= 2)
      gssrpcint_printf("clean_client: client_data = %p\x0a", (void *)client_data);
    if (client_data->expiration < time(0)) {
      if (gssrpc_svc_debug_gssapi >= 99)
        gssrpcint_printf("clean_client: client %d expired\x0a", client_data->key);
      destroy_client(client_data);
      c = clients;
    } else {
      c = c->next;
    }
  }
  if (gssrpc_svc_debug_gssapi >= 99)
    gssrpcint_printf("clean_client: done\x0a");
}

c_fn bool_t gssrpc_svcauth_gssapi_set_names(auth_gssapi_name * names, int num) {
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  gss_buffer_desc in_buf;
  int i;
  if (num == 0)
    for (; names[num].name != ((void *)0); num++)
      ;
  server_creds_list = ((void *)0);
  server_name_list = ((void *)0);
  server_creds_list = (gss_cred_id_t *)malloc(num * (sizeof(gss_cred_id_t)));
  if (server_creds_list == ((void *)0))
    goto fail;
  server_name_list = (gss_name_t *)malloc(num * (sizeof(gss_name_t)));
  if (server_name_list == ((void *)0))
    goto fail;
  for (i = 0; i < num; i++) {
    server_name_list[i] = 0;
    server_creds_list[i] = 0;
  }
  server_creds_count = num;
  for (i = 0; i < num; i++) {
    in_buf.value = names[i].name;
    in_buf.length = strlen(in_buf.value) + 1;
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svcauth_gssapi_set_names: importing %s\x0a", names[i].name);
    gssstat = gss_import_name(&minor_stat, &in_buf, names[i].type, &server_name_list[i]);
    if (gssstat != 0) {
      if (gssrpc_svc_debug_gssapi)
        gssrpc_auth_gssapi_display_status("importing name", gssstat, minor_stat);
      goto fail;
    }
    gssstat = gss_acquire_cred(&minor_stat, server_name_list[i], 0, ((gss_OID_set)0), 2, &server_creds_list[i], ((void *)0), ((void *)0));
    if (gssstat != 0) {
      if (gssrpc_svc_debug_gssapi)
        gssrpc_auth_gssapi_display_status("acquiring credentials", gssstat, minor_stat);
      goto fail;
    }
  }
  return (1);
  fail:
  gssrpc_svcauth_gssapi_unset_names();
  return (0);
}

c_fn void gssrpc_svcauth_gssapi_unset_names(void) {
  int i;
  OM_uint32 minor_stat;
  if (server_creds_list) {
    for (i = 0; i < server_creds_count; i++)
      if (server_creds_list[i])
        gss_release_cred(&minor_stat, &server_creds_list[i]);
    free(server_creds_list);
    server_creds_list = ((void *)0);
  }
  if (server_name_list) {
    for (i = 0; i < server_creds_count; i++)
      if (server_name_list[i])
        gss_release_name(&minor_stat, &server_name_list[i]);
    free(server_name_list);
    server_name_list = ((void *)0);
  }
  server_creds_count = 0;
}

c_fn void gssrpc_svcauth_gssapi_set_log_badauth_func(auth_gssapi_log_badauth_func func, caddr_t data) {
  log_badauth = func;
  log_badauth_data = data;
}

c_fn void gssrpc_svcauth_gssapi_set_log_badauth2_func(auth_gssapi_log_badauth2_func func, caddr_t data) {
  log_badauth2 = func;
  log_badauth2_data = data;
}

c_fn void gssrpc_svcauth_gssapi_set_log_badverf_func(auth_gssapi_log_badverf_func func, caddr_t data) {
  log_badverf = func;
  log_badverf_data = data;
}

c_fn void gssrpc_svcauth_gssapi_set_log_miscerr_func(auth_gssapi_log_miscerr_func func, caddr_t data) {
  log_miscerr = func;
  log_miscerr_data = data;
}

c_fn static bool_t svc_auth_gssapi_wrap(SVCAUTH * auth, XDR * out_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  if (!((svc_auth_gssapi_data *)(auth)->svc_ah_private)->established) {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svc_gssapi_wrap: not established, noop\x0a");
    return (*xdr_func)(out_xdrs, xdr_ptr);
  } else
    if (!gssrpc_auth_gssapi_wrap_data(&gssstat, &minor_stat, ((svc_auth_gssapi_data *)(auth)->svc_ah_private)->context, ((svc_auth_gssapi_data *)(auth)->svc_ah_private)->seq_num, out_xdrs, xdr_func, xdr_ptr)) {
      if (gssstat != 0)
        if (gssrpc_svc_debug_gssapi)
          gssrpc_auth_gssapi_display_status("encrypting function arguments", gssstat, minor_stat);
      return (0);
    } else
      return (1);
}

c_fn static bool_t svc_auth_gssapi_unwrap(SVCAUTH * auth, XDR * in_xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  svc_auth_gssapi_data * client_data = ((svc_auth_gssapi_data *)(auth)->svc_ah_private);
  OM_uint32 gssstat;
  OM_uint32 minor_stat;
  if (!client_data->established) {
    if (gssrpc_svc_debug_gssapi >= 99)
      gssrpcint_printf("svc_gssapi_unwrap: not established, noop\x0a");
    return (*xdr_func)(in_xdrs, (auth_gssapi_init_arg *)(void *)xdr_ptr);
  } else
    if (!gssrpc_auth_gssapi_unwrap_data(&gssstat, &minor_stat, client_data->context, client_data->seq_num - 1, in_xdrs, xdr_func, xdr_ptr)) {
      if (gssstat != 0)
        if (gssrpc_svc_debug_gssapi)
          gssrpc_auth_gssapi_display_status("decrypting function arguments", gssstat, minor_stat);
      return (0);
    } else
      return (1);
}

c_fn static bool_t svc_auth_gssapi_destroy(SVCAUTH * auth) {
  svc_auth_gssapi_data * client_data = ((svc_auth_gssapi_data *)(auth)->svc_ah_private);
  destroy_client(client_data);
  return (1);
}

c_tu_end sourceTU

end Krb5.LibRpc.SvcAuthGssapi
