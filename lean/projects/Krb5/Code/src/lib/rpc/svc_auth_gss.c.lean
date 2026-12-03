import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.SvcAuthGss

open C99

c_tu_begin sourceTU "src/lib/rpc/svc_auth_gss.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef unsigned char __u_char;

c_typedef unsigned short __u_short;

c_typedef unsigned int __u_int;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef char * __caddr_t;

c_typedef __int32_t int32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __u_char u_char;

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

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

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_global extern struct opaque_auth gssrpc__null_auth;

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

c_typedef OM_uint32 gss_qop_t;

c_typedef int gss_cred_usage_t;

c_proto OM_uint32 gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 gss_accept_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10);

c_proto OM_uint32 gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 gss_get_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 gss_verify_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_qop_t * arg4);

c_proto OM_uint32 gss_display_name(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2, gss_OID * arg3);

c_proto OM_uint32 gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_proto OM_uint32 gss_release_buffer(OM_uint32 * arg0, gss_buffer_t arg1);

c_proto OM_uint32 gss_sign(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_buffer_t arg3, gss_buffer_t arg4);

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

c_proto void gssrpc_log_debug(const char * fmt, ...);

c_proto void gssrpc_log_status(char * m, OM_uint32 major, OM_uint32 minor);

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

c_global extern struct svc_auth_ops gssrpc_svc_auth_gss_ops;

c_proto enum auth_stat gssrpc__svcauth_gss(struct svc_req * arg0, struct rpc_msg * arg1, bool_t * arg2);

c_proto char * gssrpc_svcauth_gss_get_principal(SVCAUTH * auth);

c_proto bool_t gssrpc_svcauth_gss_set_svc_name(gss_name_t name);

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

c_typedef void (*auth_gssapi_log_badauth_func)(OM_uint32, OM_uint32, struct sockaddr_in *, caddr_t);

c_typedef void (*auth_gssapi_log_badauth2_func)(OM_uint32, OM_uint32, SVCXPRT *, caddr_t);

c_typedef void (*auth_gssapi_log_badverf_func)(gss_name_t, gss_name_t, struct svc_req *, struct rpc_msg *, caddr_t);

c_typedef void (*auth_gssapi_log_miscerr_func)(struct svc_req *, struct rpc_msg *, char *, caddr_t);

c_proto void gssrpc_svcauth_gss_set_log_badauth_func(auth_gssapi_log_badauth_func arg0, caddr_t arg1);

c_proto void gssrpc_svcauth_gss_set_log_badauth2_func(auth_gssapi_log_badauth2_func arg0, caddr_t arg1);

c_proto void gssrpc_svcauth_gss_set_log_badverf_func(auth_gssapi_log_badverf_func arg0, caddr_t arg1);

c_proto void gssrpc_svcauth_gss_set_log_miscerr_func(auth_gssapi_log_miscerr_func arg0, caddr_t data);

c_global int gssrpc_svc_debug_gss = 0;

c_global extern SVCAUTH gssrpc_svc_auth_none;

c_global static auth_gssapi_log_badauth_func log_badauth = ((void *)0);

c_global static caddr_t log_badauth_data = ((void *)0);

c_global static auth_gssapi_log_badauth2_func log_badauth2 = ((void *)0);

c_global static caddr_t log_badauth2_data = ((void *)0);

c_global static auth_gssapi_log_badverf_func log_badverf = ((void *)0);

c_global static caddr_t log_badverf_data = ((void *)0);

c_global static auth_gssapi_log_miscerr_func log_miscerr = ((void *)0);

c_global static caddr_t log_miscerr_data = ((void *)0);

c_proto static bool_t svcauth_gss_destroy(SVCAUTH * arg0);

c_proto static bool_t svcauth_gss_wrap(SVCAUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_proto static bool_t svcauth_gss_unwrap(SVCAUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_proto static bool_t svcauth_gss_nextverf(struct svc_req * arg0, u_int arg1);

c_global struct svc_auth_ops gssrpc_svc_auth_gss_ops = { svcauth_gss_wrap, svcauth_gss_unwrap, svcauth_gss_destroy };

c_struct svc_rpc_gss_data {
  bool_t established;
  gss_cred_id_t cred;
  gss_ctx_id_t ctx;
  struct rpc_gss_sec sec;
  gss_buffer_desc cname;
  u_int seq;
  u_int win;
  u_int seqlast;
  uint32_t seqmask;
  gss_name_t client_name;
  gss_buffer_desc checksum;
};

c_global static gss_name_t svcauth_gss_name = ((void *)0);

c_fn bool_t gssrpc_svcauth_gss_set_svc_name(gss_name_t name) {
  OM_uint32 maj_stat;
  OM_uint32 min_stat;
  gssrpc_log_debug("in svcauth_gss_set_svc_name()");
  if (svcauth_gss_name != ((void *)0)) {
    maj_stat = gss_release_name(&min_stat, &svcauth_gss_name);
    if (maj_stat != 0) {
      gssrpc_log_status("gss_release_name", maj_stat, min_stat);
      return ((0));
    }
    svcauth_gss_name = ((void *)0);
  }
  if (svcauth_gss_name == ((gss_name_t)0))
    return ((1));
  maj_stat = gss_duplicate_name(&min_stat, name, &svcauth_gss_name);
  if (maj_stat != 0) {
    gssrpc_log_status("gss_duplicate_name", maj_stat, min_stat);
    return ((0));
  }
  return ((1));
}

c_fn static bool_t svcauth_gss_acquire_cred(struct svc_rpc_gss_data * gd) {
  OM_uint32 maj_stat;
  OM_uint32 min_stat;
  gssrpc_log_debug("in svcauth_gss_acquire_cred()");
  if (svcauth_gss_name == ((gss_name_t)0))
    return ((1));
  if (gd->cred != ((gss_cred_id_t)0))
    return ((1));
  maj_stat = gss_acquire_cred(&min_stat, svcauth_gss_name, 0, ((gss_OID_set)0), 2, &gd->cred, ((void *)0), ((void *)0));
  if (maj_stat != 0) {
    gssrpc_log_status("gss_acquire_cred", maj_stat, min_stat);
    return ((0));
  }
  return ((1));
}

c_fn static void badauth(OM_uint32 maj, OM_uint32 minor, SVCXPRT * xprt) {
  if (log_badauth != ((void *)0))
    (*log_badauth)(maj, minor, &xprt->xp_raddr, log_badauth_data);
  if (log_badauth2 != ((void *)0))
    (*log_badauth2)(maj, minor, xprt, log_badauth2_data);
}

c_fn static bool_t svcauth_gss_accept_sec_context(struct svc_req * rqst, struct rpc_gss_init_res * gr) {
  struct svc_rpc_gss_data * gd;
  struct rpc_gss_cred * gc;
  gss_buffer_desc recv_tok;
  gss_buffer_desc seqbuf;
  gss_OID mech;
  OM_uint32 maj_stat = 0;
  OM_uint32 min_stat = 0;
  OM_uint32 ret_flags;
  OM_uint32 seq;
  gssrpc_log_debug("in svcauth_gss_accept_context()");
  gd = (*(struct svc_rpc_gss_data * *)&(rqst->rq_xprt->xp_auth)->svc_ah_private);
  gc = (struct rpc_gss_cred *)rqst->rq_clntcred;
  memset(gr, 0, (sizeof((*gr))));
  memset(&recv_tok, 0, (sizeof((recv_tok))));
  if (!(*(rqst->rq_xprt)->xp_ops->xp_getargs)((rqst->rq_xprt), ((xdrproc_t)gssrpc_xdr_rpc_gss_init_args), ((caddr_t)&recv_tok)))
    return ((0));
  gss_release_name(&min_stat, &gd->client_name);
  gd->client_name = ((gss_name_t)0);
  gr->gr_major = gss_accept_sec_context(&gr->gr_minor, &gd->ctx, gd->cred, &recv_tok, ((gss_channel_bindings_t)0), &gd->client_name, &mech, &gr->gr_token, &ret_flags, ((void *)0), ((void *)0));
  (*(rqst->rq_xprt)->xp_ops->xp_freeargs)((rqst->rq_xprt), ((xdrproc_t)gssrpc_xdr_rpc_gss_init_args), ((caddr_t)&recv_tok));
  gssrpc_log_status("accept_sec_context", gr->gr_major, gr->gr_minor);
  if (gr->gr_major != 0 && gr->gr_major != (1 << (0 + 0))) {
    badauth(gr->gr_major, gr->gr_minor, rqst->rq_xprt);
    goto errout;
  }
  gr->gr_ctx.value = "xxxx";
  gr->gr_ctx.length = 4;
  gr->gr_win = (sizeof((gd->seqmask))) * 8;
  gd->sec.mech = mech;
  gd->sec.qop = 0;
  gd->seq = gc->gc_seq;
  gd->win = gr->gr_win;
  if (gr->gr_major == 0) {
    gss_release_buffer(&min_stat, &gd->cname);
    maj_stat = gss_display_name(&min_stat, gd->client_name, &gd->cname, &gd->sec.mech);
    if (maj_stat != 0) {
      gssrpc_log_status("display_name", maj_stat, min_stat);
      goto errout;
    }
    seq = __bswap_32(gr->gr_win);
    seqbuf.value = &seq;
    seqbuf.length = (sizeof((seq)));
    gss_release_buffer(&min_stat, &gd->checksum);
    maj_stat = gss_sign(&min_stat, gd->ctx, 0, &seqbuf, &gd->checksum);
    if (maj_stat != 0) {
      goto errout;
    }
    rqst->rq_xprt->xp_verf.oa_flavor = 6;
    rqst->rq_xprt->xp_verf.oa_base = gd->checksum.value;
    rqst->rq_xprt->xp_verf.oa_length = gd->checksum.length;
  }
  return ((1));
  errout:
  gss_release_buffer(&min_stat, &gr->gr_token);
  return ((0));
}

c_fn static bool_t svcauth_gss_validate(struct svc_req * rqst, struct svc_rpc_gss_data * gd, struct rpc_msg * msg) {
  struct opaque_auth * oa;
  gss_buffer_desc rpcbuf;
  gss_buffer_desc checksum;
  OM_uint32 maj_stat;
  OM_uint32 min_stat;
  OM_uint32 qop_state;
  u_char rpchdr[432];
  int32_t * buf;
  gssrpc_log_debug("in svcauth_gss_validate()");
  memset(rpchdr, 0, (sizeof((rpchdr))));
  oa = &msg->ru.RM_cmb.cb_cred;
  if (oa->oa_length > 400)
    return ((0));
  if ((sizeof((rpchdr))) < (8 * (4) + ((((oa->oa_length) + (4) - 1) / (4)) * (4))))
    return ((0));
  buf = (int32_t *)(void *)rpchdr;
  (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(msg->rm_xid)))));
  (*(((buf)))++ = (int32_t)__bswap_32((((uint32_t)(((int32_t)(msg->rm_direction)))))));
  (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(msg->ru.RM_cmb.cb_rpcvers)))));
  (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(msg->ru.RM_cmb.cb_prog)))));
  (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(msg->ru.RM_cmb.cb_vers)))));
  (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(msg->ru.RM_cmb.cb_proc)))));
  (*(((buf)))++ = (int32_t)__bswap_32((((uint32_t)(((int32_t)(oa->oa_flavor)))))));
  (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(oa->oa_length)))));
  if (oa->oa_length) {
    memcpy((caddr_t)buf, oa->oa_base, oa->oa_length);
    buf += ((((oa->oa_length) + (4) - 1) / (4)) * (4)) / (sizeof(int32_t));
  }
  rpcbuf.value = rpchdr;
  rpcbuf.length = (u_char *)buf - rpchdr;
  checksum.value = msg->ru.RM_cmb.cb_verf.oa_base;
  checksum.length = msg->ru.RM_cmb.cb_verf.oa_length;
  maj_stat = gss_verify_mic(&min_stat, gd->ctx, &rpcbuf, &checksum, &qop_state);
  if (maj_stat != 0) {
    gssrpc_log_status("gss_verify_mic", maj_stat, min_stat);
    if (log_badverf != ((void *)0))
      (*log_badverf)(gd->client_name, svcauth_gss_name, rqst, msg, log_badverf_data);
    return ((0));
  }
  return ((1));
}

c_fn static bool_t svcauth_gss_nextverf(struct svc_req * rqst, u_int num) {
  struct svc_rpc_gss_data * gd;
  gss_buffer_desc signbuf;
  OM_uint32 maj_stat;
  OM_uint32 min_stat;
  gssrpc_log_debug("in svcauth_gss_nextverf()");
  if (rqst->rq_xprt->xp_auth == ((void *)0))
    return ((0));
  gd = (*(struct svc_rpc_gss_data * *)&(rqst->rq_xprt->xp_auth)->svc_ah_private);
  gss_release_buffer(&min_stat, &gd->checksum);
  signbuf.value = &num;
  signbuf.length = (sizeof((num)));
  maj_stat = gss_get_mic(&min_stat, gd->ctx, gd->sec.qop, &signbuf, &gd->checksum);
  if (maj_stat != 0) {
    gssrpc_log_status("gss_get_mic", maj_stat, min_stat);
    return ((0));
  }
  rqst->rq_xprt->xp_verf.oa_flavor = 6;
  rqst->rq_xprt->xp_verf.oa_base = (caddr_t)gd->checksum.value;
  rqst->rq_xprt->xp_verf.oa_length = (u_int)gd->checksum.length;
  return ((1));
}

c_fn static enum auth_stat svcauth_gss_check_call(struct svc_req * rqst, struct svc_rpc_gss_data * gd, struct rpc_gss_cred * gc, struct rpc_msg * msg, bool_t * no_dispatch) {
  u_int offset;
  if (!gd->established)
    return (RPCSEC_GSS_CREDPROBLEM);
  if (gc->gc_seq > 2147483648U)
    return (RPCSEC_GSS_CTXPROBLEM);
  if (gd->seqlast >= gc->gc_seq) {
    offset = gd->seqlast - gc->gc_seq;
    if (offset >= gd->win || (gd->seqmask & ((uint32_t)1 << offset))) {
      *no_dispatch = 1;
      return (RPCSEC_GSS_CTXPROBLEM);
    }
  }
  if (!svcauth_gss_validate(rqst, gd, msg))
    return (RPCSEC_GSS_CREDPROBLEM);
  if (gc->gc_seq > gd->seqlast) {
    offset = gc->gc_seq - gd->seqlast;
    gd->seqlast = gc->gc_seq;
    if (offset >= (sizeof((gd->seqmask))) * 8)
      gd->seqmask = 0;
    else
      gd->seqmask <<= offset;
    offset = 0;
  } else {
    offset = gd->seqlast - gc->gc_seq;
  }
  gd->seqmask |= ((uint32_t)1 << offset);
  gd->seq = gc->gc_seq;
  gd->sec.svc = gc->gc_svc;
  return (AUTH_OK);
}

c_fn enum auth_stat gssrpc__svcauth_gss(struct svc_req * rqst, struct rpc_msg * msg, bool_t * no_dispatch) {
  enum auth_stat retstat;
  XDR xdrs;
  SVCAUTH * auth;
  struct svc_rpc_gss_data * gd;
  struct rpc_gss_cred * gc;
  struct rpc_gss_init_res gr;
  enum auth_stat auth_stat;
  int call_stat;
  OM_uint32 min_stat;
  gssrpc_log_debug("in svcauth_gss()");
  rqst->rq_xprt->xp_verf = gssrpc__null_auth;
  if (rqst->rq_xprt->xp_auth == ((void *)0) || rqst->rq_xprt->xp_auth == &gssrpc_svc_auth_none) {
    if ((auth = calloc((sizeof((*auth))), 1)) == ((void *)0)) {
      fprintf(stderr, "svcauth_gss: out_of_memory\x0a");
      return (AUTH_FAILED);
    }
    if ((gd = calloc((sizeof((*gd))), 1)) == ((void *)0)) {
      fprintf(stderr, "svcauth_gss: out_of_memory\x0a");
      return (AUTH_FAILED);
    }
    auth->svc_ah_ops = &gssrpc_svc_auth_gss_ops;
    (*(struct svc_rpc_gss_data * *)&(auth)->svc_ah_private) = gd;
    rqst->rq_xprt->xp_auth = auth;
  } else
    gd = (*(struct svc_rpc_gss_data * *)&(rqst->rq_xprt->xp_auth)->svc_ah_private);
  gssrpc_log_debug("xp_auth=%p, gd=%p", rqst->rq_xprt->xp_auth, gd);
  if (rqst->rq_cred.oa_length <= 0)
    return (AUTH_BADCRED);
  gc = (struct rpc_gss_cred *)rqst->rq_clntcred;
  memset(gc, 0, (sizeof((*gc))));
  gssrpc_log_debug("calling xdrmem_create()");
  gssrpc_log_debug("oa_base=%p, oa_length=%u", rqst->rq_cred.oa_base, rqst->rq_cred.oa_length);
  gssrpc_xdrmem_create(&xdrs, rqst->rq_cred.oa_base, rqst->rq_cred.oa_length, XDR_DECODE);
  gssrpc_log_debug("xdrmem_create() returned");
  if (!gssrpc_xdr_rpc_gss_cred(&xdrs, gc)) {
    gssrpc_log_debug("xdr_rpc_gss_cred() failed");
    if ((&xdrs)->x_ops->x_destroy)
      (*(&xdrs)->x_ops->x_destroy)(&xdrs);
    do {
      retstat = AUTH_BADCRED;
      goto freegc;
    } while (0);
  }
  if ((&xdrs)->x_ops->x_destroy)
    (*(&xdrs)->x_ops->x_destroy)(&xdrs);
  retstat = AUTH_FAILED;
  if (gc->gc_v != 1)
    do {
      retstat = AUTH_BADCRED;
      goto freegc;
    } while (0);
  if (gc->gc_svc != RPCSEC_GSS_SVC_NONE && gc->gc_svc != RPCSEC_GSS_SVC_INTEGRITY && gc->gc_svc != RPCSEC_GSS_SVC_PRIVACY)
    do {
      retstat = AUTH_BADCRED;
      goto freegc;
    } while (0);
  if (gd->established) {
    rqst->rq_clntname = (char *)gd->client_name;
    rqst->rq_svccred = (char *)gd->ctx;
  }
  switch (gc->gc_proc) {
  case RPCSEC_GSS_INIT:
  case RPCSEC_GSS_CONTINUE_INIT:
    if (rqst->rq_proc != ((rpcproc_t)0))
      do {
        retstat = AUTH_FAILED;
        goto freegc;
      } while (0);
  if (!svcauth_gss_acquire_cred(gd))
    do {
      retstat = AUTH_FAILED;
      goto freegc;
    } while (0);
  if (gd->established)
    do {
      retstat = AUTH_FAILED;
      goto freegc;
    } while (0);
  if (!svcauth_gss_accept_sec_context(rqst, &gr))
    do {
      retstat = AUTH_REJECTEDCRED;
      goto freegc;
    } while (0);
  if (!svcauth_gss_nextverf(rqst, __bswap_32(gr.gr_win))) {
    gss_release_buffer(&min_stat, &gr.gr_token);
    do {
      retstat = AUTH_FAILED;
      goto freegc;
    } while (0);
  }
  *no_dispatch = (1);
  call_stat = gssrpc_svc_sendreply(rqst->rq_xprt, (xdrproc_t)gssrpc_xdr_rpc_gss_init_res, (caddr_t)&gr);
  gss_release_buffer(&min_stat, &gr.gr_token);
  gss_release_buffer(&min_stat, &gd->checksum);
  if (!call_stat)
    do {
      retstat = AUTH_FAILED;
      goto freegc;
    } while (0);
  if (gr.gr_major == 0)
    gd->established = (1);
  break;
  case RPCSEC_GSS_DATA:
    auth_stat = svcauth_gss_check_call(rqst, gd, gc, msg, no_dispatch);
  if (auth_stat != AUTH_OK)
    do {
      retstat = auth_stat;
      goto freegc;
    } while (0);
  if (!svcauth_gss_nextverf(rqst, __bswap_32(gc->gc_seq)))
    do {
      retstat = AUTH_FAILED;
      goto freegc;
    } while (0);
  break;
  case RPCSEC_GSS_DESTROY:
    if (rqst->rq_proc != ((rpcproc_t)0))
      do {
        retstat = AUTH_FAILED;
        goto freegc;
      } while (0);
  auth_stat = svcauth_gss_check_call(rqst, gd, gc, msg, no_dispatch);
  if (auth_stat != AUTH_OK)
    do {
      retstat = auth_stat;
      goto freegc;
    } while (0);
  if (!svcauth_gss_nextverf(rqst, __bswap_32(gc->gc_seq)))
    do {
      retstat = AUTH_FAILED;
      goto freegc;
    } while (0);
  *no_dispatch = (1);
  call_stat = gssrpc_svc_sendreply(rqst->rq_xprt, gssrpc_xdr_void, (caddr_t)((void *)0));
  gssrpc_log_debug("sendreply in destroy: %d", call_stat);
  ((*((rqst->rq_xprt->xp_auth)->svc_ah_ops->svc_ah_destroy))(rqst->rq_xprt->xp_auth));
  rqst->rq_xprt->xp_auth = &gssrpc_svc_auth_none;
  break;
  default:
    do {
      retstat = AUTH_REJECTEDCRED;
      goto freegc;
    } while (0);
  break;
  }
  retstat = AUTH_OK;
  freegc:
  xdrs.x_op = XDR_FREE;
  (void)gssrpc_xdr_rpc_gss_cred(&xdrs, gc);
  gssrpc_log_debug("returning %d from svcauth_gss()", retstat);
  return (retstat);
}

c_fn static bool_t svcauth_gss_destroy(SVCAUTH * auth) {
  struct svc_rpc_gss_data * gd;
  OM_uint32 min_stat;
  gssrpc_log_debug("in svcauth_gss_destroy()");
  gd = (*(struct svc_rpc_gss_data * *)&(auth)->svc_ah_private);
  gss_delete_sec_context(&min_stat, &gd->ctx, ((gss_buffer_t)0));
  gss_release_cred(&min_stat, &gd->cred);
  gss_release_buffer(&min_stat, &gd->cname);
  gss_release_buffer(&min_stat, &gd->checksum);
  if (gd->client_name)
    gss_release_name(&min_stat, &gd->client_name);
  free(gd);
  free(auth);
  return ((1));
}

c_fn static bool_t svcauth_gss_wrap(SVCAUTH * auth, XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  struct svc_rpc_gss_data * gd;
  gssrpc_log_debug("in svcauth_gss_wrap()");
  gd = (*(struct svc_rpc_gss_data * *)&(auth)->svc_ah_private);
  if (!gd->established || gd->sec.svc == RPCSEC_GSS_SVC_NONE) {
    return ((*xdr_func)(xdrs, xdr_ptr));
  }
  return (gssrpc_xdr_rpc_gss_data(xdrs, xdr_func, xdr_ptr, gd->ctx, gd->sec.qop, gd->sec.svc, gd->seq));
}

c_fn static bool_t svcauth_gss_unwrap(SVCAUTH * auth, XDR * xdrs, xdrproc_t xdr_func, caddr_t xdr_ptr) {
  struct svc_rpc_gss_data * gd;
  gssrpc_log_debug("in svcauth_gss_unwrap()");
  gd = (*(struct svc_rpc_gss_data * *)&(auth)->svc_ah_private);
  if (!gd->established || gd->sec.svc == RPCSEC_GSS_SVC_NONE) {
    return ((*xdr_func)(xdrs, xdr_ptr));
  }
  return (gssrpc_xdr_rpc_gss_data(xdrs, xdr_func, xdr_ptr, gd->ctx, gd->sec.qop, gd->sec.svc, gd->seq));
}

c_fn char * gssrpc_svcauth_gss_get_principal(SVCAUTH * auth) {
  struct svc_rpc_gss_data * gd;
  char * pname;
  gd = (*(struct svc_rpc_gss_data * *)&(auth)->svc_ah_private);
  if (gd->cname.length == 0 || gd->cname.length >= (18446744073709551615UL))
    return (((void *)0));
  if ((pname = malloc(gd->cname.length + 1)) == ((void *)0))
    return (((void *)0));
  memcpy(pname, gd->cname.value, gd->cname.length);
  pname[gd->cname.length] = '\x00';
  return (pname);
}

c_fn void gssrpc_svcauth_gss_set_log_badauth_func(auth_gssapi_log_badauth_func func, caddr_t data) {
  log_badauth = func;
  log_badauth_data = data;
}

c_fn void gssrpc_svcauth_gss_set_log_badauth2_func(auth_gssapi_log_badauth2_func func, caddr_t data) {
  log_badauth2 = func;
  log_badauth2_data = data;
}

c_fn void gssrpc_svcauth_gss_set_log_badverf_func(auth_gssapi_log_badverf_func func, caddr_t data) {
  log_badverf = func;
  log_badverf_data = data;
}

c_fn void gssrpc_svcauth_gss_set_log_miscerr_func(auth_gssapi_log_miscerr_func func, caddr_t data) {
  log_miscerr = func;
  log_miscerr_data = data;
}

c_tu_end sourceTU

end Krb5.LibRpc.SvcAuthGss
