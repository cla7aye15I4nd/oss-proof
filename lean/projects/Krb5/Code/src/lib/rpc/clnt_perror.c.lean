import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.ClntPerror

open C99

c_tu_begin sourceTU "src/lib/rpc/clnt_perror.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __u_int;

c_typedef unsigned long __u_long;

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern char * strncat(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncat(char * __dest, const char * __src, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_typedef __u_int u_int;

c_typedef __u_long u_long;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef __uint32_t uint32_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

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

c_proto void gssrpc_clnt_pcreateerror(char * arg0);

c_proto char * gssrpc_clnt_spcreateerror(char * arg0);

c_proto void gssrpc_clnt_perrno(enum clnt_stat arg0);

c_proto void gssrpc_clnt_perror(CLIENT * arg0, char * arg1);

c_proto char * gssrpc_clnt_sperror(CLIENT * arg0, char * arg1);

c_struct gssrpc_rpc_createrr {
  enum clnt_stat cf_stat;
  struct rpc_err cf_error;
};

c_global extern struct gssrpc_rpc_createrr gssrpc_rpc_createrr;

c_proto char * gssrpc_clnt_sperrno(enum clnt_stat num);

c_proto static char * auth_errmsg(enum auth_stat arg0);

c_global static char * buf;

c_fn static char * get_buf(void) {
  if (buf == ((void *)0))
    buf = (char *)malloc(8192);
  return (buf);
}

c_fn char * gssrpc_clnt_sperror(CLIENT * rpch, char * s) {
  struct rpc_err e;
  char * err;
  char * bufstart = get_buf();
  char * str = bufstart;
  char * strstart = str;
  char * strend;
  if (str == 0)
    return (0);
  strend = str + 8192;
  ((*(rpch)->cl_ops->cl_geterr)(rpch, &e));
  strncpy(str, s, 8192 - 1);
  str[8192 - 1] = 0;
  strncat(str, ": ", 8192 - 1 - strlen(bufstart));
  str += strlen(str);
  strncat(str, gssrpc_clnt_sperrno(e.re_status), 8192 - 1 - strlen(bufstart));
  strstart[8192 - 1] = '\x00';
  str += strlen(str);
  switch (e.re_status) {
  case RPC_SUCCESS:
  case RPC_CANTENCODEARGS:
  case RPC_CANTDECODERES:
  case RPC_TIMEDOUT:
  case RPC_PROGUNAVAIL:
  case RPC_PROCUNAVAIL:
  case RPC_CANTDECODEARGS:
  case RPC_SYSTEMERROR:
  case RPC_UNKNOWNHOST:
  case RPC_UNKNOWNPROTO:
  case RPC_PMAPFAILURE:
  case RPC_PROGNOTREGISTERED:
  case RPC_FAILED:
    break;
  case RPC_CANTSEND:
  case RPC_CANTRECV:
    if (str - bufstart + 10 + strlen(strerror(e.ru.RE_errno)) < 8192)
      (void)snprintf(str, strend - str, "; errno = %s", strerror(e.ru.RE_errno));
  str += strlen(str);
  break;
  case RPC_VERSMISMATCH:
    if (str - bufstart + 33 + 22 < 8192)
      (void)snprintf(str, strend - str, "; low version = %lu, high version = %lu", (u_long)e.ru.RE_vers.low, (u_long)e.ru.RE_vers.high);
  str += strlen(str);
  break;
  case RPC_AUTHERROR:
    err = auth_errmsg(e.ru.RE_why);
  if (str - bufstart + 8 < 8192)
    (void)snprintf(str, strend - str, "; why = ");
  str += strlen(str);
  if (err != ((void *)0)) {
    if (str - bufstart + strlen(err) < 8192)
      (void)snprintf(str, strend - str, "%s", err);
  } else {
    if (str - bufstart + 33 + 11 < 8192)
      (void)snprintf(str, strend - str, "(unknown authentication error - %d)", (int)e.ru.RE_why);
  }
  str += strlen(str);
  break;
  case RPC_PROGVERSMISMATCH:
    if (str - bufstart + 33 + 22 < 8192)
      (void)snprintf(str, strend - str, "; low version = %lu, high version = %lu", (u_long)e.ru.RE_vers.low, (u_long)e.ru.RE_vers.high);
  str += strlen(str);
  break;
  default:
    if (str - bufstart + 14 + 22 < 8192)
      (void)snprintf(str, strend - str, "; s1 = %lu, s2 = %lu", (u_long)e.ru.RE_lb.s1, (u_long)e.ru.RE_lb.s2);
  str += strlen(str);
  break;
  }
  if (str - bufstart + 1 < 8192)
    (void)snprintf(str, strend - str, "\x0a");
  return (strstart);
}

c_fn void gssrpc_clnt_perror(CLIENT * rpch, char * s) {
  (void)fprintf(stderr, "%s", gssrpc_clnt_sperror(rpch, s));
}

c_struct rpc_errtab {
  enum clnt_stat status;
  char * message;
};

c_global static struct rpc_errtab rpc_errlist[18] = {
  { RPC_SUCCESS, "RPC: Success" }, { RPC_CANTENCODEARGS, "RPC: Can't encode arguments" }, { RPC_CANTDECODERES, "RPC: Can't decode result" }, { RPC_CANTSEND, "RPC: Unable to send" }, { RPC_CANTRECV, "RPC: Unable to receive" }, { RPC_TIMEDOUT, "RPC: Timed out" }, { RPC_VERSMISMATCH, "RPC: Incompatible versions of RPC" }, { RPC_AUTHERROR, "RPC: Authentication error" },
  { RPC_PROGUNAVAIL, "RPC: Program unavailable" }, { RPC_PROGVERSMISMATCH, "RPC: Program/version mismatch" }, { RPC_PROCUNAVAIL, "RPC: Procedure unavailable" }, { RPC_CANTDECODEARGS, "RPC: Server can't decode arguments" }, { RPC_SYSTEMERROR, "RPC: Remote system error" }, { RPC_UNKNOWNHOST, "RPC: Unknown host" }, { RPC_UNKNOWNPROTO, "RPC: Unknown protocol" }, { RPC_PMAPFAILURE, "RPC: Port mapper failure" },
  { RPC_PROGNOTREGISTERED, "RPC: Program not registered" }, { RPC_FAILED, "RPC: Failed (unspecified error)" }
};

c_fn char * gssrpc_clnt_sperrno(enum clnt_stat stat) {
  unsigned int i;
  for (i = 0; i < (sizeof((rpc_errlist))) / (sizeof(struct rpc_errtab)); i++) {
    if (rpc_errlist[i].status == stat) {
      return (rpc_errlist[i].message);
    }
  }
  return ("RPC: (unknown error code)");
}

c_fn void gssrpc_clnt_perrno(enum clnt_stat num) {
  (void)fprintf(stderr, "%s", gssrpc_clnt_sperrno(num));
}

c_fn char * gssrpc_clnt_spcreateerror(char * s) {
  char * str = get_buf();
  char * strend;
  if (str == 0)
    return (0);
  strend = str + 8192;
  (void)snprintf(str, strend - str, "%s: ", s);
  str[8192 - 1] = '\x00';
  (void)strncat(str, gssrpc_clnt_sperrno(gssrpc_rpc_createrr.cf_stat), 8192 - 1);
  switch (gssrpc_rpc_createrr.cf_stat) {
  case RPC_PMAPFAILURE:
    (void)strncat(str, " - ", 8192 - 1 - strlen(str));
  (void)strncat(str, gssrpc_clnt_sperrno(gssrpc_rpc_createrr.cf_error.re_status), 8192 - 1 - strlen(str));
  break;
  case RPC_SYSTEMERROR:
    (void)strncat(str, " - ", 8192 - 1 - strlen(str));
  {
    const char * m = strerror(gssrpc_rpc_createrr.cf_error.ru.RE_errno);
    if (m)
      (void)strncat(str, m, 8192 - 1 - strlen(str));
    else
      (void)snprintf(&str[strlen(str)], 8192 - strlen(str), "Error %d", gssrpc_rpc_createrr.cf_error.ru.RE_errno);
  }
  break;
  case RPC_CANTSEND:
  case RPC_CANTDECODERES:
  case RPC_CANTENCODEARGS:
  case RPC_SUCCESS:
  case RPC_UNKNOWNPROTO:
  case RPC_PROGNOTREGISTERED:
  case RPC_FAILED:
  case RPC_UNKNOWNHOST:
  case RPC_CANTDECODEARGS:
  case RPC_PROCUNAVAIL:
  case RPC_PROGVERSMISMATCH:
  case RPC_PROGUNAVAIL:
  case RPC_AUTHERROR:
  case RPC_VERSMISMATCH:
  case RPC_TIMEDOUT:
  case RPC_CANTRECV:
  default:
    break;
  }
  (void)strncat(str, "\x0a", 8192 - 1 - strlen(str));
  return (str);
}

c_fn void gssrpc_clnt_pcreateerror(char * s) {
  (void)fprintf(stderr, "%s", gssrpc_clnt_spcreateerror(s));
}

c_struct auth_errtab {
  enum auth_stat status;
  char * message;
};

c_global static struct auth_errtab auth_errlist[8] = { { AUTH_OK, "Authentication OK" }, { AUTH_BADCRED, "Invalid client credential" }, { AUTH_REJECTEDCRED, "Server rejected credential" }, { AUTH_BADVERF, "Invalid client verifier" }, { AUTH_REJECTEDVERF, "Server rejected verifier" }, { AUTH_TOOWEAK, "Client credential too weak" }, { AUTH_INVALIDRESP, "Invalid server verifier" }, { AUTH_FAILED, "Failed (unspecified error)" } };

c_fn static char * auth_errmsg(enum auth_stat stat) {
  unsigned int i;
  for (i = 0; i < (sizeof((auth_errlist))) / (sizeof(struct auth_errtab)); i++) {
    if (auth_errlist[i].status == stat) {
      return (auth_errlist[i].message);
    }
  }
  return (((void *)0));
}

c_tu_end sourceTU

end Krb5.LibRpc.ClntPerror
