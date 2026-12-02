import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.AuthUnix

open C99

c_tu_begin sourceTU "src/lib/rpc/auth_unix.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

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

c_pp "extern void perror(const char *) __attribute__((cold));"
c_proto extern void perror(const char * __s);

c_typedef __gid_t gid_t;

c_pp "extern __uid_t geteuid(void) __attribute__((nothrow));"
c_proto extern __uid_t geteuid(void);

c_pp "extern __gid_t getegid(void) __attribute__((nothrow));"
c_proto extern __gid_t getegid(void);

c_pp "extern int getgroups(int, __gid_t *) __attribute__((nothrow));"
c_proto extern int getgroups(int __size, __gid_t * __list);

c_pp "extern int gethostname(char *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gethostname(char * __name, size_t __len);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_struct timezone {
  int tz_minuteswest;
  int tz_dsttime;
};

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

c_typedef __uint32_t uint32_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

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

c_proto extern void gssrpc_xdrmem_create(XDR * arg0, caddr_t arg1, u_int arg2, enum xdr_op arg3);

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

c_proto extern AUTH * gssrpc_authunix_create(char * machname, int uid, int gid, int len, int * aup_gids);

c_proto extern AUTH * gssrpc_authunix_create_default(void);

c_proto extern bool_t gssrpc_xdr_opaque_auth(XDR * arg0, struct opaque_auth * arg1);

c_struct authunix_parms {
  uint32_t aup_time;
  char * aup_machname;
  int aup_uid;
  int aup_gid;
  u_int aup_len;
  int * aup_gids;
};

c_proto extern bool_t gssrpc_xdr_authunix_parms(XDR * arg0, struct authunix_parms * arg1);

c_proto static void authunix_nextverf(AUTH * arg0);

c_proto static bool_t authunix_marshal(AUTH * arg0, XDR * arg1);

c_proto static bool_t authunix_validate(AUTH * arg0, struct opaque_auth * arg1);

c_proto static bool_t authunix_refresh(AUTH * arg0, struct rpc_msg * arg1);

c_proto static void authunix_destroy(AUTH * arg0);

c_proto static bool_t authunix_wrap(AUTH * arg0, XDR * arg1, xdrproc_t arg2, caddr_t arg3);

c_global static struct auth_ops auth_unix_ops = { authunix_nextverf, authunix_marshal, authunix_validate, authunix_refresh, authunix_destroy, authunix_wrap, authunix_wrap };

c_struct audata {
  struct opaque_auth au_origcred;
  struct opaque_auth au_shcred;
  uint32_t au_shfaults;
  char au_marshed[400];
  u_int au_mpos;
};

c_proto static void marshal_new_auth(AUTH * arg0);

c_fn AUTH * gssrpc_authunix_create(char * machname, int uid, int gid, int len, int * aup_gids) {
  struct authunix_parms aup;
  char mymem[400];
  struct timeval now;
  XDR xdrs;
  AUTH * auth;
  struct audata * au;
  auth = (AUTH *)malloc((sizeof((*auth))));
  if (auth == ((void *)0)) {
    (void)fprintf(stderr, "authunix_create: out of memory\x0a");
    return (((void *)0));
  }
  au = (struct audata *)malloc((sizeof((*au))));
  if (au == ((void *)0)) {
    (void)fprintf(stderr, "authunix_create: out of memory\x0a");
    return (((void *)0));
  }
  auth->ah_ops = &auth_unix_ops;
  auth->ah_private = (caddr_t)au;
  auth->ah_verf = au->au_shcred = gssrpc__null_auth;
  au->au_shfaults = 0;
  (void)gettimeofday(&now, (struct timezone *)0);
  aup.aup_time = now.tv_sec;
  aup.aup_machname = machname;
  aup.aup_uid = uid;
  aup.aup_gid = gid;
  aup.aup_len = (u_int)len;
  aup.aup_gids = aup_gids;
  gssrpc_xdrmem_create(&xdrs, mymem, 400, XDR_ENCODE);
  if (!gssrpc_xdr_authunix_parms(&xdrs, &aup))
    abort();
  au->au_origcred.oa_length = len = (*(&xdrs)->x_ops->x_getpostn)(&xdrs);
  au->au_origcred.oa_flavor = 1;
  if ((au->au_origcred.oa_base = malloc((u_int)len)) == ((void *)0)) {
    (void)fprintf(stderr, "authunix_create: out of memory\x0a");
    return (((void *)0));
  }
  memmove(au->au_origcred.oa_base, mymem, (u_int)len);
  auth->ah_cred = au->au_origcred;
  marshal_new_auth(auth);
  return (auth);
}

c_fn AUTH * gssrpc_authunix_create_default(void) {
  int len;
  char machname[256];
  int uid;
  int gid;
  gid_t gids[16];
  int igids[16];
  int i;
  if (gethostname(machname, 255) == -1)
    abort();
  machname[255] = 0;
  uid = geteuid();
  gid = getegid();
  if ((len = getgroups(16, gids)) < 0)
    abort();
  for (i = 0; i < 16; i++) {
    igids[i] = gids[i];
  }
  return (gssrpc_authunix_create(machname, uid, gid, len, igids));
}

c_fn static void authunix_nextverf(AUTH * auth) {
}

c_fn static bool_t authunix_marshal(AUTH * auth, XDR * xdrs) {
  struct audata * au = ((struct audata *)auth->ah_private);
  return ((*(xdrs)->x_ops->x_putbytes)(xdrs, au->au_marshed, au->au_mpos));
}

c_fn static bool_t authunix_validate(AUTH * auth, struct opaque_auth * verf) {
  struct audata * au;
  XDR xdrs;
  if (verf->oa_flavor == 2) {
    au = ((struct audata *)auth->ah_private);
    gssrpc_xdrmem_create(&xdrs, verf->oa_base, verf->oa_length, XDR_DECODE);
    if (au->au_shcred.oa_base != ((void *)0)) {
      free(au->au_shcred.oa_base);
      au->au_shcred.oa_base = ((void *)0);
    }
    if (gssrpc_xdr_opaque_auth(&xdrs, &au->au_shcred)) {
      auth->ah_cred = au->au_shcred;
    } else {
      xdrs.x_op = XDR_FREE;
      (void)gssrpc_xdr_opaque_auth(&xdrs, &au->au_shcred);
      au->au_shcred.oa_base = ((void *)0);
      auth->ah_cred = au->au_origcred;
    }
    marshal_new_auth(auth);
  }
  return ((1));
}

c_fn static bool_t authunix_refresh(AUTH * auth, struct rpc_msg * msg) {
  struct audata * au = ((struct audata *)auth->ah_private);
  struct authunix_parms aup;
  struct timeval now;
  XDR xdrs;
  int stat;
  if (auth->ah_cred.oa_base == au->au_origcred.oa_base) {
    return ((0));
  }
  au->au_shfaults++;
  aup.aup_machname = ((void *)0);
  aup.aup_gids = (int *)((void *)0);
  gssrpc_xdrmem_create(&xdrs, au->au_origcred.oa_base, au->au_origcred.oa_length, XDR_DECODE);
  stat = gssrpc_xdr_authunix_parms(&xdrs, &aup);
  if (!stat)
    goto done;
  (void)gettimeofday(&now, (struct timezone *)0);
  aup.aup_time = now.tv_sec;
  xdrs.x_op = XDR_ENCODE;
  (*(&xdrs)->x_ops->x_setpostn)(&xdrs, 0);
  stat = gssrpc_xdr_authunix_parms(&xdrs, &aup);
  if (!stat)
    goto done;
  auth->ah_cred = au->au_origcred;
  marshal_new_auth(auth);
  done:
  xdrs.x_op = XDR_FREE;
  (void)gssrpc_xdr_authunix_parms(&xdrs, &aup);
  if ((&xdrs)->x_ops->x_destroy)
    (*(&xdrs)->x_ops->x_destroy)(&xdrs);
  return (stat);
}

c_fn static void authunix_destroy(AUTH * auth) {
  struct audata * au = ((struct audata *)auth->ah_private);
  free(au->au_origcred.oa_base);
  if (au->au_shcred.oa_base != ((void *)0))
    free(au->au_shcred.oa_base);
  free(auth->ah_private);
  if (auth->ah_verf.oa_base != ((void *)0))
    free(auth->ah_verf.oa_base);
  free((caddr_t)auth);
}

c_fn static void marshal_new_auth(AUTH * auth) {
  XDR xdr_stream;
  XDR * xdrs = &xdr_stream;
  struct audata * au = ((struct audata *)auth->ah_private);
  gssrpc_xdrmem_create(xdrs, au->au_marshed, 400, XDR_ENCODE);
  if ((!gssrpc_xdr_opaque_auth(xdrs, &(auth->ah_cred))) || (!gssrpc_xdr_opaque_auth(xdrs, &(auth->ah_verf)))) {
    perror("auth_none.c - Fatal marshalling problem");
  } else {
    au->au_mpos = (*(xdrs)->x_ops->x_getpostn)(xdrs);
  }
  if ((xdrs)->x_ops->x_destroy)
    (*(xdrs)->x_ops->x_destroy)(xdrs);
}

c_fn static bool_t authunix_wrap(AUTH * auth, XDR * xdrs, xdrproc_t xfunc, caddr_t xwhere) {
  return ((*xfunc)(xdrs, xwhere));
}

c_tu_end sourceTU

end Krb5.LibRpc.AuthUnix
