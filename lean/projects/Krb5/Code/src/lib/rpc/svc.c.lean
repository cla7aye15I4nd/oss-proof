import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.Svc

open C99

c_tu_begin sourceTU "src/lib/rpc/svc.c"


c_typedef unsigned short __u_short;

c_typedef unsigned int __u_int;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_short u_short;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_typedef long __fd_mask;

c_typedef struct {
  __fd_mask fds_bits[16];
} fd_set;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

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

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef uint32_t rpcprog_t;

c_typedef uint32_t rpcvers_t;

c_typedef uint32_t rpcprot_t;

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

c_global extern struct svc_auth_ops gssrpc_svc_auth_gss_ops;

c_proto extern enum auth_stat gssrpc__authenticate(struct svc_req * rqst, struct rpc_msg * msg, bool_t * no_dispatch);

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

c_proto extern bool_t gssrpc_svc_register(SVCXPRT * arg0, rpcprog_t arg1, rpcvers_t arg2, void (*arg3)(struct svc_req *, SVCXPRT *), int arg4);

c_proto extern void gssrpc_svc_unregister(rpcprog_t arg0, rpcvers_t arg1);

c_proto extern void gssrpc_xprt_register(SVCXPRT * arg0);

c_proto extern void gssrpc_xprt_unregister(SVCXPRT * arg0);

c_proto extern bool_t gssrpc_svc_sendreply(SVCXPRT * arg0, xdrproc_t arg1, caddr_t arg2);

c_proto extern void gssrpc_svcerr_decode(SVCXPRT * arg0);

c_proto extern void gssrpc_svcerr_weakauth(SVCXPRT * arg0);

c_proto extern void gssrpc_svcerr_noproc(SVCXPRT * arg0);

c_proto extern void gssrpc_svcerr_progvers(SVCXPRT * arg0, rpcvers_t arg1, rpcvers_t arg2);

c_proto extern void gssrpc_svcerr_auth(SVCXPRT * arg0, enum auth_stat arg1);

c_proto extern void gssrpc_svcerr_noprog(SVCXPRT * arg0);

c_proto extern void gssrpc_svcerr_systemerr(SVCXPRT * arg0);

c_global extern int gssrpc_svc_maxfd;

c_global extern fd_set gssrpc_svc_fdset;

c_global extern int gssrpc_svc_maxfd;

c_proto extern void gssrpc_svc_getreq(int arg0);

c_proto extern void gssrpc_svc_getreqset(fd_set * arg0);

c_proto extern bool_t gssrpc_pmap_set(rpcprog_t arg0, rpcvers_t arg1, rpcprot_t arg2, u_int arg3);

c_proto extern bool_t gssrpc_pmap_unset(rpcprog_t arg0, rpcvers_t arg1);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_global static SVCXPRT * * xports;

c_global extern int gssrpc_svc_fdset_init;

c_struct svc_callout {
  struct svc_callout * sc_next;
  rpcprog_t sc_prog;
  rpcprog_t sc_vers;
  void (*sc_dispatch)(struct svc_req *, SVCXPRT *);
};

c_global static struct svc_callout * svc_head;

c_proto static struct svc_callout * svc_find(rpcprog_t arg0, rpcvers_t arg1, struct svc_callout * * arg2);

c_proto static void svc_do_xprt(SVCXPRT * xprt);

c_fn void gssrpc_xprt_register(SVCXPRT * xprt) {
  int sock = xprt->xp_sock;
  if (gssrpc_svc_fdset_init == 0) {
    do {
      unsigned int __i;
      fd_set * __arr = (&gssrpc_svc_fdset);
      for (__i = 0; __i < (sizeof(fd_set)) / (sizeof(__fd_mask)); ++__i)
        ((__arr)->fds_bits)[__i] = 0;
    } while (0);
    gssrpc_svc_fdset_init++;
  }
  if (xports == ((void *)0)) {
    xports = (SVCXPRT * *)malloc(1024 * (sizeof(SVCXPRT *)));
    memset(xports, 0, 1024 * (sizeof(SVCXPRT *)));
  }
  if (sock < 1024) {
    xports[sock] = xprt;
    ((void)(((&gssrpc_svc_fdset)->fds_bits)[((sock) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((sock) % (8 * (int)(sizeof(__fd_mask))))))));
    if (sock > gssrpc_svc_maxfd)
      gssrpc_svc_maxfd = sock;
  }
}

c_fn void gssrpc_xprt_unregister(SVCXPRT * xprt) {
  int sock = xprt->xp_sock;
  if ((sock < 1024) && (xports[sock] == xprt)) {
    xports[sock] = (SVCXPRT *)0;
    ((void)(((&gssrpc_svc_fdset)->fds_bits)[((sock) / (8 * (int)(sizeof(__fd_mask))))] &= ~((__fd_mask)(1UL << ((sock) % (8 * (int)(sizeof(__fd_mask))))))));
  }
  if (gssrpc_svc_maxfd <= sock) {
    while ((gssrpc_svc_maxfd > 0) && xports[gssrpc_svc_maxfd] == 0)
      gssrpc_svc_maxfd.-;
  }
}

c_fn bool_t gssrpc_svc_register(SVCXPRT * xprt, rpcprog_t prog, rpcvers_t vers, void (*dispatch)(struct svc_req *, SVCXPRT *), int protocol) {
  struct svc_callout * prev;
  struct svc_callout * s;
  if ((s = svc_find(prog, vers, &prev)) != ((struct svc_callout *)0)) {
    if (s->sc_dispatch == dispatch)
      goto pmap_it;
    return ((0));
  }
  s = (struct svc_callout *)malloc((sizeof(struct svc_callout)));
  if (s == (struct svc_callout *)0) {
    return ((0));
  }
  s->sc_prog = prog;
  s->sc_vers = vers;
  s->sc_dispatch = dispatch;
  s->sc_next = svc_head;
  svc_head = s;
  pmap_it:
  if (protocol) {
    return (gssrpc_pmap_set(prog, vers, protocol, xprt->xp_port));
  }
  return ((1));
}

c_fn void gssrpc_svc_unregister(rpcprog_t prog, rpcvers_t vers) {
  struct svc_callout * prev;
  struct svc_callout * s;
  if ((s = svc_find(prog, vers, &prev)) == ((struct svc_callout *)0))
    return;
  if (prev == ((struct svc_callout *)0)) {
    svc_head = s->sc_next;
  } else {
    prev->sc_next = s->sc_next;
  }
  s->sc_next = ((struct svc_callout *)0);
  free((char *)s);
  (void)gssrpc_pmap_unset(prog, vers);
}

c_fn static struct svc_callout * svc_find(rpcprog_t prog, rpcvers_t vers, struct svc_callout * * prev) {
  struct svc_callout * s;
  struct svc_callout * p;
  p = ((struct svc_callout *)0);
  for (s = svc_head; s != ((struct svc_callout *)0); s = s->sc_next) {
    if ((s->sc_prog == prog) && (s->sc_vers == vers))
      goto done;
    p = s;
  }
  done:
  *prev = p;
  return (s);
}

c_fn bool_t gssrpc_svc_sendreply(SVCXPRT * xprt, xdrproc_t xdr_results, caddr_t xdr_location) {
  struct rpc_msg rply;
  rply.rm_direction = REPLY;
  rply.ru.RM_rmb.rp_stat = MSG_ACCEPTED;
  rply.ru.RM_rmb.ru.RP_ar.ar_verf = xprt->xp_verf;
  rply.ru.RM_rmb.ru.RP_ar.ar_stat = SUCCESS;
  rply.ru.RM_rmb.ru.RP_ar.ru.AR_results.where = xdr_location;
  rply.ru.RM_rmb.ru.RP_ar.ru.AR_results.proc = xdr_results;
  return ((*(xprt)->xp_ops->xp_reply)((xprt), (&rply)));
}

c_fn void gssrpc_svcerr_noproc(SVCXPRT * xprt) {
  struct rpc_msg rply;
  rply.rm_direction = REPLY;
  rply.ru.RM_rmb.rp_stat = MSG_ACCEPTED;
  rply.ru.RM_rmb.ru.RP_ar.ar_verf = xprt->xp_verf;
  rply.ru.RM_rmb.ru.RP_ar.ar_stat = PROC_UNAVAIL;
  (*(xprt)->xp_ops->xp_reply)((xprt), (&rply));
}

c_fn void gssrpc_svcerr_decode(SVCXPRT * xprt) {
  struct rpc_msg rply;
  rply.rm_direction = REPLY;
  rply.ru.RM_rmb.rp_stat = MSG_ACCEPTED;
  rply.ru.RM_rmb.ru.RP_ar.ar_verf = xprt->xp_verf;
  rply.ru.RM_rmb.ru.RP_ar.ar_stat = GARBAGE_ARGS;
  (*(xprt)->xp_ops->xp_reply)((xprt), (&rply));
}

c_fn void gssrpc_svcerr_systemerr(SVCXPRT * xprt) {
  struct rpc_msg rply;
  rply.rm_direction = REPLY;
  rply.ru.RM_rmb.rp_stat = MSG_ACCEPTED;
  rply.ru.RM_rmb.ru.RP_ar.ar_verf = xprt->xp_verf;
  rply.ru.RM_rmb.ru.RP_ar.ar_stat = SYSTEM_ERR;
  (*(xprt)->xp_ops->xp_reply)((xprt), (&rply));
}

c_fn void gssrpc_svcerr_auth(SVCXPRT * xprt, enum auth_stat why) {
  struct rpc_msg rply;
  rply.rm_direction = REPLY;
  rply.ru.RM_rmb.rp_stat = MSG_DENIED;
  rply.ru.RM_rmb.ru.RP_dr.rj_stat = AUTH_ERROR;
  rply.ru.RM_rmb.ru.RP_dr.ru.RJ_why = why;
  (*(xprt)->xp_ops->xp_reply)((xprt), (&rply));
}

c_fn void gssrpc_svcerr_weakauth(SVCXPRT * xprt) {
  gssrpc_svcerr_auth(xprt, AUTH_TOOWEAK);
}

c_fn void gssrpc_svcerr_noprog(SVCXPRT * xprt) {
  struct rpc_msg rply;
  rply.rm_direction = REPLY;
  rply.ru.RM_rmb.rp_stat = MSG_ACCEPTED;
  rply.ru.RM_rmb.ru.RP_ar.ar_verf = xprt->xp_verf;
  rply.ru.RM_rmb.ru.RP_ar.ar_stat = PROG_UNAVAIL;
  (*(xprt)->xp_ops->xp_reply)((xprt), (&rply));
}

c_fn void gssrpc_svcerr_progvers(SVCXPRT * xprt, rpcvers_t low_vers, rpcvers_t high_vers) {
  struct rpc_msg rply;
  rply.rm_direction = REPLY;
  rply.ru.RM_rmb.rp_stat = MSG_ACCEPTED;
  rply.ru.RM_rmb.ru.RP_ar.ar_verf = xprt->xp_verf;
  rply.ru.RM_rmb.ru.RP_ar.ar_stat = PROG_MISMATCH;
  rply.ru.RM_rmb.ru.RP_ar.ru.AR_versions.low = low_vers;
  rply.ru.RM_rmb.ru.RP_ar.ru.AR_versions.high = high_vers;
  (*(xprt)->xp_ops->xp_reply)((xprt), (&rply));
}

c_fn void gssrpc_svc_getreq(int rdfds) {
  fd_set readfds;
  int i;
  int mask;
  do {
    unsigned int __i;
    fd_set * __arr = (&readfds);
    for (__i = 0; __i < (sizeof(fd_set)) / (sizeof(__fd_mask)); ++__i)
      ((__arr)->fds_bits)[__i] = 0;
  } while (0);
  for (i = 0, mask = 1; rdfds; i++, mask <<= 1) {
    if (rdfds & mask)
      ((void)(((&readfds)->fds_bits)[((i) / (8 * (int)(sizeof(__fd_mask))))] |= ((__fd_mask)(1UL << ((i) % (8 * (int)(sizeof(__fd_mask))))))));
    rdfds &= ~mask;
  }
  gssrpc_svc_getreqset(&readfds);
}

c_fn void gssrpc_svc_getreqset(fd_set * readfds) {
  SVCXPRT * xprt;
  int sock;
  for (sock = 0; sock <= gssrpc_svc_maxfd; sock++) {
    if (!((((readfds)->fds_bits)[((sock) / (8 * (int)(sizeof(__fd_mask))))] & ((__fd_mask)(1UL << ((sock) % (8 * (int)(sizeof(__fd_mask))))))) != 0))
      continue;
    xprt = xports[sock];
    svc_do_xprt(xprt);
  }
}

c_global extern struct svc_auth_ops gssrpc_svc_auth_gss_ops;

c_fn static void svc_do_xprt(SVCXPRT * xprt) {
  caddr_t rawcred;
  caddr_t rawverf;
  caddr_t cookedcred;
  struct rpc_msg msg;
  struct svc_req r;
  bool_t no_dispatch;
  int prog_found;
  rpcvers_t low_vers;
  rpcvers_t high_vers;
  enum xprt_stat stat;
  rawcred = malloc(400);
  rawverf = malloc(400);
  cookedcred = malloc(1024);
  if (rawcred == ((void *)0) || rawverf == ((void *)0) || cookedcred == ((void *)0))
    return;
  msg.ru.RM_cmb.cb_cred.oa_base = rawcred;
  msg.ru.RM_cmb.cb_verf.oa_base = rawverf;
  r.rq_clntcred = cookedcred;
  do {
    struct svc_callout * s;
    enum auth_stat why;
    if (!(*(xprt)->xp_ops->xp_recv)((xprt), (&msg)))
      goto call_done;
    r.rq_xprt = xprt;
    r.rq_prog = msg.ru.RM_cmb.cb_prog;
    r.rq_vers = msg.ru.RM_cmb.cb_vers;
    r.rq_proc = msg.ru.RM_cmb.cb_proc;
    r.rq_cred = msg.ru.RM_cmb.cb_cred;
    no_dispatch = (0);
    why = gssrpc__authenticate(&r, &msg, &no_dispatch);
    if (why != AUTH_OK) {
      gssrpc_svcerr_auth(xprt, why);
      goto call_done;
    } else
      if (no_dispatch) {
        goto call_done;
      }
    prog_found = (0);
    low_vers = (rpcvers_t)-1L;
    high_vers = 0;
    for (s = svc_head; s != ((struct svc_callout *)0); s = s->sc_next) {
      if (s->sc_prog == r.rq_prog) {
        if (s->sc_vers == r.rq_vers) {
          (*s->sc_dispatch)(&r, xprt);
          goto call_done;
        }
        prog_found = (1);
        if (s->sc_vers < low_vers)
          low_vers = s->sc_vers;
        if (s->sc_vers > high_vers)
          high_vers = s->sc_vers;
      }
    }
    if (prog_found)
      gssrpc_svcerr_progvers(xprt, low_vers, high_vers);
    else
      gssrpc_svcerr_noprog(xprt);
    call_done:
    if ((stat = (*(xprt)->xp_ops->xp_stat)(xprt)) == XPRT_DIED) {
      (*(xprt)->xp_ops->xp_destroy)(xprt);
      break;
    } else
      if ((xprt->xp_auth != ((void *)0)) && (xprt->xp_auth->svc_ah_ops != &gssrpc_svc_auth_gss_ops)) {
        xprt->xp_auth = ((void *)0);
      }
  } while (stat == XPRT_MOREREQS);
  free(rawcred);
  free(rawverf);
  free(cookedcred);
}

c_tu_end sourceTU

end Krb5.LibRpc.Svc
