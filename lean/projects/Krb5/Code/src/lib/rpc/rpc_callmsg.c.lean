import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.RpcCallmsg

open C99

c_tu_begin sourceTU "src/lib/rpc/rpc_callmsg.c"


c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_typedef __uint32_t uint32_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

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

c_proto extern bool_t gssrpc_xdr_u_int(XDR * arg0, u_int * arg1);

c_proto extern bool_t gssrpc_xdr_enum(XDR * arg0, enum_t * arg1);

c_proto extern bool_t gssrpc_xdr_opaque(XDR * arg0, caddr_t arg1, u_int arg2);

c_proto extern bool_t gssrpc_xdr_u_int32(XDR * arg0, uint32_t * arg1);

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

c_proto extern bool_t gssrpc_xdr_opaque_auth(XDR * arg0, struct opaque_auth * arg1);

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

c_proto extern bool_t gssrpc_xdr_callmsg(XDR * arg0, struct rpc_msg * arg1);

c_fn bool_t gssrpc_xdr_callmsg(XDR * xdrs, struct rpc_msg * cmsg) {
  rpc_inline_t * buf;
  struct opaque_auth * oa;
  if (xdrs->x_op == XDR_ENCODE) {
    if (cmsg->ru.RM_cmb.cb_cred.oa_length > 400) {
      return ((0));
    }
    if (cmsg->ru.RM_cmb.cb_verf.oa_length > 400) {
      return ((0));
    }
    buf = (rpc_inline_t *)(*(xdrs)->x_ops->x_inline)(xdrs, (int)(8 * (4) + ((((cmsg->ru.RM_cmb.cb_cred.oa_length) + (4) - 1) / (4)) * (4)) + 2 * (4) + ((((cmsg->ru.RM_cmb.cb_verf.oa_length) + (4) - 1) / (4)) * (4))));
    if (buf != ((void *)0)) {
      (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(cmsg->rm_xid)))));
      (*(((buf)))++ = (int32_t)__bswap_32((((uint32_t)(((int32_t)(cmsg->rm_direction)))))));
      if (cmsg->rm_direction != CALL) {
        return ((0));
      }
      (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(cmsg->ru.RM_cmb.cb_rpcvers)))));
      if (cmsg->ru.RM_cmb.cb_rpcvers != ((uint32_t)2)) {
        return ((0));
      }
      (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(cmsg->ru.RM_cmb.cb_prog)))));
      (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(cmsg->ru.RM_cmb.cb_vers)))));
      (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(cmsg->ru.RM_cmb.cb_proc)))));
      oa = &cmsg->ru.RM_cmb.cb_cred;
      (*(((buf)))++ = (int32_t)__bswap_32((((uint32_t)(((int32_t)(oa->oa_flavor)))))));
      (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(oa->oa_length)))));
      if (oa->oa_length) {
        memmove((caddr_t)buf, oa->oa_base, oa->oa_length);
        buf += ((((oa->oa_length) + (4) - 1) / (4)) * (4)) / (4);
      }
      oa = &cmsg->ru.RM_cmb.cb_verf;
      (*(((buf)))++ = (int32_t)__bswap_32((((uint32_t)(((int32_t)(oa->oa_flavor)))))));
      (*((buf))++ = (int32_t)__bswap_32((((uint32_t)(oa->oa_length)))));
      if (oa->oa_length) {
        memmove((caddr_t)buf, oa->oa_base, oa->oa_length);
      }
      return ((1));
    }
  }
  if (xdrs->x_op == XDR_DECODE) {
    buf = (rpc_inline_t *)(*(xdrs)->x_ops->x_inline)(xdrs, 8 * (4));
    if (buf != ((void *)0)) {
      bool_t cred_alloc = (0);
      bool_t verf_alloc = (0);
      cmsg->rm_xid = ((long)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
      cmsg->rm_direction = ((enum msg_type)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
      if (cmsg->rm_direction != CALL) {
        return ((0));
      }
      cmsg->ru.RM_cmb.cb_rpcvers = ((long)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
      if (cmsg->ru.RM_cmb.cb_rpcvers != ((uint32_t)2)) {
        return ((0));
      }
      cmsg->ru.RM_cmb.cb_prog = ((long)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
      cmsg->ru.RM_cmb.cb_vers = ((long)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
      cmsg->ru.RM_cmb.cb_proc = ((long)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
      oa = &cmsg->ru.RM_cmb.cb_cred;
      oa->oa_flavor = ((enum_t)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
      oa->oa_length = ((long)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
      if (oa->oa_length) {
        if (oa->oa_length > 400) {
          return ((0));
        }
        if (oa->oa_base == ((void *)0)) {
          oa->oa_base = (caddr_t)malloc(oa->oa_length);
          if (oa->oa_base == ((void *)0)) {
            return ((0));
          }
          cred_alloc = (1);
        }
        buf = (rpc_inline_t *)(*(xdrs)->x_ops->x_inline)(xdrs, (int)((((oa->oa_length) + (4) - 1) / (4)) * (4)));
        if (buf == ((void *)0)) {
          if (gssrpc_xdr_opaque(xdrs, oa->oa_base, oa->oa_length) == (0)) {
            goto decode_fail;
          }
        } else {
          memmove(oa->oa_base, (caddr_t)buf, oa->oa_length);
        }
      }
      oa = &cmsg->ru.RM_cmb.cb_verf;
      buf = (rpc_inline_t *)(*(xdrs)->x_ops->x_inline)(xdrs, 2 * (4));
      if (buf == ((void *)0)) {
        if (gssrpc_xdr_enum(xdrs, &oa->oa_flavor) == (0) || gssrpc_xdr_u_int(xdrs, &oa->oa_length) == (0)) {
          goto decode_fail;
        }
      } else {
        oa->oa_flavor = ((enum_t)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
        oa->oa_length = ((long)((int32_t)(__bswap_32((uint32_t)*(buf)++))));
      }
      if (oa->oa_length) {
        if (oa->oa_length > 400) {
          goto decode_fail;
        }
        if (oa->oa_base == ((void *)0)) {
          oa->oa_base = (caddr_t)malloc(oa->oa_length);
          if (oa->oa_base == ((void *)0)) {
            goto decode_fail;
          }
          verf_alloc = (1);
        }
        buf = (rpc_inline_t *)(*(xdrs)->x_ops->x_inline)(xdrs, (int)((((oa->oa_length) + (4) - 1) / (4)) * (4)));
        if (buf == ((void *)0)) {
          if (gssrpc_xdr_opaque(xdrs, oa->oa_base, oa->oa_length) == (0)) {
            goto decode_fail;
          }
        } else {
          memmove(oa->oa_base, (caddr_t)buf, oa->oa_length);
        }
      }
      return ((1));
      decode_fail:
      if (cred_alloc) {
        free(cmsg->ru.RM_cmb.cb_cred.oa_base);
        cmsg->ru.RM_cmb.cb_cred.oa_base = ((void *)0);
      }
      if (verf_alloc) {
        free(cmsg->ru.RM_cmb.cb_verf.oa_base);
        cmsg->ru.RM_cmb.cb_verf.oa_base = ((void *)0);
      }
      return ((0));
    }
  }
  if (gssrpc_xdr_u_int32(xdrs, &(cmsg->rm_xid)) && gssrpc_xdr_enum(xdrs, (enum_t *)&(cmsg->rm_direction)) && (cmsg->rm_direction == CALL) && gssrpc_xdr_u_int32(xdrs, &(cmsg->ru.RM_cmb.cb_rpcvers)) && (cmsg->ru.RM_cmb.cb_rpcvers == ((uint32_t)2)) && gssrpc_xdr_u_int32(xdrs, &(cmsg->ru.RM_cmb.cb_prog)) && gssrpc_xdr_u_int32(xdrs, &(cmsg->ru.RM_cmb.cb_vers)) && gssrpc_xdr_u_int32(xdrs, &(cmsg->ru.RM_cmb.cb_proc)) && gssrpc_xdr_opaque_auth(xdrs, &(cmsg->ru.RM_cmb.cb_cred)))
    return (gssrpc_xdr_opaque_auth(xdrs, &(cmsg->ru.RM_cmb.cb_verf)));
  return ((0));
}

c_tu_end sourceTU

end Krb5.LibRpc.RpcCallmsg
