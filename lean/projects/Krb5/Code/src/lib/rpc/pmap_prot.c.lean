import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.PmapProt

open C99

c_tu_begin sourceTU "src/lib/rpc/pmap_prot.c"

c_typedef unsigned int __u_int;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t rpcprog_t;

c_typedef uint32_t rpcvers_t;

c_typedef uint32_t rpcprot_t;

c_typedef uint32_t rpcport_t;

c_typedef int32_t rpc_inline_t;

c_typedef int bool_t;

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

c_proto extern bool_t gssrpc_xdr_u_int32(XDR * arg0, uint32_t * arg1);

c_struct pmap {
  rpcprog_t pm_prog;
  rpcvers_t pm_vers;
  rpcprot_t pm_prot;
  rpcport_t pm_port;
};

c_proto extern bool_t gssrpc_xdr_pmap(XDR * arg0, struct pmap * arg1);

c_fn bool_t gssrpc_xdr_pmap(XDR * xdrs, struct pmap * regs) {
  if (gssrpc_xdr_u_int32(xdrs, &regs->pm_prog) && gssrpc_xdr_u_int32(xdrs, &regs->pm_vers) && gssrpc_xdr_u_int32(xdrs, &regs->pm_prot))
    return (gssrpc_xdr_u_int32(xdrs, &regs->pm_port));
  return ((0));
}

c_tu_end sourceTU

end Krb5.LibRpc.PmapProt
