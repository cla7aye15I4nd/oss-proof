import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.PmapProt2

open C99

c_tu_begin sourceTU "src/lib/rpc/pmap_prot2.c"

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

c_typedef bool_t (*xdrproc_t)(XDR *, void *);

c_proto extern bool_t gssrpc_xdr_bool(XDR * arg0, bool_t * arg1);

c_proto extern bool_t gssrpc_xdr_reference(XDR * arg0, caddr_t * arg1, u_int arg2, xdrproc_t arg3);

c_struct pmap {
  rpcprog_t pm_prog;
  rpcvers_t pm_vers;
  rpcprot_t pm_prot;
  rpcport_t pm_port;
};

c_proto extern bool_t gssrpc_xdr_pmap(XDR * arg0, struct pmap * arg1);

c_struct pmaplist {
  struct pmap pml_map;
  struct pmaplist * pml_next;
};

c_proto extern bool_t gssrpc_xdr_pmaplist(XDR * arg0, struct pmaplist * * arg1);

c_fn static bool_t xdr_pmap_void(XDR * xdrs, void * regs) {
  return (gssrpc_xdr_pmap(xdrs, (struct pmap *)regs));
}

c_fn bool_t gssrpc_xdr_pmaplist(XDR * xdrs, struct pmaplist * * rp) {
  bool_t more_elements;
  int freeing = (xdrs->x_op == XDR_FREE);
  struct pmaplist * next = ((void *)0);
  while ((1)) {
    more_elements = (bool_t)(*rp != ((void *)0));
    if (!gssrpc_xdr_bool(xdrs, &more_elements))
      return ((0));
    if (!more_elements)
      return ((1));
    if (freeing)
      next = (*rp)->pml_next;
    if (!gssrpc_xdr_reference(xdrs, (caddr_t *)rp, (u_int)(sizeof(struct pmaplist)), xdr_pmap_void))
      return ((0));
    if (freeing)
      *rp = next;
    else
      rp = &((*rp)->pml_next);
  }
}

c_tu_end sourceTU

end Krb5.LibRpc.PmapProt2
