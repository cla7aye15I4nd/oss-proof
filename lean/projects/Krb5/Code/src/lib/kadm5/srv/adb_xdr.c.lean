import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Srv.AdbXdr

open C99

c_tu_begin sourceTU "src/lib/kadm5/srv/adb_xdr.c"

c_typedef unsigned int __u_int;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef uint8_t krb5_octet;

c_typedef int16_t krb5_int16;

c_typedef uint16_t krb5_ui_2;

c_typedef unsigned int krb5_kvno;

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

c_proto extern bool_t gssrpc_xdr_int(XDR * arg0, int * arg1);

c_proto extern bool_t gssrpc_xdr_u_int(XDR * arg0, u_int * arg1);

c_proto extern bool_t gssrpc_xdr_long(XDR * arg0, long * arg1);

c_proto extern bool_t gssrpc_xdr_array(XDR * arg0, caddr_t * arg1, u_int * arg2, u_int arg3, u_int arg4, xdrproc_t arg5);

c_proto extern bool_t gssrpc_xdr_bytes(XDR * arg0, char * * arg1, u_int * arg2, u_int arg3);

c_proto extern void gssrpc_xdrmem_create(XDR * arg0, caddr_t arg1, u_int arg2, enum xdr_op arg3);

c_struct _krb5_key_data {
  krb5_int16 key_data_ver;
  krb5_ui_2 key_data_kvno;
  krb5_int16 key_data_type[2];
  krb5_ui_2 key_data_length[2];
  krb5_octet * key_data_contents[2];
};

c_typedef struct _krb5_key_data krb5_key_data;

c_struct _osa_pw_hist_t {
  int n_key_data;
  krb5_key_data * key_data;
};

c_typedef struct _osa_pw_hist_t osa_pw_hist_ent;

c_struct _osa_princ_ent_t {
  int version;
  char * policy;
  long aux_attributes;
  unsigned int old_key_len;
  unsigned int old_key_next;
  krb5_kvno admin_history_kvno;
  osa_pw_hist_ent * old_keys;
};

c_typedef struct _osa_princ_ent_t * osa_princ_ent_t;

c_proto bool_t xdr_osa_princ_ent_rec(XDR * xdrs, osa_princ_ent_t objp);

c_proto void osa_free_princ_ent(osa_princ_ent_t val);

c_proto bool_t xdr_nullstring(XDR * xdrs, char * * objp);

c_proto bool_t xdr_krb5_kvno(XDR * xdrs, krb5_kvno * objp);

c_proto bool_t xdr_krb5_int16(XDR * xdrs, krb5_int16 * objp);

c_proto bool_t xdr_krb5_ui_2(XDR * xdrs, krb5_ui_2 * objp);

c_proto bool_t xdr_krb5_key_data(XDR * xdrs, krb5_key_data * objp);

c_proto bool_t xdr_osa_pw_hist_ent(XDR * xdrs, osa_pw_hist_ent * objp);

c_fn bool_t xdr_krb5_key_data(XDR * xdrs, krb5_key_data * objp) {
  unsigned int tmp;
  if (!xdr_krb5_int16(xdrs, &objp->key_data_ver))
    return (0);
  if (!xdr_krb5_ui_2(xdrs, &objp->key_data_kvno))
    return (0);
  if (!xdr_krb5_int16(xdrs, &objp->key_data_type[0]))
    return (0);
  if (!xdr_krb5_int16(xdrs, &objp->key_data_type[1]))
    return (0);
  if (!xdr_krb5_ui_2(xdrs, &objp->key_data_length[0]))
    return (0);
  if (!xdr_krb5_ui_2(xdrs, &objp->key_data_length[1]))
    return (0);
  tmp = (unsigned int)objp->key_data_length[0];
  if (!gssrpc_xdr_bytes(xdrs, (char * *)&objp->key_data_contents[0], &tmp, (64U * 1024U)))
    return 0;
  if (tmp != objp->key_data_length[0])
    return 0;
  tmp = (unsigned int)objp->key_data_length[1];
  if (!gssrpc_xdr_bytes(xdrs, (char * *)&objp->key_data_contents[1], &tmp, (64U * 1024U)))
    return 0;
  if (tmp != objp->key_data_length[1])
    return 0;
  return (1);
}

c_fn bool_t xdr_osa_pw_hist_ent(XDR * xdrs, osa_pw_hist_ent * objp) {
  if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->key_data, (u_int *)&objp->n_key_data, 8192U, (sizeof(krb5_key_data)), (xdrproc_t)xdr_krb5_key_data))
    return (0);
  return (1);
}

c_fn bool_t xdr_osa_princ_ent_rec(XDR * xdrs, osa_princ_ent_t objp) {
  switch (xdrs->x_op) {
  case XDR_ENCODE:
    objp->version = 305421313;
  case XDR_FREE:
    if (!gssrpc_xdr_int(xdrs, &objp->version))
      return 0;
  break;
  case XDR_DECODE:
    if (!gssrpc_xdr_int(xdrs, &objp->version))
      return 0;
  if (objp->version != 305421313)
    return 0;
  break;
  }
  if (!xdr_nullstring(xdrs, &objp->policy))
    return (0);
  if (!gssrpc_xdr_long(xdrs, &objp->aux_attributes))
    return (0);
  if (!gssrpc_xdr_u_int(xdrs, &objp->old_key_next))
    return (0);
  if (!xdr_krb5_kvno(xdrs, &objp->admin_history_kvno))
    return (0);
  if (!gssrpc_xdr_array(xdrs, (caddr_t *)&objp->old_keys, (unsigned int *)&objp->old_key_len, 8192U, (sizeof(osa_pw_hist_ent)), (xdrproc_t)xdr_osa_pw_hist_ent))
    return (0);
  return (1);
}

c_fn void osa_free_princ_ent(osa_princ_ent_t val) {
  XDR xdrs;
  gssrpc_xdrmem_create(&xdrs, ((void *)0), 0, XDR_FREE);
  xdr_osa_princ_ent_rec(&xdrs, val);
  free(val);
}

c_tu_end sourceTU

end Krb5.LibKadm5Srv.AdbXdr
