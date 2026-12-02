import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKdb.IpropXdr

open C99

c_tu_begin sourceTU "src/lib/kdb/iprop_xdr.c"

c_typedef unsigned int __u_int;

c_typedef short __int16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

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

c_proto extern bool_t gssrpc_xdr_int(XDR * arg0, int * arg1);

c_proto extern bool_t gssrpc_xdr_u_int(XDR * arg0, u_int * arg1);

c_proto extern bool_t gssrpc_xdr_short(XDR * arg0, short * arg1);

c_proto extern bool_t gssrpc_xdr_bool(XDR * arg0, bool_t * arg1);

c_proto extern bool_t gssrpc_xdr_enum(XDR * arg0, enum_t * arg1);

c_proto extern bool_t gssrpc_xdr_array(XDR * arg0, caddr_t * arg1, u_int * arg2, u_int arg3, u_int arg4, xdrproc_t arg5);

c_proto extern bool_t gssrpc_xdr_bytes(XDR * arg0, char * * arg1, u_int * arg2, u_int arg3);

c_typedef struct {
  u_int utf8str_t_len;
  char * utf8str_t_val;
} utf8str_t;

c_typedef uint32_t kdb_sno_t;

c_struct kdbe_time_t {
  uint32_t seconds;
  uint32_t useconds;
};

c_typedef struct kdbe_time_t kdbe_time_t;

c_struct kdbe_key_t {
  int32_t k_ver;
  int32_t k_kvno;
  struct {
    u_int k_enctype_len;
    int32_t * k_enctype_val;
  } k_enctype;
  struct {
    u_int k_contents_len;
    utf8str_t * k_contents_val;
  } k_contents;
};

c_typedef struct kdbe_key_t kdbe_key_t;

c_struct kdbe_data_t {
  int32_t k_magic;
  utf8str_t k_data;
};

c_typedef struct kdbe_data_t kdbe_data_t;

c_struct kdbe_princ_t {
  utf8str_t k_realm;
  struct {
    u_int k_components_len;
    kdbe_data_t * k_components_val;
  } k_components;
  int32_t k_nametype;
};

c_typedef struct kdbe_princ_t kdbe_princ_t;

c_struct kdbe_tl_t {
  int16_t tl_type;
  struct {
    u_int tl_data_len;
    char * tl_data_val;
  } tl_data;
};

c_typedef struct kdbe_tl_t kdbe_tl_t;

c_typedef struct {
  u_int kdbe_pw_hist_t_len;
  kdbe_key_t * kdbe_pw_hist_t_val;
} kdbe_pw_hist_t;

c_enum kdbe_attr_type_t {
  AT_ATTRFLAGS = 0,
  AT_MAX_LIFE = 1,
  AT_MAX_RENEW_LIFE = 2,
  AT_EXP = 3,
  AT_PW_EXP = 4,
  AT_LAST_SUCCESS = 5,
  AT_LAST_FAILED = 6,
  AT_FAIL_AUTH_COUNT = 7,
  AT_PRINC = 8,
  AT_KEYDATA = 9,
  AT_TL_DATA = 10,
  AT_LEN = 11,
  AT_MOD_PRINC = 12,
  AT_MOD_TIME = 13,
  AT_MOD_WHERE = 14,
  AT_PW_LAST_CHANGE = 15,
  AT_PW_POLICY = 16,
  AT_PW_POLICY_SWITCH = 17,
  AT_PW_HIST_KVNO = 18,
  AT_PW_HIST = 19
};

c_typedef enum kdbe_attr_type_t kdbe_attr_type_t;

c_struct kdbe_val_t {
  kdbe_attr_type_t av_type;
  union {
    uint32_t av_attrflags;
    uint32_t av_max_life;
    uint32_t av_max_renew_life;
    uint32_t av_exp;
    uint32_t av_pw_exp;
    uint32_t av_last_success;
    uint32_t av_last_failed;
    uint32_t av_fail_auth_count;
    kdbe_princ_t av_princ;
    struct {
      u_int av_keydata_len;
      kdbe_key_t * av_keydata_val;
    } av_keydata;
    struct {
      u_int av_tldata_len;
      kdbe_tl_t * av_tldata_val;
    } av_tldata;
    int16_t av_len;
    uint32_t av_pw_last_change;
    kdbe_princ_t av_mod_princ;
    uint32_t av_mod_time;
    utf8str_t av_mod_where;
    utf8str_t av_pw_policy;
    bool_t av_pw_policy_switch;
    uint32_t av_pw_hist_kvno;
    struct {
      u_int av_pw_hist_len;
      kdbe_pw_hist_t * av_pw_hist_val;
    } av_pw_hist;
    struct {
      u_int av_extension_len;
      char * av_extension_val;
    } av_extension;
  } kdbe_val_t_u;
};

c_typedef struct kdbe_val_t kdbe_val_t;

c_typedef struct {
  u_int kdbe_t_len;
  kdbe_val_t * kdbe_t_val;
} kdbe_t;

c_struct kdb_incr_update_t {
  utf8str_t kdb_princ_name;
  kdb_sno_t kdb_entry_sno;
  kdbe_time_t kdb_time;
  kdbe_t kdb_update;
  bool_t kdb_deleted;
  bool_t kdb_commit;
  struct {
    u_int kdb_kdcs_seen_by_len;
    utf8str_t * kdb_kdcs_seen_by_val;
  } kdb_kdcs_seen_by;
  struct {
    u_int kdb_futures_len;
    char * kdb_futures_val;
  } kdb_futures;
};

c_typedef struct kdb_incr_update_t kdb_incr_update_t;

c_typedef struct {
  u_int kdb_ulog_t_len;
  kdb_incr_update_t * kdb_ulog_t_val;
} kdb_ulog_t;

c_enum update_status_t {
  UPDATE_OK = 0,
  UPDATE_ERROR = 1,
  UPDATE_FULL_RESYNC_NEEDED = 2,
  UPDATE_BUSY = 3,
  UPDATE_NIL = 4,
  UPDATE_PERM_DENIED = 5
};

c_typedef enum update_status_t update_status_t;

c_struct kdb_last_t {
  kdb_sno_t last_sno;
  kdbe_time_t last_time;
};

c_typedef struct kdb_last_t kdb_last_t;

c_struct kdb_incr_result_t {
  kdb_last_t lastentry;
  kdb_ulog_t updates;
  update_status_t ret;
};

c_typedef struct kdb_incr_result_t kdb_incr_result_t;

c_struct kdb_fullresync_result_t {
  kdb_last_t lastentry;
  update_status_t ret;
};

c_typedef struct kdb_fullresync_result_t kdb_fullresync_result_t;

c_proto extern bool_t xdr_utf8str_t(XDR * arg0, utf8str_t * arg1);

c_proto extern bool_t xdr_kdb_sno_t(XDR * arg0, kdb_sno_t * arg1);

c_proto extern bool_t xdr_kdbe_time_t(XDR * arg0, kdbe_time_t * arg1);

c_proto extern bool_t xdr_kdbe_key_t(XDR * arg0, kdbe_key_t * arg1);

c_proto extern bool_t xdr_kdbe_data_t(XDR * arg0, kdbe_data_t * arg1);

c_proto extern bool_t xdr_kdbe_princ_t(XDR * arg0, kdbe_princ_t * arg1);

c_proto extern bool_t xdr_kdbe_tl_t(XDR * arg0, kdbe_tl_t * arg1);

c_proto extern bool_t xdr_kdbe_pw_hist_t(XDR * arg0, kdbe_pw_hist_t * arg1);

c_proto extern bool_t xdr_kdbe_attr_type_t(XDR * arg0, kdbe_attr_type_t * arg1);

c_proto extern bool_t xdr_kdbe_val_t(XDR * arg0, kdbe_val_t * arg1);

c_proto extern bool_t xdr_kdbe_t(XDR * arg0, kdbe_t * arg1);

c_proto extern bool_t xdr_kdb_incr_update_t(XDR * arg0, kdb_incr_update_t * arg1);

c_proto extern bool_t xdr_kdb_ulog_t(XDR * arg0, kdb_ulog_t * arg1);

c_proto extern bool_t xdr_update_status_t(XDR * arg0, update_status_t * arg1);

c_proto extern bool_t xdr_kdb_last_t(XDR * arg0, kdb_last_t * arg1);

c_proto extern bool_t xdr_kdb_incr_result_t(XDR * arg0, kdb_incr_result_t * arg1);

c_proto extern bool_t xdr_kdb_fullresync_result_t(XDR * arg0, kdb_fullresync_result_t * arg1);

c_fn static bool_t xdr_int16_t(XDR * xdrs, int16_t * objp) {
  int32_t * buf;
  if (!gssrpc_xdr_short(xdrs, objp))
    return (0);
  return (1);
}

c_fn static bool_t xdr_int32_t(XDR * xdrs, int32_t * objp) {
  int32_t * buf;
  if (!gssrpc_xdr_int(xdrs, objp))
    return (0);
  return (1);
}

c_fn static bool_t xdr_uint32_t(XDR * xdrs, uint32_t * objp) {
  int32_t * buf;
  if (!gssrpc_xdr_u_int(xdrs, objp))
    return (0);
  return (1);
}

c_fn bool_t xdr_utf8str_t(XDR * xdrs, utf8str_t * objp) {
  int32_t * buf;
  if (!gssrpc_xdr_bytes(xdrs, (char * *)&objp->utf8str_t_val, (u_int *)&objp->utf8str_t_len, ~0))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdb_sno_t(XDR * xdrs, kdb_sno_t * objp) {
  int32_t * buf;
  if (!xdr_uint32_t(xdrs, objp))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdbe_time_t(XDR * xdrs, kdbe_time_t * objp) {
  int32_t * buf;
  if (!xdr_uint32_t(xdrs, &objp->seconds))
    return (0);
  if (!xdr_uint32_t(xdrs, &objp->useconds))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdbe_key_t(XDR * xdrs, kdbe_key_t * objp) {
  int32_t * buf;
  if (!xdr_int32_t(xdrs, &objp->k_ver))
    return (0);
  if (!xdr_int32_t(xdrs, &objp->k_kvno))
    return (0);
  if (!gssrpc_xdr_array(xdrs, (char * *)&objp->k_enctype.k_enctype_val, (u_int *)&objp->k_enctype.k_enctype_len, ~0, (sizeof(int32_t)), (xdrproc_t)xdr_int32_t))
    return (0);
  if (!gssrpc_xdr_array(xdrs, (char * *)&objp->k_contents.k_contents_val, (u_int *)&objp->k_contents.k_contents_len, ~0, (sizeof(utf8str_t)), (xdrproc_t)xdr_utf8str_t))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdbe_data_t(XDR * xdrs, kdbe_data_t * objp) {
  int32_t * buf;
  if (!xdr_int32_t(xdrs, &objp->k_magic))
    return (0);
  if (!xdr_utf8str_t(xdrs, &objp->k_data))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdbe_princ_t(XDR * xdrs, kdbe_princ_t * objp) {
  int32_t * buf;
  if (!xdr_utf8str_t(xdrs, &objp->k_realm))
    return (0);
  if (!gssrpc_xdr_array(xdrs, (char * *)&objp->k_components.k_components_val, (u_int *)&objp->k_components.k_components_len, ~0, (sizeof(kdbe_data_t)), (xdrproc_t)xdr_kdbe_data_t))
    return (0);
  if (!xdr_int32_t(xdrs, &objp->k_nametype))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdbe_tl_t(XDR * xdrs, kdbe_tl_t * objp) {
  int32_t * buf;
  if (!xdr_int16_t(xdrs, &objp->tl_type))
    return (0);
  if (!gssrpc_xdr_bytes(xdrs, (char * *)&objp->tl_data.tl_data_val, (u_int *)&objp->tl_data.tl_data_len, ~0))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdbe_pw_hist_t(XDR * xdrs, kdbe_pw_hist_t * objp) {
  int32_t * buf;
  if (!gssrpc_xdr_array(xdrs, (char * *)&objp->kdbe_pw_hist_t_val, (u_int *)&objp->kdbe_pw_hist_t_len, ~0, (sizeof(kdbe_key_t)), (xdrproc_t)xdr_kdbe_key_t))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdbe_attr_type_t(XDR * xdrs, kdbe_attr_type_t * objp) {
  int32_t * buf;
  if (!gssrpc_xdr_enum(xdrs, (enum_t *)objp))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdbe_val_t(XDR * xdrs, kdbe_val_t * objp) {
  int32_t * buf;
  if (!xdr_kdbe_attr_type_t(xdrs, &objp->av_type))
    return (0);
  switch (objp->av_type) {
  case AT_ATTRFLAGS:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_attrflags))
      return (0);
  break;
  case AT_MAX_LIFE:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_max_life))
      return (0);
  break;
  case AT_MAX_RENEW_LIFE:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_max_renew_life))
      return (0);
  break;
  case AT_EXP:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_exp))
      return (0);
  break;
  case AT_PW_EXP:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_pw_exp))
      return (0);
  break;
  case AT_LAST_SUCCESS:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_last_success))
      return (0);
  break;
  case AT_LAST_FAILED:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_last_failed))
      return (0);
  break;
  case AT_FAIL_AUTH_COUNT:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_fail_auth_count))
      return (0);
  break;
  case AT_PRINC:
    if (!xdr_kdbe_princ_t(xdrs, &objp->kdbe_val_t_u.av_princ))
      return (0);
  break;
  case AT_KEYDATA:
    if (!gssrpc_xdr_array(xdrs, (char * *)&objp->kdbe_val_t_u.av_keydata.av_keydata_val, (u_int *)&objp->kdbe_val_t_u.av_keydata.av_keydata_len, ~0, (sizeof(kdbe_key_t)), (xdrproc_t)xdr_kdbe_key_t))
      return (0);
  break;
  case AT_TL_DATA:
    if (!gssrpc_xdr_array(xdrs, (char * *)&objp->kdbe_val_t_u.av_tldata.av_tldata_val, (u_int *)&objp->kdbe_val_t_u.av_tldata.av_tldata_len, ~0, (sizeof(kdbe_tl_t)), (xdrproc_t)xdr_kdbe_tl_t))
      return (0);
  break;
  case AT_LEN:
    if (!xdr_int16_t(xdrs, &objp->kdbe_val_t_u.av_len))
      return (0);
  break;
  case AT_PW_LAST_CHANGE:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_pw_last_change))
      return (0);
  break;
  case AT_MOD_PRINC:
    if (!xdr_kdbe_princ_t(xdrs, &objp->kdbe_val_t_u.av_mod_princ))
      return (0);
  break;
  case AT_MOD_TIME:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_mod_time))
      return (0);
  break;
  case AT_MOD_WHERE:
    if (!xdr_utf8str_t(xdrs, &objp->kdbe_val_t_u.av_mod_where))
      return (0);
  break;
  case AT_PW_POLICY:
    if (!xdr_utf8str_t(xdrs, &objp->kdbe_val_t_u.av_pw_policy))
      return (0);
  break;
  case AT_PW_POLICY_SWITCH:
    if (!gssrpc_xdr_bool(xdrs, &objp->kdbe_val_t_u.av_pw_policy_switch))
      return (0);
  break;
  case AT_PW_HIST_KVNO:
    if (!xdr_uint32_t(xdrs, &objp->kdbe_val_t_u.av_pw_hist_kvno))
      return (0);
  break;
  case AT_PW_HIST:
    if (!gssrpc_xdr_array(xdrs, (char * *)&objp->kdbe_val_t_u.av_pw_hist.av_pw_hist_val, (u_int *)&objp->kdbe_val_t_u.av_pw_hist.av_pw_hist_len, ~0, (sizeof(kdbe_pw_hist_t)), (xdrproc_t)xdr_kdbe_pw_hist_t))
      return (0);
  break;
  default:
    if (!gssrpc_xdr_bytes(xdrs, (char * *)&objp->kdbe_val_t_u.av_extension.av_extension_val, (u_int *)&objp->kdbe_val_t_u.av_extension.av_extension_len, ~0))
      return (0);
  break;
  }
  return (1);
}

c_fn bool_t xdr_kdbe_t(XDR * xdrs, kdbe_t * objp) {
  int32_t * buf;
  if (!gssrpc_xdr_array(xdrs, (char * *)&objp->kdbe_t_val, (u_int *)&objp->kdbe_t_len, ~0, (sizeof(kdbe_val_t)), (xdrproc_t)xdr_kdbe_val_t))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdb_incr_update_t(XDR * xdrs, kdb_incr_update_t * objp) {
  int32_t * buf;
  if (!xdr_utf8str_t(xdrs, &objp->kdb_princ_name))
    return (0);
  if (!xdr_kdb_sno_t(xdrs, &objp->kdb_entry_sno))
    return (0);
  if (!xdr_kdbe_time_t(xdrs, &objp->kdb_time))
    return (0);
  if (!xdr_kdbe_t(xdrs, &objp->kdb_update))
    return (0);
  if (!gssrpc_xdr_bool(xdrs, &objp->kdb_deleted))
    return (0);
  if (!gssrpc_xdr_bool(xdrs, &objp->kdb_commit))
    return (0);
  if (!gssrpc_xdr_array(xdrs, (char * *)&objp->kdb_kdcs_seen_by.kdb_kdcs_seen_by_val, (u_int *)&objp->kdb_kdcs_seen_by.kdb_kdcs_seen_by_len, ~0, (sizeof(utf8str_t)), (xdrproc_t)xdr_utf8str_t))
    return (0);
  if (!gssrpc_xdr_bytes(xdrs, (char * *)&objp->kdb_futures.kdb_futures_val, (u_int *)&objp->kdb_futures.kdb_futures_len, ~0))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdb_ulog_t(XDR * xdrs, kdb_ulog_t * objp) {
  int32_t * buf;
  if (!gssrpc_xdr_array(xdrs, (char * *)&objp->kdb_ulog_t_val, (u_int *)&objp->kdb_ulog_t_len, ~0, (sizeof(kdb_incr_update_t)), (xdrproc_t)xdr_kdb_incr_update_t))
    return (0);
  return (1);
}

c_fn bool_t xdr_update_status_t(XDR * xdrs, update_status_t * objp) {
  int32_t * buf;
  if (!gssrpc_xdr_enum(xdrs, (enum_t *)objp))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdb_last_t(XDR * xdrs, kdb_last_t * objp) {
  int32_t * buf;
  if (!xdr_kdb_sno_t(xdrs, &objp->last_sno))
    return (0);
  if (!xdr_kdbe_time_t(xdrs, &objp->last_time))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdb_incr_result_t(XDR * xdrs, kdb_incr_result_t * objp) {
  int32_t * buf;
  if (!xdr_kdb_last_t(xdrs, &objp->lastentry))
    return (0);
  if (!xdr_kdb_ulog_t(xdrs, &objp->updates))
    return (0);
  if (!xdr_update_status_t(xdrs, &objp->ret))
    return (0);
  return (1);
}

c_fn bool_t xdr_kdb_fullresync_result_t(XDR * xdrs, kdb_fullresync_result_t * objp) {
  int32_t * buf;
  if (!xdr_kdb_last_t(xdrs, &objp->lastentry))
    return (0);
  if (!xdr_update_status_t(xdrs, &objp->ret))
    return (0);
  return (1);
}

c_tu_end sourceTU

end Krb5.LibKdb.IpropXdr
