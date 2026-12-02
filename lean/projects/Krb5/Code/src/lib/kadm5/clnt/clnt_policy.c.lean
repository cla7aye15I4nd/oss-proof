import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Clnt.ClntPolicy

open C99

c_tu_begin sourceTU "src/lib/kadm5/clnt/clnt_policy.c"


c_typedef unsigned int __u_int;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef char * __caddr_t;

c_typedef __u_int u_int;

c_typedef __caddr_t caddr_t;

c_typedef unsigned long size_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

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

c_fwd struct gss_cred_id_struct;

c_typedef struct gss_cred_id_struct * gss_cred_id_t;

c_typedef uint8_t krb5_octet;

c_typedef int16_t krb5_int16;

c_typedef uint16_t krb5_ui_2;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_flags;

c_typedef krb5_int32 krb5_timestamp;

c_typedef krb5_int32 krb5_deltat;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_tl_data {
  struct _krb5_tl_data * tl_data_next;
  krb5_int16 tl_data_type;
  krb5_ui_2 tl_data_length;
  krb5_octet * tl_data_contents;
};

c_typedef struct _krb5_tl_data krb5_tl_data;

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_typedef char * kadm5_policy_t;

c_typedef long kadm5_ret_t;

c_struct _kadm5_policy_ent_t {
  char * policy;
  long pw_min_life;
  long pw_max_life;
  long pw_min_length;
  long pw_min_classes;
  long pw_history_num;
  long policy_refcnt;
  krb5_kvno pw_max_fail;
  krb5_deltat pw_failcnt_interval;
  krb5_deltat pw_lockout_duration;
  krb5_flags attributes;
  krb5_deltat max_life;
  krb5_deltat max_renewable_life;
  char * allowed_keysalts;
  krb5_int16 n_tl_data;
  krb5_tl_data * tl_data;
};

c_typedef struct _kadm5_policy_ent_t kadm5_policy_ent_rec;

c_typedef struct _kadm5_policy_ent_t * kadm5_policy_ent_t;

c_struct _kadm5_config_params {
  long mask;
  char * realm;
  int kadmind_port;
  int kpasswd_port;
  char * admin_server;
  char * dbname;
  char * acl_file;
  char * dict_file;
  int mkey_from_kbd;
  char * stash_file;
  char * mkey_name;
  krb5_enctype enctype;
  krb5_deltat max_life;
  krb5_deltat max_rlife;
  krb5_timestamp expiration;
  krb5_flags flags;
  krb5_key_salt_tuple * keysalts;
  krb5_int32 num_keysalts;
  krb5_kvno kvno;
  bool_t iprop_enabled;
  uint32_t iprop_ulogsize;
  krb5_deltat iprop_poll_time;
  char * iprop_logfile;
  int iprop_port;
  int iprop_resync_timeout;
  char * kadmind_listen;
  char * kpasswd_listen;
  char * iprop_listen;
};

c_typedef struct _kadm5_config_params kadm5_config_params;

c_proto kadm5_ret_t kadm5_create_policy(void * server_handle, kadm5_policy_ent_t ent, long mask);

c_proto kadm5_ret_t kadm5_delete_policy(void * server_handle, kadm5_policy_t policy);

c_proto kadm5_ret_t kadm5_modify_policy(void * server_handle, kadm5_policy_ent_t ent, long mask);

c_proto kadm5_ret_t kadm5_get_policy(void * server_handle, kadm5_policy_t policy, kadm5_policy_ent_t ent);

c_proto kadm5_ret_t kadm5_get_policies(void * server_handle, char * exp, char * * * pols, int * count);

c_struct generic_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
};

c_typedef struct generic_ret generic_ret;

c_struct cpol_arg {
  krb5_ui_4 api_version;
  kadm5_policy_ent_rec rec;
  long mask;
};

c_typedef struct cpol_arg cpol_arg;

c_struct dpol_arg {
  krb5_ui_4 api_version;
  char * name;
};

c_typedef struct dpol_arg dpol_arg;

c_struct mpol_arg {
  krb5_ui_4 api_version;
  kadm5_policy_ent_rec rec;
  long mask;
};

c_typedef struct mpol_arg mpol_arg;

c_struct gpol_arg {
  krb5_ui_4 api_version;
  char * name;
};

c_typedef struct gpol_arg gpol_arg;

c_struct gpol_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  kadm5_policy_ent_rec rec;
};

c_typedef struct gpol_ret gpol_ret;

c_struct gpols_arg {
  krb5_ui_4 api_version;
  char * exp;
};

c_typedef struct gpols_arg gpols_arg;

c_struct gpols_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  char * * pols;
  int count;
};

c_typedef struct gpols_ret gpols_ret;

c_proto extern enum clnt_stat create_policy_2(cpol_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat delete_policy_2(dpol_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat modify_policy_2(mpol_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_policy_2(gpol_arg * arg0, gpol_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_pols_2(gpols_arg * arg0, gpols_ret * arg1, CLIENT * arg2);

c_struct _kadm5_server_handle_t {
  krb5_ui_4 magic_number;
  krb5_ui_4 struct_version;
  krb5_ui_4 api_version;
  char * cache_name;
  int destroy_cache;
  CLIENT * clnt;
  int client_socket;
  krb5_context context;
  gss_cred_id_t cred;
  kadm5_config_params params;
  struct _kadm5_server_handle_t * lhandle;
};

c_typedef struct _kadm5_server_handle_t * kadm5_server_handle_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fn kadm5_ret_t kadm5_create_policy(void * server_handle, kadm5_policy_ent_t policy, long mask) {
  cpol_arg arg;
  generic_ret r = { 0, 0 };
  kadm5_server_handle_t handle = server_handle;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787556L);
      if (srvr->api_version > (305420032 | 4))
        return (43787558L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->clnt)
      return (43787551L);
    if (!srvr->cache_name)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if (policy == (kadm5_policy_ent_t)((void *)0))
    return 22;
  arg.mask = mask;
  arg.api_version = handle->api_version;
  memcpy(&arg.rec, policy, (sizeof(kadm5_policy_ent_rec)));
  if (create_policy_2(&arg, &r, handle->clnt))
    return (43787528L);
  return r.code;
}

c_fn kadm5_ret_t kadm5_delete_policy(void * server_handle, char * name) {
  dpol_arg arg;
  generic_ret r = { 0, 0 };
  kadm5_server_handle_t handle = server_handle;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787556L);
      if (srvr->api_version > (305420032 | 4))
        return (43787558L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->clnt)
      return (43787551L);
    if (!srvr->cache_name)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if (name == ((void *)0))
    return 22;
  arg.name = name;
  arg.api_version = handle->api_version;
  if (delete_policy_2(&arg, &r, handle->clnt))
    return (43787528L);
  return r.code;
}

c_fn kadm5_ret_t kadm5_modify_policy(void * server_handle, kadm5_policy_ent_t policy, long mask) {
  mpol_arg arg;
  generic_ret r = { 0, 0 };
  kadm5_server_handle_t handle = server_handle;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787556L);
      if (srvr->api_version > (305420032 | 4))
        return (43787558L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->clnt)
      return (43787551L);
    if (!srvr->cache_name)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if (policy == (kadm5_policy_ent_t)((void *)0))
    return 22;
  arg.mask = mask;
  arg.api_version = handle->api_version;
  memcpy(&arg.rec, policy, (sizeof(kadm5_policy_ent_rec)));
  if (modify_policy_2(&arg, &r, handle->clnt))
    return (43787528L);
  return r.code;
}

c_fn kadm5_ret_t kadm5_get_policy(void * server_handle, char * name, kadm5_policy_ent_t ent) {
  gpol_arg arg;
  gpol_ret r;
  kadm5_server_handle_t handle = server_handle;
  memset(ent, 0, (sizeof((*ent))));
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787556L);
      if (srvr->api_version > (305420032 | 4))
        return (43787558L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->clnt)
      return (43787551L);
    if (!srvr->cache_name)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  arg.name = name;
  arg.api_version = handle->api_version;
  if (name == ((void *)0))
    return 22;
  memset(&r, 0, (sizeof(gpol_ret)));
  if (get_policy_2(&arg, &r, handle->clnt))
    return (43787528L);
  if (r.code == 0)
    memcpy(ent, &r.rec, (sizeof((r.rec))));
  return r.code;
}

c_fn kadm5_ret_t kadm5_get_policies(void * server_handle, char * exp, char * * * pols, int * count) {
  gpols_arg arg;
  gpols_ret r;
  kadm5_server_handle_t handle = server_handle;
  {
    kadm5_server_handle_t srvr = server_handle;
    if (srvr == ((void *)0))
      return (43787551L);
    if (srvr->magic_number != 305420288)
      return (43787551L);
    {
      if ((srvr->struct_version & 4294967040U) != 305419776)
        return (43787552L);
      if (srvr->struct_version < (305419776 | 1))
        return (43787553L);
      if (srvr->struct_version > (305419776 | 1))
        return (43787554L);
      if ((srvr->api_version & 4294967040U) != 305420032)
        return (43787555L);
      if (srvr->api_version < (305420032 | 2))
        return (43787556L);
      if (srvr->api_version > (305420032 | 4))
        return (43787558L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->clnt)
      return (43787551L);
    if (!srvr->cache_name)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  if (pols == ((void *)0) || count == ((void *)0))
    return 22;
  arg.exp = exp;
  arg.api_version = handle->api_version;
  memset(&r, 0, (sizeof(gpols_ret)));
  if (get_pols_2(&arg, &r, handle->clnt))
    return (43787528L);
  if (r.code == 0) {
    *count = r.count;
    *pols = r.pols;
  } else {
    *count = 0;
    *pols = ((void *)0);
  }
  return r.code;
}

c_tu_end sourceTU

end Krb5.LibKadm5Clnt.ClntPolicy
