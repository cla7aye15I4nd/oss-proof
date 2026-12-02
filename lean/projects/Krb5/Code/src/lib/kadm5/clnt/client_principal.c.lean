import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Clnt.ClientPrincipal

open C99

c_tu_begin sourceTU "src/lib/kadm5/clnt/client_principal.c"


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

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_flags;

c_typedef krb5_int32 krb5_timestamp;

c_typedef krb5_int32 krb5_deltat;

c_typedef krb5_int32 krb5_error_code;

c_typedef krb5_error_code krb5_magic;

c_struct _krb5_data {
  krb5_magic magic;
  unsigned int length;
  char * data;
};

c_typedef struct _krb5_data krb5_data;

c_struct krb5_principal_data {
  krb5_magic magic;
  krb5_data realm;
  krb5_data * data;
  krb5_int32 length;
  krb5_int32 type;
};

c_typedef struct krb5_principal_data krb5_principal_data;

c_typedef krb5_principal_data * krb5_principal;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_proto void krb5_free_keyblock_contents(krb5_context context, krb5_keyblock * key);

c_struct _krb5_tl_data {
  struct _krb5_tl_data * tl_data_next;
  krb5_int16 tl_data_type;
  krb5_ui_2 tl_data_length;
  krb5_octet * tl_data_contents;
};

c_typedef struct _krb5_tl_data krb5_tl_data;

c_struct krb5_string_attr_st {
  char * key;
  char * value;
};

c_typedef struct krb5_string_attr_st krb5_string_attr;

c_struct _krb5_key_data {
  krb5_int16 key_data_ver;
  krb5_ui_2 key_data_kvno;
  krb5_int16 key_data_type[2];
  krb5_ui_2 key_data_length[2];
  krb5_octet * key_data_contents[2];
};

c_typedef struct _krb5_key_data krb5_key_data;

c_struct _krb5_keysalt {
  krb5_int16 type;
  krb5_data data;
};

c_typedef struct _krb5_keysalt krb5_keysalt;

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_typedef long kadm5_ret_t;

c_struct _kadm5_principal_ent_t {
  krb5_principal principal;
  krb5_timestamp princ_expire_time;
  krb5_timestamp last_pwd_change;
  krb5_timestamp pw_expiration;
  krb5_deltat max_life;
  krb5_principal mod_name;
  krb5_timestamp mod_date;
  krb5_flags attributes;
  krb5_kvno kvno;
  krb5_kvno mkvno;
  char * policy;
  long aux_attributes;
  krb5_deltat max_renewable_life;
  krb5_timestamp last_success;
  krb5_timestamp last_failed;
  krb5_kvno fail_auth_count;
  krb5_int16 n_key_data;
  krb5_int16 n_tl_data;
  krb5_tl_data * tl_data;
  krb5_key_data * key_data;
};

c_typedef struct _kadm5_principal_ent_t kadm5_principal_ent_rec;

c_typedef struct _kadm5_principal_ent_t * kadm5_principal_ent_t;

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

c_struct _kadm5_key_data {
  krb5_kvno kvno;
  krb5_keyblock key;
  krb5_keysalt salt;
};

c_typedef struct _kadm5_key_data kadm5_key_data;

c_proto kadm5_ret_t kadm5_create_principal(void * server_handle, kadm5_principal_ent_t ent, long mask, char * pass);

c_proto kadm5_ret_t kadm5_create_principal_3(void * server_handle, kadm5_principal_ent_t ent, long mask, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, char * pass);

c_proto kadm5_ret_t kadm5_delete_principal(void * server_handle, krb5_principal principal);

c_proto kadm5_ret_t kadm5_modify_principal(void * server_handle, kadm5_principal_ent_t ent, long mask);

c_proto kadm5_ret_t kadm5_rename_principal(void * server_handle, krb5_principal arg1, krb5_principal arg2);

c_proto kadm5_ret_t kadm5_get_principal(void * server_handle, krb5_principal principal, kadm5_principal_ent_t ent, long mask);

c_proto kadm5_ret_t kadm5_chpass_principal(void * server_handle, krb5_principal principal, char * pass);

c_proto kadm5_ret_t kadm5_chpass_principal_3(void * server_handle, krb5_principal principal, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, char * pass);

c_proto kadm5_ret_t kadm5_randkey_principal(void * server_handle, krb5_principal principal, krb5_keyblock * * keyblocks, int * n_keys);

c_proto kadm5_ret_t kadm5_randkey_principal_3(void * server_handle, krb5_principal principal, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, krb5_keyblock * * keyblocks, int * n_keys);

c_proto kadm5_ret_t kadm5_setkey_principal(void * server_handle, krb5_principal principal, krb5_keyblock * keyblocks, int n_keys);

c_proto kadm5_ret_t kadm5_setkey_principal_3(void * server_handle, krb5_principal principal, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, krb5_keyblock * keyblocks, int n_keys);

c_proto kadm5_ret_t kadm5_setkey_principal_4(void * server_handle, krb5_principal principal, unsigned int keepold, kadm5_key_data * key_data, int n_key_data);

c_proto kadm5_ret_t kadm5_decrypt_key(void * server_handle, kadm5_principal_ent_t entry, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_keyblock * keyblock, krb5_keysalt * keysalt, int * kvnop);

c_proto kadm5_ret_t kadm5_get_principals(void * server_handle, char * exp, char * * * princs, int * count);

c_proto kadm5_ret_t kadm5_get_principal_keys(void * server_handle, krb5_principal principal, krb5_kvno kvno, kadm5_key_data * * key_data, int * n_key_data);

c_proto kadm5_ret_t kadm5_purgekeys(void * server_handle, krb5_principal principal, int keepkvno);

c_proto kadm5_ret_t kadm5_get_strings(void * server_handle, krb5_principal principal, krb5_string_attr * * strings_out, int * count_out);

c_proto kadm5_ret_t kadm5_set_string(void * server_handle, krb5_principal principal, const char * key, const char * value);

c_proto kadm5_ret_t kadm5_create_alias(void * server_handle, krb5_principal alias, krb5_principal target);

c_struct cprinc_arg {
  krb5_ui_4 api_version;
  kadm5_principal_ent_rec rec;
  long mask;
  char * passwd;
};

c_typedef struct cprinc_arg cprinc_arg;

c_struct cprinc3_arg {
  krb5_ui_4 api_version;
  kadm5_principal_ent_rec rec;
  long mask;
  int n_ks_tuple;
  krb5_key_salt_tuple * ks_tuple;
  char * passwd;
};

c_typedef struct cprinc3_arg cprinc3_arg;

c_struct generic_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
};

c_typedef struct generic_ret generic_ret;

c_struct dprinc_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
};

c_typedef struct dprinc_arg dprinc_arg;

c_struct mprinc_arg {
  krb5_ui_4 api_version;
  kadm5_principal_ent_rec rec;
  long mask;
};

c_typedef struct mprinc_arg mprinc_arg;

c_struct rprinc_arg {
  krb5_ui_4 api_version;
  krb5_principal src;
  krb5_principal dest;
};

c_typedef struct rprinc_arg rprinc_arg;

c_struct gprincs_arg {
  krb5_ui_4 api_version;
  char * exp;
};

c_typedef struct gprincs_arg gprincs_arg;

c_struct gprincs_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  char * * princs;
  int count;
};

c_typedef struct gprincs_ret gprincs_ret;

c_struct chpass_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  char * pass;
};

c_typedef struct chpass_arg chpass_arg;

c_struct chpass3_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_boolean keepold;
  int n_ks_tuple;
  krb5_key_salt_tuple * ks_tuple;
  char * pass;
};

c_typedef struct chpass3_arg chpass3_arg;

c_struct setkey_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_keyblock * keyblocks;
  int n_keys;
};

c_typedef struct setkey_arg setkey_arg;

c_struct setkey3_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_boolean keepold;
  int n_ks_tuple;
  krb5_key_salt_tuple * ks_tuple;
  krb5_keyblock * keyblocks;
  int n_keys;
};

c_typedef struct setkey3_arg setkey3_arg;

c_struct setkey4_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_boolean keepold;
  kadm5_key_data * key_data;
  int n_key_data;
};

c_typedef struct setkey4_arg setkey4_arg;

c_struct chrand_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
};

c_typedef struct chrand_arg chrand_arg;

c_struct chrand3_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_boolean keepold;
  int n_ks_tuple;
  krb5_key_salt_tuple * ks_tuple;
};

c_typedef struct chrand3_arg chrand3_arg;

c_struct chrand_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  krb5_keyblock key;
  krb5_keyblock * keys;
  int n_keys;
};

c_typedef struct chrand_ret chrand_ret;

c_struct gprinc_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  long mask;
};

c_typedef struct gprinc_arg gprinc_arg;

c_struct gprinc_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  kadm5_principal_ent_rec rec;
};

c_typedef struct gprinc_ret gprinc_ret;

c_struct purgekeys_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  int keepkvno;
};

c_typedef struct purgekeys_arg purgekeys_arg;

c_struct gstrings_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
};

c_typedef struct gstrings_arg gstrings_arg;

c_struct gstrings_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  krb5_string_attr * strings;
  int count;
};

c_typedef struct gstrings_ret gstrings_ret;

c_struct sstring_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  char * key;
  char * value;
};

c_typedef struct sstring_arg sstring_arg;

c_struct getpkeys_arg {
  krb5_ui_4 api_version;
  krb5_principal princ;
  krb5_kvno kvno;
};

c_typedef struct getpkeys_arg getpkeys_arg;

c_struct getpkeys_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  kadm5_key_data * key_data;
  int n_key_data;
};

c_typedef struct getpkeys_ret getpkeys_ret;

c_struct calias_arg {
  krb5_ui_4 api_version;
  krb5_principal alias;
  krb5_principal target;
};

c_typedef struct calias_arg calias_arg;

c_proto extern enum clnt_stat create_principal_2(cprinc_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat delete_principal_2(dprinc_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat modify_principal_2(mprinc_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat rename_principal_2(rprinc_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_principal_2(gprinc_arg * arg0, gprinc_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat chpass_principal_2(chpass_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat chrand_principal_2(chrand_arg * arg0, chrand_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_princs_2(gprincs_arg * arg0, gprincs_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat setkey_principal_2(setkey_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat create_principal3_2(cprinc3_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat chpass_principal3_2(chpass3_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat chrand_principal3_2(chrand3_arg * arg0, chrand_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat setkey_principal3_2(setkey3_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat purgekeys_2(purgekeys_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_strings_2(gstrings_arg * arg0, gstrings_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat set_string_2(sstring_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat setkey_principal4_2(setkey4_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_principal_keys_2(getpkeys_arg * arg0, getpkeys_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat create_alias_2(calias_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_fn kadm5_ret_t kadm5_create_principal(void * server_handle, kadm5_principal_ent_t princ, long mask, char * pw) {
  generic_ret r = { 0, 0 };
  cprinc_arg arg;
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
  memset(&arg, 0, (sizeof((arg))));
  arg.mask = mask;
  arg.passwd = pw;
  arg.api_version = handle->api_version;
  if (princ == ((void *)0))
    return 22;
  memcpy(&arg.rec, princ, (sizeof(kadm5_principal_ent_rec)));
  arg.rec.mod_name = ((void *)0);
  if (!(mask & 2048))
    arg.rec.policy = ((void *)0);
  if (!(mask & 131072)) {
    arg.rec.n_key_data = 0;
    arg.rec.key_data = ((void *)0);
  }
  if (!(mask & 262144)) {
    arg.rec.n_tl_data = 0;
    arg.rec.tl_data = ((void *)0);
  }
  if (create_principal_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_create_principal_3(void * server_handle, kadm5_principal_ent_t princ, long mask, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, char * pw) {
  generic_ret r = { 0, 0 };
  cprinc3_arg arg;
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
  memset(&arg, 0, (sizeof((arg))));
  arg.mask = mask;
  arg.passwd = pw;
  arg.api_version = handle->api_version;
  arg.n_ks_tuple = n_ks_tuple;
  arg.ks_tuple = ks_tuple;
  if (princ == ((void *)0))
    return 22;
  memcpy(&arg.rec, princ, (sizeof(kadm5_principal_ent_rec)));
  arg.rec.mod_name = ((void *)0);
  if (!(mask & 2048))
    arg.rec.policy = ((void *)0);
  if (!(mask & 131072)) {
    arg.rec.n_key_data = 0;
    arg.rec.key_data = ((void *)0);
  }
  if (!(mask & 262144)) {
    arg.rec.n_tl_data = 0;
    arg.rec.tl_data = ((void *)0);
  }
  if (create_principal3_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_delete_principal(void * server_handle, krb5_principal principal) {
  dprinc_arg arg;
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
  if (principal == ((void *)0))
    return 22;
  arg.princ = principal;
  arg.api_version = handle->api_version;
  if (delete_principal_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_modify_principal(void * server_handle, kadm5_principal_ent_t princ, long mask) {
  mprinc_arg arg;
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
  memset(&arg, 0, (sizeof((arg))));
  arg.mask = mask;
  arg.api_version = handle->api_version;
  if (princ == ((void *)0))
    return 22;
  memcpy(&arg.rec, princ, (sizeof(kadm5_principal_ent_rec)));
  if (!(mask & 2048))
    arg.rec.policy = ((void *)0);
  if (!(mask & 131072)) {
    arg.rec.n_key_data = 0;
    arg.rec.key_data = ((void *)0);
  }
  if (!(mask & 262144)) {
    arg.rec.n_tl_data = 0;
    arg.rec.tl_data = ((void *)0);
  }
  arg.rec.mod_name = ((void *)0);
  if (modify_principal_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_get_principal(void * server_handle, krb5_principal princ, kadm5_principal_ent_t ent, long mask) {
  gprinc_arg arg;
  gprinc_ret r;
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
  if (princ == ((void *)0))
    return 22;
  arg.princ = princ;
  arg.mask = mask;
  arg.api_version = handle->api_version;
  memset(&r, 0, (sizeof(gprinc_ret)));
  if (get_principal_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  if (r.code == 0)
    memcpy(ent, &r.rec, (sizeof((r.rec))));
  return r.code;
}

c_fn kadm5_ret_t kadm5_get_principals(void * server_handle, char * exp, char * * * princs, int * count) {
  gprincs_arg arg;
  gprincs_ret r;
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
  if (princs == ((void *)0) || count == ((void *)0))
    return 22;
  arg.exp = exp;
  arg.api_version = handle->api_version;
  memset(&r, 0, (sizeof(gprincs_ret)));
  if (get_princs_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  if (r.code == 0) {
    *count = r.count;
    *princs = r.princs;
  } else {
    *count = 0;
    *princs = ((void *)0);
  }
  return r.code;
}

c_fn kadm5_ret_t kadm5_rename_principal(void * server_handle, krb5_principal source, krb5_principal dest) {
  rprinc_arg arg;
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
  arg.src = source;
  arg.dest = dest;
  arg.api_version = handle->api_version;
  if (source == ((void *)0) || dest == ((void *)0))
    return 22;
  if (rename_principal_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_chpass_principal(void * server_handle, krb5_principal princ, char * password) {
  chpass_arg arg;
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
  arg.princ = princ;
  arg.pass = password;
  arg.api_version = handle->api_version;
  if (princ == ((void *)0))
    return 22;
  if (chpass_principal_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_chpass_principal_3(void * server_handle, krb5_principal princ, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, char * password) {
  chpass3_arg arg;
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
  arg.princ = princ;
  arg.pass = password;
  arg.api_version = handle->api_version;
  arg.keepold = keepold;
  arg.n_ks_tuple = n_ks_tuple;
  arg.ks_tuple = ks_tuple;
  if (princ == ((void *)0))
    return 22;
  if (chpass_principal3_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_setkey_principal(void * server_handle, krb5_principal princ, krb5_keyblock * keyblocks, int n_keys) {
  setkey_arg arg;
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
  arg.princ = princ;
  arg.keyblocks = keyblocks;
  arg.n_keys = n_keys;
  arg.api_version = handle->api_version;
  if (princ == ((void *)0) || keyblocks == ((void *)0))
    return 22;
  if (setkey_principal_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_setkey_principal_3(void * server_handle, krb5_principal princ, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, krb5_keyblock * keyblocks, int n_keys) {
  setkey3_arg arg;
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
  arg.princ = princ;
  arg.keyblocks = keyblocks;
  arg.n_keys = n_keys;
  arg.api_version = handle->api_version;
  arg.keepold = keepold;
  arg.n_ks_tuple = n_ks_tuple;
  arg.ks_tuple = ks_tuple;
  if (princ == ((void *)0) || keyblocks == ((void *)0))
    return 22;
  if (setkey_principal3_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_setkey_principal_4(void * server_handle, krb5_principal princ, unsigned int keepold, kadm5_key_data * key_data, int n_key_data) {
  setkey4_arg arg;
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
  arg.api_version = handle->api_version;
  arg.princ = princ;
  arg.keepold = keepold;
  arg.key_data = key_data;
  arg.n_key_data = n_key_data;
  if (princ == ((void *)0) || key_data == ((void *)0) || n_key_data == 0)
    return 22;
  if (setkey_principal4_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_randkey_principal_3(void * server_handle, krb5_principal princ, unsigned int keepold, int n_ks_tuple, krb5_key_salt_tuple * ks_tuple, krb5_keyblock * * key, int * n_keys) {
  chrand3_arg arg;
  chrand_ret r;
  kadm5_server_handle_t handle = server_handle;
  int i;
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
  arg.princ = princ;
  arg.api_version = handle->api_version;
  arg.keepold = keepold;
  arg.n_ks_tuple = n_ks_tuple;
  arg.ks_tuple = ks_tuple;
  if (princ == ((void *)0))
    return 22;
  memset(&r, 0, (sizeof(chrand_ret)));
  if (chrand_principal3_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  if (n_keys)
    *n_keys = r.n_keys;
  if (key) {
    *key = r.keys;
  } else {
    for (i = 0; i < r.n_keys; i++)
      krb5_free_keyblock_contents(handle->context, &r.keys[i]);
    free(r.keys);
  }
  return r.code;
}

c_fn kadm5_ret_t kadm5_randkey_principal(void * server_handle, krb5_principal princ, krb5_keyblock * * key, int * n_keys) {
  chrand_arg arg;
  chrand_ret r;
  kadm5_server_handle_t handle = server_handle;
  int i;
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
  arg.princ = princ;
  arg.api_version = handle->api_version;
  if (princ == ((void *)0))
    return 22;
  memset(&r, 0, (sizeof(chrand_ret)));
  if (chrand_principal_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  if (n_keys)
    *n_keys = r.n_keys;
  if (key) {
    *key = r.keys;
  } else {
    for (i = 0; i < r.n_keys; i++)
      krb5_free_keyblock_contents(handle->context, &r.keys[i]);
    free(r.keys);
  }
  return r.code;
}

c_fn kadm5_ret_t kadm5_decrypt_key(void * server_handle, kadm5_principal_ent_t entry, krb5_int32 ktype, krb5_int32 stype, krb5_int32 kvno, krb5_keyblock * keyblock, krb5_keysalt * keysalt, int * kvnop) {
  return 22;
}

c_fn kadm5_ret_t kadm5_purgekeys(void * server_handle, krb5_principal princ, int keepkvno) {
  purgekeys_arg arg;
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
  arg.princ = princ;
  arg.keepkvno = keepkvno;
  arg.api_version = handle->api_version;
  if (princ == ((void *)0))
    return 22;
  if (purgekeys_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_get_strings(void * server_handle, krb5_principal principal, krb5_string_attr * * strings_out, int * count_out) {
  gstrings_arg arg;
  gstrings_ret r;
  kadm5_server_handle_t handle = server_handle;
  *strings_out = ((void *)0);
  *count_out = 0;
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
  if (principal == ((void *)0))
    return 22;
  arg.princ = principal;
  arg.api_version = handle->api_version;
  memset(&r, 0, (sizeof(gstrings_ret)));
  if (get_strings_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  if (r.code == 0) {
    *strings_out = r.strings;
    *count_out = r.count;
  }
  return r.code;
}

c_fn kadm5_ret_t kadm5_set_string(void * server_handle, krb5_principal principal, const char * key, const char * value) {
  sstring_arg arg;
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
  if (principal == ((void *)0) || key == ((void *)0))
    return 22;
  arg.princ = principal;
  arg.key = (char *)key;
  arg.value = (char *)value;
  arg.api_version = handle->api_version;
  if (set_string_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_fn kadm5_ret_t kadm5_get_principal_keys(void * server_handle, krb5_principal princ, krb5_kvno kvno, kadm5_key_data * * key_data, int * n_key_data) {
  getpkeys_arg arg;
  getpkeys_ret r;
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
  arg.api_version = handle->api_version;
  arg.princ = princ;
  arg.kvno = kvno;
  if (princ == ((void *)0) || key_data == ((void *)0) || n_key_data == 0)
    return 22;
  memset(&r, 0, (sizeof(getpkeys_ret)));
  if (get_principal_keys_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  if (r.code == 0) {
    *key_data = r.key_data;
    *n_key_data = r.n_key_data;
  }
  return r.code;
}

c_fn kadm5_ret_t kadm5_create_alias(void * server_handle, krb5_principal alias, krb5_principal target) {
  calias_arg arg;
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
  arg.alias = alias;
  arg.target = target;
  arg.api_version = handle->api_version;
  if (alias == ((void *)0) || target == ((void *)0))
    return 22;
  if (create_alias_2(&arg, &r, handle->clnt))
    do {
      return (43787528L);
    } while (0);
  return r.code;
}

c_tu_end sourceTU

end Krb5.LibKadm5Clnt.ClientPrincipal
