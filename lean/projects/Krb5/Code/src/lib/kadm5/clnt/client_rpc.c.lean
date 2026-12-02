import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Clnt.ClientRpc

open C99

c_tu_begin sourceTU "src/lib/kadm5/clnt/client_rpc.c"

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

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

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

c_struct _kadm5_key_data {
  krb5_kvno kvno;
  krb5_keyblock key;
  krb5_keysalt salt;
};

c_typedef struct _kadm5_key_data kadm5_key_data;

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

c_struct getprivs_ret {
  krb5_ui_4 api_version;
  kadm5_ret_t code;
  long privs;
};

c_typedef struct getprivs_ret getprivs_ret;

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

c_proto extern enum clnt_stat create_policy_2(cpol_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat delete_policy_2(dpol_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat modify_policy_2(mpol_arg * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_policy_2(gpol_arg * arg0, gpol_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_privs_2(void * arg0, getprivs_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat init_2(void * arg0, generic_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_princs_2(gprincs_arg * arg0, gprincs_ret * arg1, CLIENT * arg2);

c_proto extern enum clnt_stat get_pols_2(gpols_arg * arg0, gpols_ret * arg1, CLIENT * arg2);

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

c_proto bool_t xdr_cprinc_arg(XDR * xdrs, cprinc_arg * objp);

c_proto bool_t xdr_cprinc3_arg(XDR * xdrs, cprinc3_arg * objp);

c_proto bool_t xdr_generic_ret(XDR * xdrs, generic_ret * objp);

c_proto bool_t xdr_dprinc_arg(XDR * xdrs, dprinc_arg * objp);

c_proto bool_t xdr_mprinc_arg(XDR * xdrs, mprinc_arg * objp);

c_proto bool_t xdr_rprinc_arg(XDR * xdrs, rprinc_arg * objp);

c_proto bool_t xdr_chpass_arg(XDR * xdrs, chpass_arg * objp);

c_proto bool_t xdr_chpass3_arg(XDR * xdrs, chpass3_arg * objp);

c_proto bool_t xdr_setkey_arg(XDR * xdrs, setkey_arg * objp);

c_proto bool_t xdr_setkey3_arg(XDR * xdrs, setkey3_arg * objp);

c_proto bool_t xdr_setkey4_arg(XDR * xdrs, setkey4_arg * objp);

c_proto bool_t xdr_chrand_arg(XDR * xdrs, chrand_arg * objp);

c_proto bool_t xdr_chrand3_arg(XDR * xdrs, chrand3_arg * objp);

c_proto bool_t xdr_chrand_ret(XDR * xdrs, chrand_ret * objp);

c_proto bool_t xdr_gprinc_arg(XDR * xdrs, gprinc_arg * objp);

c_proto bool_t xdr_gprinc_ret(XDR * xdrs, gprinc_ret * objp);

c_proto bool_t xdr_gprincs_arg(XDR * xdrs, gprincs_arg * objp);

c_proto bool_t xdr_gprincs_ret(XDR * xdrs, gprincs_ret * objp);

c_proto bool_t xdr_cpol_arg(XDR * xdrs, cpol_arg * objp);

c_proto bool_t xdr_dpol_arg(XDR * xdrs, dpol_arg * objp);

c_proto bool_t xdr_mpol_arg(XDR * xdrs, mpol_arg * objp);

c_proto bool_t xdr_gpol_arg(XDR * xdrs, gpol_arg * objp);

c_proto bool_t xdr_gpol_ret(XDR * xdrs, gpol_ret * objp);

c_proto bool_t xdr_gpols_arg(XDR * xdrs, gpols_arg * objp);

c_proto bool_t xdr_gpols_ret(XDR * xdrs, gpols_ret * objp);

c_proto bool_t xdr_getprivs_ret(XDR * xdrs, getprivs_ret * objp);

c_proto bool_t xdr_purgekeys_arg(XDR * xdrs, purgekeys_arg * objp);

c_proto bool_t xdr_gstrings_arg(XDR * xdrs, gstrings_arg * objp);

c_proto bool_t xdr_gstrings_ret(XDR * xdrs, gstrings_ret * objp);

c_proto bool_t xdr_sstring_arg(XDR * xdrs, sstring_arg * objp);

c_proto bool_t xdr_getpkeys_arg(XDR * xdrs, getpkeys_arg * objp);

c_proto bool_t xdr_getpkeys_ret(XDR * xdrs, getpkeys_ret * objp);

c_proto bool_t xdr_calias_arg(XDR * xdrs, calias_arg * objp);

c_global static struct timeval TIMEOUT = { 25, 0 };

c_fn enum clnt_stat create_principal_2(cprinc_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 1, (xdrproc_t)xdr_cprinc_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat create_principal3_2(cprinc3_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 18, (xdrproc_t)xdr_cprinc3_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat delete_principal_2(dprinc_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 2, (xdrproc_t)xdr_dprinc_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat modify_principal_2(mprinc_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 3, (xdrproc_t)xdr_mprinc_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat rename_principal_2(rprinc_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 4, (xdrproc_t)xdr_rprinc_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat get_principal_2(gprinc_arg * argp, gprinc_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 5, (xdrproc_t)xdr_gprinc_arg, (caddr_t)argp, (xdrproc_t)xdr_gprinc_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat get_princs_2(gprincs_arg * argp, gprincs_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 14, (xdrproc_t)xdr_gprincs_arg, (caddr_t)argp, (xdrproc_t)xdr_gprincs_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat chpass_principal_2(chpass_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 6, (xdrproc_t)xdr_chpass_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat chpass_principal3_2(chpass3_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 19, (xdrproc_t)xdr_chpass3_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat setkey_principal_2(setkey_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 16, (xdrproc_t)xdr_setkey_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat setkey_principal3_2(setkey3_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 21, (xdrproc_t)xdr_setkey3_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat setkey_principal4_2(setkey4_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 25, (xdrproc_t)xdr_setkey4_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat chrand_principal_2(chrand_arg * argp, chrand_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 7, (xdrproc_t)xdr_chrand_arg, (caddr_t)argp, (xdrproc_t)xdr_chrand_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat chrand_principal3_2(chrand3_arg * argp, chrand_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 20, (xdrproc_t)xdr_chrand3_arg, (caddr_t)argp, (xdrproc_t)xdr_chrand_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat create_policy_2(cpol_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 8, (xdrproc_t)xdr_cpol_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat delete_policy_2(dpol_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 9, (xdrproc_t)xdr_dpol_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat modify_policy_2(mpol_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 10, (xdrproc_t)xdr_mpol_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat get_policy_2(gpol_arg * argp, gpol_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 11, (xdrproc_t)xdr_gpol_arg, (caddr_t)argp, (xdrproc_t)xdr_gpol_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat get_pols_2(gpols_arg * argp, gpols_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 15, (xdrproc_t)xdr_gpols_arg, (caddr_t)argp, (xdrproc_t)xdr_gpols_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat get_privs_2(void * argp, getprivs_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 12, (xdrproc_t)gssrpc_xdr_u_int32, (caddr_t)argp, (xdrproc_t)xdr_getprivs_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat init_2(void * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 13, (xdrproc_t)gssrpc_xdr_u_int32, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat purgekeys_2(purgekeys_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 22, (xdrproc_t)xdr_purgekeys_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat get_strings_2(gstrings_arg * argp, gstrings_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 23, (xdrproc_t)xdr_gstrings_arg, (caddr_t)argp, (xdrproc_t)xdr_gstrings_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat set_string_2(sstring_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 24, (xdrproc_t)xdr_sstring_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat get_principal_keys_2(getpkeys_arg * argp, getpkeys_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 26, (xdrproc_t)xdr_getpkeys_arg, (caddr_t)argp, (xdrproc_t)xdr_getpkeys_ret, (caddr_t)res, TIMEOUT));
}

c_fn enum clnt_stat create_alias_2(calias_arg * argp, generic_ret * res, CLIENT * clnt) {
  return ((*(clnt)->cl_ops->cl_call)(clnt, 27, (xdrproc_t)xdr_calias_arg, (caddr_t)argp, (xdrproc_t)xdr_generic_ret, (caddr_t)res, TIMEOUT));
}

c_tu_end sourceTU

end Krb5.LibKadm5Clnt.ClientRpc
