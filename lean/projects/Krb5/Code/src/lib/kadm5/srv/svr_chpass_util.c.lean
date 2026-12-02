import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Srv.SvrChpassUtil

open C99

c_tu_begin sourceTU "src/lib/kadm5/srv/svr_chpass_util.c"

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

c_typedef int bool_t;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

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

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_typedef long kadm5_ret_t;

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

c_proto kadm5_ret_t kadm5_chpass_principal_util(void * server_handle, krb5_principal princ, char * new_pw, char * * ret_pw, char * msg_ret, unsigned int msg_len);

c_proto kadm5_ret_t _kadm5_chpass_principal_util(void * server_handle, void * lhandle, krb5_principal princ, char * new_pw, char * * ret_pw, char * msg_ret, unsigned int msg_len);

c_fwd struct pwqual_handle_st;

c_typedef struct pwqual_handle_st * pwqual_handle;

c_fwd struct kadm5_hook_handle_st;

c_typedef struct kadm5_hook_handle_st * kadm5_hook_handle;

c_struct _kadm5_server_handle_t {
  krb5_ui_4 magic_number;
  krb5_ui_4 struct_version;
  krb5_ui_4 api_version;
  krb5_context context;
  krb5_principal current_caller;
  kadm5_config_params params;
  struct _kadm5_server_handle_t * lhandle;
  char * * db_args;
  pwqual_handle * qual_handles;
  kadm5_hook_handle * hook_handles;
};

c_typedef struct _kadm5_server_handle_t * kadm5_server_handle_t;

c_fn kadm5_ret_t kadm5_chpass_principal_util(void * server_handle, krb5_principal princ, char * new_pw, char * * ret_pw, char * msg_ret, unsigned int msg_len) {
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
        return (43787557L);
      if (srvr->api_version > (305420032 | 4))
        return (43787559L);
    }
    ;
  }
  {
    kadm5_server_handle_t srvr = (kadm5_server_handle_t)server_handle;
    if (!srvr->current_caller)
      return (43787551L);
    if (!srvr->lhandle)
      return (43787551L);
  }
  ;
  return _kadm5_chpass_principal_util(handle, handle->lhandle, princ, new_pw, ret_pw, msg_ret, msg_len);
}

c_tu_end sourceTU

end Krb5.LibKadm5Srv.SvrChpassUtil
