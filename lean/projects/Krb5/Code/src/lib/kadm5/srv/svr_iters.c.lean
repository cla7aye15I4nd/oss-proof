import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Srv.SvrIters

open C99

c_tu_begin sourceTU "src/lib/kadm5/srv/svr_iters.c"


c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long size_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef int bool_t;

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

c_typedef const krb5_principal_data * krb5_const_principal;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_proto krb5_error_code krb5_unparse_name(krb5_context context, krb5_const_principal principal, char * * name);

c_struct _krb5_tl_data {
  struct _krb5_tl_data * tl_data_next;
  krb5_int16 tl_data_type;
  krb5_ui_2 tl_data_length;
  krb5_octet * tl_data_contents;
};

c_typedef struct _krb5_tl_data krb5_tl_data;

c_struct _osa_policy_ent_t {
  int version;
  char * name;
  krb5_ui_4 pw_min_life;
  krb5_ui_4 pw_max_life;
  krb5_ui_4 pw_min_length;
  krb5_ui_4 pw_min_classes;
  krb5_ui_4 pw_history_num;
  krb5_ui_4 policy_refcnt;
  krb5_ui_4 pw_max_fail;
  krb5_ui_4 pw_failcnt_interval;
  krb5_ui_4 pw_lockout_duration;
  krb5_ui_4 attributes;
  krb5_ui_4 max_life;
  krb5_ui_4 max_renewable_life;
  char * allowed_keysalts;
  krb5_int16 n_tl_data;
  krb5_tl_data * tl_data;
};

c_typedef struct _osa_policy_ent_t * osa_policy_ent_t;

c_typedef void (*osa_adb_iter_policy_func)(void *, osa_policy_ent_t);

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_proto krb5_error_code krb5_db_iter_policy(krb5_context kcontext, char * match_entry, osa_adb_iter_policy_func func, void * data);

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

c_proto kadm5_ret_t kadm5_get_principals(void * server_handle, char * exp, char * * * princs, int * count);

c_proto kadm5_ret_t kadm5_get_policies(void * server_handle, char * exp, char * * * pols, int * count);

c_typedef unsigned long __re_long_size_t;

c_typedef unsigned long reg_syntax_t;

c_fwd struct re_dfa_t;

c_struct re_pattern_buffer {
  struct re_dfa_t * buffer;
  __re_long_size_t allocated;
  __re_long_size_t used;
  reg_syntax_t syntax;
  char * fastmap;
  unsigned char * translate;
  size_t re_nsub;
  unsigned int can_be_null : 1;
  unsigned int regs_allocated : 2;
  unsigned int fastmap_accurate : 1;
  unsigned int no_sub : 1;
  unsigned int not_bol : 1;
  unsigned int not_eol : 1;
  unsigned int newline_anchor : 1;
};

c_typedef struct re_pattern_buffer regex_t;

c_typedef int regoff_t;

c_typedef struct {
  regoff_t rm_so;
  regoff_t rm_eo;
} regmatch_t;

c_proto extern int regcomp(regex_t * __preg, const char * __pattern, int __cflags);

c_proto extern int regexec(const regex_t * __preg, const char * __String, size_t __nmatch, regmatch_t * __pmatch, int __eflags);

c_proto extern void regfree(regex_t * __preg);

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

c_proto krb5_error_code kdb_iter_entry(kadm5_server_handle_t handle, char * match_entry, void (*iter_fct)(void *, krb5_principal), void * data);

c_struct iter_data {
  krb5_context context;
  char * * names;
  int n_names;
  int sz_names;
  unsigned int malloc_failed;
  char * exp;
  regex_t preg;
};

c_fn static kadm5_ret_t glob_to_regexp(char * glob, char * realm, char * * regexp) {
  int append_realm;
  char * p;
  if (*glob != '\x00' && glob[strlen(glob) - 1] == '\x5c')
    return 22;
  append_realm = (realm != ((void *)0)) && (strchr(glob, '@') == ((void *)0));
  p = (char *)malloc(strlen(glob) * 2 + 3 + (append_realm ? 3 : 0));
  if (p == ((void *)0))
    return 12;
  *regexp = p;
  *p++ = '^';
  while (*glob) {
    switch (*glob) {
    case '?':
      *p++ = '.';
    break;
    case '*':
      *p++ = '.';
    *p++ = '*';
    break;
    case '.':
    case '^':
    case '$':
      *p++ = '\x5c';
    *p++ = *glob;
    break;
    case '\x5c':
      *p++ = '\x5c';
    *p++ = *++glob;
    break;
    default:
      *p++ = *glob;
    break;
    }
    glob++;
  }
  if (append_realm) {
    *p++ = '@';
    *p++ = '.';
    *p++ = '*';
  }
  *p++ = '$';
  *p++ = '\x00';
  return 0;
}

c_fn static void get_either_iter(struct iter_data * data, char * name) {
  int match;
  match = (regexec(&data->preg, name, 0, ((void *)0), 0) == 0);
  if (match) {
    if (data->n_names == data->sz_names) {
      int new_sz = data->sz_names * 2;
      char * * new_names = realloc(data->names, new_sz * (sizeof(char *)));
      if (new_names) {
        data->names = new_names;
        data->sz_names = new_sz;
      } else {
        data->malloc_failed = 1;
        free(name);
        return;
      }
    }
    data->names[data->n_names++] = name;
  } else
    free(name);
}

c_fn static void get_pols_iter(void * data, osa_policy_ent_t entry) {
  char * name;
  if ((name = strdup(entry->name)) == ((void *)0))
    return;
  get_either_iter(data, name);
}

c_fn static void get_princs_iter(void * data, krb5_principal princ) {
  struct iter_data * id = (struct iter_data *)data;
  char * name;
  if (krb5_unparse_name(id->context, princ, &name) != 0)
    return;
  get_either_iter(data, name);
}

c_fn static kadm5_ret_t kadm5_get_either(int princ, void * server_handle, char * exp, char * * * princs, int * count) {
  struct iter_data data;
  char * regexp = ((void *)0);
  int i;
  int ret;
  kadm5_server_handle_t handle = server_handle;
  *princs = ((void *)0);
  *count = 0;
  if (exp == ((void *)0))
    exp = "*";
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
  if ((ret = glob_to_regexp(exp, princ ? handle->params.realm : ((void *)0), &regexp)) != 0)
    return ret;
  if (regcomp(&data.preg, regexp, (1 << 3)) != 0) {
    free(regexp);
    return 22;
  }
  data.n_names = 0;
  data.sz_names = 10;
  data.malloc_failed = 0;
  data.names = malloc((sizeof(char *)) * data.sz_names);
  if (data.names == ((void *)0)) {
    free(regexp);
    return 12;
  }
  if (princ) {
    data.context = handle->context;
    ret = kdb_iter_entry(handle, exp, get_princs_iter, (void *)&data);
  } else {
    ret = krb5_db_iter_policy(handle->context, exp, get_pols_iter, (void *)&data);
  }
  free(regexp);
  regfree(&data.preg);
  if (!ret && data.malloc_failed)
    ret = 12;
  if (ret) {
    for (i = 0; i < data.n_names; i++)
      free(data.names[i]);
    free(data.names);
    return ret;
  }
  *princs = data.names;
  *count = data.n_names;
  return 0;
}

c_fn kadm5_ret_t kadm5_get_principals(void * server_handle, char * exp, char * * * princs, int * count) {
  return kadm5_get_either(1, server_handle, exp, princs, count);
}

c_fn kadm5_ret_t kadm5_get_policies(void * server_handle, char * exp, char * * * pols, int * count) {
  return kadm5_get_either(0, server_handle, exp, pols, count);
}

c_tu_end sourceTU

end Krb5.LibKadm5Srv.SvrIters
