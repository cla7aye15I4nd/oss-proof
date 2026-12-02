import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKadm5Srv.SvrPolicy

open C99

c_tu_begin sourceTU "src/lib/kadm5/srv/svr_policy.c"


c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long size_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef int bool_t;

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

c_proto void krb5_clear_error_message(krb5_context ctx);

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

c_typedef struct _osa_policy_ent_t osa_policy_ent_rec;

c_typedef struct _osa_policy_ent_t * osa_policy_ent_t;

c_struct __krb5_key_salt_tuple {
  krb5_enctype ks_enctype;
  krb5_int32 ks_salttype;
};

c_typedef struct __krb5_key_salt_tuple krb5_key_salt_tuple;

c_proto krb5_error_code krb5_db_update_tl_data(krb5_context context, krb5_int16 * n_tl_datap, krb5_tl_data * * tl_datap, krb5_tl_data * new_tl_data);

c_proto krb5_error_code krb5_db_create_policy(krb5_context kcontext, osa_policy_ent_t policy);

c_proto krb5_error_code krb5_db_get_policy(krb5_context kcontext, char * name, osa_policy_ent_t * policy);

c_proto krb5_error_code krb5_db_put_policy(krb5_context kcontext, osa_policy_ent_t policy);

c_proto krb5_error_code krb5_db_delete_policy(krb5_context kcontext, char * policy);

c_proto void krb5_db_free_policy(krb5_context kcontext, osa_policy_ent_t policy);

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

c_proto kadm5_ret_t kadm5_free_policy_ent(void * server_handle, kadm5_policy_ent_t ent);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto krb5_error_code krb5_string_to_keysalts(const char * string, const char * tupleseps, const char * ksaltseps, krb5_boolean dups, krb5_key_salt_tuple * * ksaltp, krb5_int32 * nksaltp);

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

c_fn static kadm5_ret_t validate_allowed_keysalts(const char * allowed_keysalts) {
  kadm5_ret_t ret;
  krb5_key_salt_tuple * ks_tuple = ((void *)0);
  krb5_int32 n_ks_tuple = 0;
  if (strchr(allowed_keysalts, '\x09') != ((void *)0))
    return (43787578L);
  ret = krb5_string_to_keysalts(allowed_keysalts, ",", ((void *)0), 0, &ks_tuple, &n_ks_tuple);
  free(ks_tuple);
  if (ret == 22)
    return (43787578L);
  return ret;
}

c_fn kadm5_ret_t kadm5_create_policy(void * server_handle, kadm5_policy_ent_t entry, long mask) {
  kadm5_server_handle_t handle = server_handle;
  osa_policy_ent_rec pent;
  osa_policy_ent_rec * check_pol;
  int ret;
  char * p;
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
  krb5_clear_error_message(handle->context);
  if ((entry == (kadm5_policy_ent_t)((void *)0)) || (entry->policy == ((void *)0)))
    return 22;
  if (strlen(entry->policy) == 0)
    return (43787537L);
  if (!(mask & 2048) || (mask & ~(2048 | 16384 | 32768 | 65536 | 131072 | 262144 | 524288 | 1048576 | 2097152 | 4194304 | 8388608 | 16777216 | 33554432 | 67108864 | 134217728)))
    return (43787534L);
  if ((mask & 67108864) && entry->allowed_keysalts != ((void *)0)) {
    ret = validate_allowed_keysalts(entry->allowed_keysalts);
    if (ret)
      return ret;
  }
  ret = krb5_db_get_policy(handle->context, entry->policy, &check_pol);
  if (!ret) {
    krb5_db_free_policy(handle->context, check_pol);
    return (43787527L);
  } else
    if (ret != (-1780008443L)) {
      return ret;
    }
  memset(&pent, 0, (sizeof((pent))));
  pent.name = entry->policy;
  p = entry->policy;
  while (*p != '\x00') {
    if (*p < ' ' || *p > '~')
      return (43787537L);
    else
      p++;
  }
  if (!(mask & 16384))
    pent.pw_max_life = 0;
  else
    pent.pw_max_life = entry->pw_max_life;
  if (!(mask & 32768))
    pent.pw_min_life = 0;
  else {
    if ((mask & 16384)) {
      if (entry->pw_min_life > entry->pw_max_life && entry->pw_max_life != 0)
        return (43787541L);
    }
    pent.pw_min_life = entry->pw_min_life;
  }
  if (!(mask & 65536))
    pent.pw_min_length = 1;
  else {
    if (entry->pw_min_length < 1)
      return (43787536L);
    pent.pw_min_length = entry->pw_min_length;
  }
  if (!(mask & 131072))
    pent.pw_min_classes = 1;
  else {
    if (entry->pw_min_classes > 5 || entry->pw_min_classes < 1)
      return (43787535L);
    pent.pw_min_classes = entry->pw_min_classes;
  }
  if (!(mask & 262144))
    pent.pw_history_num = 1;
  else {
    if (entry->pw_history_num < 1)
      return (43787540L);
    else
      pent.pw_history_num = entry->pw_history_num;
  }
  if (handle->api_version >= (305420032 | 4)) {
    if (!(mask & 8388608))
      pent.attributes = 0;
    else
      pent.attributes = entry->attributes;
    if (!(mask & 16777216))
      pent.max_life = 0;
    else
      pent.max_life = entry->max_life;
    if (!(mask & 33554432))
      pent.max_renewable_life = 0;
    else
      pent.max_renewable_life = entry->max_renewable_life;
    if (!(mask & 67108864))
      pent.allowed_keysalts = 0;
    else
      pent.allowed_keysalts = entry->allowed_keysalts;
    if (!(mask & 134217728)) {
      pent.n_tl_data = 0;
      pent.tl_data = ((void *)0);
    } else {
      pent.n_tl_data = entry->n_tl_data;
      pent.tl_data = entry->tl_data;
    }
  }
  if (handle->api_version >= (305420032 | 3)) {
    if (!(mask & 1048576))
      pent.pw_max_fail = 0;
    else
      pent.pw_max_fail = entry->pw_max_fail;
    if (!(mask & 2097152))
      pent.pw_failcnt_interval = 0;
    else
      pent.pw_failcnt_interval = entry->pw_failcnt_interval;
    if (!(mask & 4194304))
      pent.pw_lockout_duration = 0;
    else
      pent.pw_lockout_duration = entry->pw_lockout_duration;
  }
  if ((ret = krb5_db_create_policy(handle->context, &pent)))
    return ret;
  else
    return 0;
}

c_fn kadm5_ret_t kadm5_delete_policy(void * server_handle, kadm5_policy_t name) {
  kadm5_server_handle_t handle = server_handle;
  osa_policy_ent_t entry;
  int ret;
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
  krb5_clear_error_message(handle->context);
  if (name == (kadm5_policy_t)((void *)0))
    return 22;
  if (strlen(name) == 0)
    return (43787537L);
  ret = krb5_db_get_policy(handle->context, name, &entry);
  if (ret == (-1780008443L))
    return (43787533L);
  else
    if (ret)
      return ret;
  krb5_db_free_policy(handle->context, entry);
  ret = krb5_db_delete_policy(handle->context, name);
  if (ret == (-1780008404L))
    ret = (43787547L);
  return (ret == 0) ? 0 : ret;
}

c_fn static int alloc_tl_data(krb5_int16 n_tl_data, krb5_tl_data * * tldp) {
  krb5_tl_data * * tlp = tldp;
  int i;
  for (i = 0; i < n_tl_data; i++) {
    *tlp = calloc(1, (sizeof(krb5_tl_data)));
    if (*tlp == ((void *)0))
      return 12;
    memset(*tlp, 0, (sizeof(krb5_tl_data)));
    tlp = &((*tlp)->tl_data_next);
  }
  return 0;
}

c_fn static kadm5_ret_t copy_tl_data(krb5_int16 n_tl_data, krb5_tl_data * tl_data, krb5_tl_data * * out) {
  kadm5_ret_t ret;
  krb5_tl_data * tl;
  krb5_tl_data * tl_new;
  if ((ret = alloc_tl_data(n_tl_data, out)))
    return ret;
  tl = tl_data;
  tl_new = *out;
  for (; tl; tl = tl->tl_data_next, tl_new = tl_new->tl_data_next) {
    tl_new->tl_data_contents = malloc(tl->tl_data_length);
    if (tl_new->tl_data_contents == ((void *)0))
      return 12;
    memcpy(tl_new->tl_data_contents, tl->tl_data_contents, tl->tl_data_length);
    tl_new->tl_data_type = tl->tl_data_type;
    tl_new->tl_data_length = tl->tl_data_length;
  }
  return 0;
}

c_fn kadm5_ret_t kadm5_modify_policy(void * server_handle, kadm5_policy_ent_t entry, long mask) {
  kadm5_server_handle_t handle = server_handle;
  krb5_tl_data * tl;
  osa_policy_ent_t p;
  int ret;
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
  krb5_clear_error_message(handle->context);
  if ((entry == (kadm5_policy_ent_t)((void *)0)) || (entry->policy == ((void *)0)))
    return 22;
  if (strlen(entry->policy) == 0)
    return (43787537L);
  if ((mask & 2048) || (mask & ~(2048 | 16384 | 32768 | 65536 | 131072 | 262144 | 524288 | 1048576 | 2097152 | 4194304 | 8388608 | 16777216 | 33554432 | 67108864 | 134217728)))
    return (43787534L);
  if ((mask & 67108864) && entry->allowed_keysalts != ((void *)0)) {
    ret = validate_allowed_keysalts(entry->allowed_keysalts);
    if (ret)
      return ret;
  }
  if ((mask & 134217728)) {
    tl = entry->tl_data;
    while (tl != ((void *)0)) {
      if (tl->tl_data_type < 256)
        return (43787567L);
      tl = tl->tl_data_next;
    }
  }
  ret = krb5_db_get_policy(handle->context, entry->policy, &p);
  if (ret == (-1780008443L))
    return (43787533L);
  else
    if (ret)
      return ret;
  if ((mask & 16384))
    p->pw_max_life = entry->pw_max_life;
  if ((mask & 32768)) {
    if (entry->pw_min_life > p->pw_max_life && p->pw_max_life != 0) {
      krb5_db_free_policy(handle->context, p);
      return (43787541L);
    }
    p->pw_min_life = entry->pw_min_life;
  }
  if ((mask & 65536)) {
    if (entry->pw_min_length < 1) {
      krb5_db_free_policy(handle->context, p);
      return (43787536L);
    }
    p->pw_min_length = entry->pw_min_length;
  }
  if ((mask & 131072)) {
    if (entry->pw_min_classes > 5 || entry->pw_min_classes < 1) {
      krb5_db_free_policy(handle->context, p);
      return (43787535L);
    }
    p->pw_min_classes = entry->pw_min_classes;
  }
  if ((mask & 262144)) {
    if (entry->pw_history_num < 1) {
      krb5_db_free_policy(handle->context, p);
      return (43787540L);
    }
    p->pw_history_num = entry->pw_history_num;
  }
  if (handle->api_version >= (305420032 | 3)) {
    if ((mask & 1048576))
      p->pw_max_fail = entry->pw_max_fail;
    if ((mask & 2097152))
      p->pw_failcnt_interval = entry->pw_failcnt_interval;
    if ((mask & 4194304))
      p->pw_lockout_duration = entry->pw_lockout_duration;
  }
  if (handle->api_version >= (305420032 | 4)) {
    if ((mask & 8388608))
      p->attributes = entry->attributes;
    if ((mask & 16777216))
      p->max_life = entry->max_life;
    if ((mask & 33554432))
      p->max_renewable_life = entry->max_renewable_life;
    if ((mask & 67108864)) {
      free(p->allowed_keysalts);
      p->allowed_keysalts = ((void *)0);
      if (entry->allowed_keysalts != ((void *)0)) {
        p->allowed_keysalts = strdup(entry->allowed_keysalts);
        if (p->allowed_keysalts == ((void *)0)) {
          ret = 12;
          goto cleanup;
        }
      }
    }
    if ((mask & 134217728)) {
      for (tl = entry->tl_data; tl != ((void *)0); tl = tl->tl_data_next) {
        ret = krb5_db_update_tl_data(handle->context, &p->n_tl_data, &p->tl_data, tl);
        if (ret)
          goto cleanup;
      }
    }
  }
  ret = krb5_db_put_policy(handle->context, p);
  cleanup:
  krb5_db_free_policy(handle->context, p);
  return ret;
}

c_fn kadm5_ret_t kadm5_get_policy(void * server_handle, kadm5_policy_t name, kadm5_policy_ent_t entry) {
  osa_policy_ent_t t;
  kadm5_ret_t ret;
  kadm5_server_handle_t handle = server_handle;
  memset(entry, 0, (sizeof((*entry))));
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
  krb5_clear_error_message(handle->context);
  if (name == (kadm5_policy_t)((void *)0))
    return 22;
  if (strlen(name) == 0)
    return (43787537L);
  ret = krb5_db_get_policy(handle->context, name, &t);
  if (ret == (-1780008443L))
    return (43787533L);
  else
    if (ret)
      return ret;
  if ((entry->policy = strdup(t->name)) == ((void *)0)) {
    ret = 12;
    goto cleanup;
  }
  entry->pw_min_life = t->pw_min_life;
  entry->pw_max_life = t->pw_max_life;
  entry->pw_min_length = t->pw_min_length;
  entry->pw_min_classes = t->pw_min_classes;
  entry->pw_history_num = t->pw_history_num;
  if (handle->api_version >= (305420032 | 3)) {
    entry->pw_max_fail = t->pw_max_fail;
    entry->pw_failcnt_interval = t->pw_failcnt_interval;
    entry->pw_lockout_duration = t->pw_lockout_duration;
  }
  if (handle->api_version >= (305420032 | 4)) {
    entry->attributes = t->attributes;
    entry->max_life = t->max_life;
    entry->max_renewable_life = t->max_renewable_life;
    if (t->allowed_keysalts) {
      entry->allowed_keysalts = strdup(t->allowed_keysalts);
      if (!entry->allowed_keysalts) {
        ret = 12;
        goto cleanup;
      }
    }
    ret = copy_tl_data(t->n_tl_data, t->tl_data, &entry->tl_data);
    if (ret)
      goto cleanup;
    entry->n_tl_data = t->n_tl_data;
  }
  ret = 0;
  cleanup:
  if (ret)
    kadm5_free_policy_ent(handle, entry);
  krb5_db_free_policy(handle->context, t);
  return ret;
}

c_tu_end sourceTU

end Krb5.LibKadm5Srv.SvrPolicy
