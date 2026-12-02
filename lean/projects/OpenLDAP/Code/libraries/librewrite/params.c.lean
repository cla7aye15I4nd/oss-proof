import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Params

open C99

c_tu_begin sourceTU "libraries/librewrite/params.c"

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_struct __pthread_rwlock_arch_t {
  unsigned int __readers;
  unsigned int __writers;
  unsigned int __wrphase_futex;
  unsigned int __writers_futex;
  unsigned int __pad3;
  unsigned int __pad4;
  int __cur_writer;
  int __shared;
  unsigned long __pad1;
  unsigned long __pad2;
  unsigned int __flags;
};

c_typedef union {
  struct __pthread_rwlock_arch_t __data;
  char __size[56];
  long __align;
} pthread_rwlock_t;

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void ber_memfree(void * p);

c_proto extern char * ber_strdup(const char * arg0);

c_fwd struct avlnode;

c_typedef struct avlnode Avlnode;

c_struct avlnode {
  void * avl_data;
  struct avlnode * avl_link[2];
  char avl_bits[2];
  signed char avl_bf;
};

c_typedef void (*AVL_FREE)(void *);

c_proto extern int ldap_avl_free(Avlnode * root, AVL_FREE dfree);

c_fwd struct rewrite_info;

c_proto extern int rewrite_param_set(struct rewrite_info * info, const char * name, const char * value);

c_proto extern int rewrite_param_get(struct rewrite_info * info, const char * name, struct berval * value);

c_proto extern int rewrite_param_destroy(struct rewrite_info * info);

c_typedef pthread_rwlock_t ldap_int_thread_rdwr_t;

c_typedef ldap_int_thread_rdwr_t ldap_pvt_thread_rdwr_t;

c_proto extern int ldap_pvt_thread_rdwr_rlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_runlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_wlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_wunlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_struct rewrite_var {
  char * lv_name;
  int lv_flags;
  struct berval lv_value;
};

c_struct rewrite_info {
  Avlnode * li_context;
  Avlnode * li_maps;
  Avlnode * li_params;
  Avlnode * li_cookies;
  int li_num_cookies;
  ldap_pvt_thread_rdwr_t li_params_mutex;
  ldap_pvt_thread_rdwr_t li_cookies_mutex;
  int li_state;
  int li_max_passes;
  int li_max_passes_per_rule;
  int li_rewrite_mode;
};

c_proto extern struct rewrite_var * rewrite_var_find(Avlnode * tree, const char * name);

c_proto extern struct rewrite_var * rewrite_var_insert_f(Avlnode * * tree, const char * name, const char * value, int flags);

c_fn int rewrite_param_set(struct rewrite_info * info, const char * name, const char * value) {
  struct rewrite_var * var;
  int rc = 0;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "params.c", 37, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (name != ((void *)0)) { } else __assert_fail("name != NULL", "params.c", 38, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((value != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (value != ((void *)0)) { } else __assert_fail("value != NULL", "params.c", 39, __PRETTY_FUNCTION__); }));
  ldap_pvt_thread_rdwr_wlock(&info->li_params_mutex);
  var = rewrite_var_find(info->li_params, name);
  if (var != ((void *)0)) {
    ((void)(sizeof(((var->lv_value.bv_val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (var->lv_value.bv_val != ((void *)0)) { } else __assert_fail("var->lv_value.bv_val != NULL", "params.c", 47, __PRETTY_FUNCTION__); }));
    ber_memfree(var->lv_value.bv_val);
    var->lv_value.bv_val = ber_strdup(value);
    var->lv_value.bv_len = strlen(value);
  } else {
    var = rewrite_var_insert_f((&info->li_params), (name), (value), 2 | 4 | 8);
  }
  if (var == ((void *)0) || var->lv_value.bv_val == ((void *)0)) {
    rc = 80;
  }
  ldap_pvt_thread_rdwr_wunlock(&info->li_params_mutex);
  return rc;
}

c_fn int rewrite_param_get(struct rewrite_info * info, const char * name, struct berval * value) {
  struct rewrite_var * var;
  int rc = 0;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "params.c", 80, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (name != ((void *)0)) { } else __assert_fail("name != NULL", "params.c", 81, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((value != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (value != ((void *)0)) { } else __assert_fail("value != NULL", "params.c", 82, __PRETTY_FUNCTION__); }));
  value->bv_val = ((void *)0);
  value->bv_len = 0;
  ldap_pvt_thread_rdwr_rlock(&info->li_params_mutex);
  var = rewrite_var_find(info->li_params, name);
  if (var != ((void *)0)) {
    value->bv_val = ber_strdup(var->lv_value.bv_val);
    value->bv_len = var->lv_value.bv_len;
  }
  if (var == ((void *)0) || value->bv_val == ((void *)0)) {
    rc = 80;
  }
  ldap_pvt_thread_rdwr_runlock(&info->li_params_mutex);
  return rc;
}

c_fn static void rewrite_param_free(void * tmp) {
  struct rewrite_var * var = (struct rewrite_var *)tmp;
  ((void)(sizeof(((var != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (var != ((void *)0)) { } else __assert_fail("var != NULL", "params.c", 114, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((var->lv_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (var->lv_name != ((void *)0)) { } else __assert_fail("var->lv_name != NULL", "params.c", 116, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((var->lv_value.bv_val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (var->lv_value.bv_val != ((void *)0)) { } else __assert_fail("var->lv_value.bv_val != NULL", "params.c", 117, __PRETTY_FUNCTION__); }));
  ber_memfree(var->lv_name);
  ber_memfree(var->lv_value.bv_val);
  ber_memfree(var);
}

c_fn int rewrite_param_destroy(struct rewrite_info * info) {
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "params.c", 132, __PRETTY_FUNCTION__); }));
  ldap_pvt_thread_rdwr_wlock(&info->li_params_mutex);
  ldap_avl_free(info->li_params, rewrite_param_free);
  info->li_params = ((void *)0);
  ldap_pvt_thread_rdwr_wunlock(&info->li_params_mutex);
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Params
