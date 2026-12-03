import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Info

open C99

c_tu_begin sourceTU "libraries/librewrite/info.c"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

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
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_typedef union {
  struct __pthread_rwlock_arch_t __data;
  char __size[56];
  long __align;
} pthread_rwlock_t;

c_typedef unsigned long __re_long_size_t;

c_typedef unsigned long reg_syntax_t;

c_fwd struct re_dfa_t;

c_struct re_pattern_buffer {
  struct re_dfa_t * __buffer;
  __re_long_size_t __allocated;
  __re_long_size_t __used;
  reg_syntax_t __syntax;
  char * __fastmap;
  unsigned char * __translate;
  size_t re_nsub;
  unsigned int __can_be_null : 1;
  unsigned int __regs_allocated : 2;
  unsigned int __fastmap_accurate : 1;
  unsigned int __no_sub : 1;
  unsigned int __not_bol : 1;
  unsigned int __not_eol : 1;
  unsigned int __newline_anchor : 1;
};

c_typedef struct re_pattern_buffer regex_t;

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memcalloc(ber_len_t n, ber_len_t s);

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

c_proto extern struct rewrite_info * rewrite_info_init(int mode);

c_proto extern int rewrite_info_delete(struct rewrite_info * * info);

c_proto extern int rewrite(struct rewrite_info * info, const char * rewriteContext, const char * string, char * * result);

c_proto extern int rewrite_session(struct rewrite_info * info, const char * rewriteContext, const char * string, const void * cookie, char * * result);

c_proto extern int rewrite_param_destroy(struct rewrite_info * info);

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef pthread_rwlock_t ldap_int_thread_rdwr_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_typedef ldap_int_thread_rdwr_t ldap_pvt_thread_rdwr_t;

c_proto extern int ldap_pvt_thread_rdwr_init(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_destroy(ldap_pvt_thread_rdwr_t * rdwrp);

c_struct rewrite_action {
  struct rewrite_action * la_next;
  int la_type;
  void * la_args;
};

c_fwd struct rewrite_subst;

c_struct rewrite_map {
  int lm_type;
  char * lm_name;
  void * lm_data;
  union {
    void * _lm_args;
    struct rewrite_subst * _lm_subst;
  } lm_union;
  ldap_pvt_thread_mutex_t lm_mutex;
};

c_struct rewrite_submatch {
  int ls_type;
  struct rewrite_map * ls_map;
  int ls_submatch;
};

c_struct rewrite_subst {
  size_t lt_subs_len;
  struct berval * lt_subs;
  int lt_num_submatch;
  struct rewrite_submatch * lt_submatch;
};

c_struct rewrite_rule {
  struct rewrite_rule * lr_next;
  struct rewrite_rule * lr_prev;
  char * lr_pattern;
  char * lr_subststring;
  char * lr_flagstring;
  regex_t lr_regex;
  struct rewrite_subst * lr_subst;
  int lr_flags;
  int lr_mode;
  int lr_max_passes;
  struct rewrite_action * lr_action;
};

c_struct rewrite_context {
  char * lc_name;
  struct rewrite_context * lc_alias;
  struct rewrite_rule * lc_rule;
};

c_struct rewrite_op {
  int lo_num_passes;
  int lo_depth;
  char * lo_result;
  Avlnode * lo_vars;
  const void * lo_cookie;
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

c_global extern struct rewrite_context * rewrite_int_curr_context;

c_proto extern void rewrite_builtin_map_free(void * map);

c_proto extern int rewrite_session_destroy(struct rewrite_info * info);

c_proto extern int rewrite_var_delete(Avlnode * tree);

c_proto extern struct rewrite_context * rewrite_context_find(struct rewrite_info * info, const char * rewriteContext);

c_proto extern struct rewrite_context * rewrite_context_create(struct rewrite_info * info, const char * rewriteContext);

c_proto extern int rewrite_context_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_context * context, const char * string, char * * result);

c_proto extern void rewrite_context_free(void * tmp);

c_global struct rewrite_context * rewrite_int_curr_context = ((void *)0);

c_fn struct rewrite_info * rewrite_info_init(int mode) {
  struct rewrite_info * info;
  struct rewrite_context * context;
  switch (mode) {
  case 16:
  case 17:
  case 18:
  case 19:
    break;
  default:
    mode = 19;
  break;
  }
  rewrite_int_curr_context = ((void *)0);
  info = ber_memcalloc((sizeof(struct rewrite_info)), 1);
  if (info == ((void *)0)) {
    return ((void *)0);
  }
  info->li_state = 0;
  info->li_max_passes = 100;
  info->li_max_passes_per_rule = 100;
  info->li_rewrite_mode = mode;
  context = rewrite_context_create(info, "default");
  if (context == ((void *)0)) {
    ber_memfree(info);
    return ((void *)0);
  }
  if (ldap_pvt_thread_rdwr_init(&info->li_cookies_mutex)) {
    ldap_avl_free(info->li_context, rewrite_context_free);
    ber_memfree(info);
    return ((void *)0);
  }
  if (ldap_pvt_thread_rdwr_init(&info->li_params_mutex)) {
    ldap_pvt_thread_rdwr_destroy(&info->li_cookies_mutex);
    ldap_avl_free(info->li_context, rewrite_context_free);
    ber_memfree(info);
    return ((void *)0);
  }
  return info;
}

c_fn int rewrite_info_delete(struct rewrite_info * * pinfo) {
  struct rewrite_info * info;
  ((void)(sizeof(((pinfo != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (pinfo != ((void *)0)) { } else __assert_fail("pinfo != NULL", "info.c", 109, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*pinfo != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*pinfo != ((void *)0)) { } else __assert_fail("*pinfo != NULL", "info.c", 110, __PRETTY_FUNCTION__); }));
  info = *pinfo;
  if (rewrite_int_curr_context != ((void *)0) && (rewrite_int_curr_context->lc_name == ((void *)0) || rewrite_context_find(info, rewrite_int_curr_context->lc_name) == rewrite_int_curr_context)) {
    rewrite_int_curr_context = ((void *)0);
  }
  if (info->li_context) {
    ldap_avl_free(info->li_context, rewrite_context_free);
  }
  info->li_context = ((void *)0);
  if (info->li_maps) {
    ldap_avl_free(info->li_maps, rewrite_builtin_map_free);
  }
  info->li_maps = ((void *)0);
  rewrite_session_destroy(info);
  ldap_pvt_thread_rdwr_destroy(&info->li_cookies_mutex);
  rewrite_param_destroy(info);
  ldap_pvt_thread_rdwr_destroy(&info->li_params_mutex);
  ber_memfree(info);
  *pinfo = ((void *)0);
  return 0;
}

c_fn int rewrite(struct rewrite_info * info, const char * rewriteContext, const char * string, char * * result) {
  return rewrite_session(info, rewriteContext, string, ((void *)0), result);
}

c_fn int rewrite_session(struct rewrite_info * info, const char * rewriteContext, const char * string, const void * cookie, char * * result) {
  struct rewrite_context * context;
  struct rewrite_op op = { 0, 0, ((void *)0), ((void *)0), ((void *)0) };
  int rc;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "info.c", 189, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rewriteContext != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rewriteContext != ((void *)0)) { } else __assert_fail("rewriteContext != NULL", "info.c", 190, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((string != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (string != ((void *)0)) { } else __assert_fail("string != NULL", "info.c", 191, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((result != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (result != ((void *)0)) { } else __assert_fail("result != NULL", "info.c", 192, __PRETTY_FUNCTION__); }));
  *result = ((void *)0);
  op.lo_cookie = cookie;
  if (info->li_state != 1) {
    rc = (0);
    goto rc_return;
  }
  context = rewrite_context_find(info, rewriteContext);
  if (context == ((void *)0)) {
    switch (info->li_rewrite_mode) {
    case 16:
      rc = (-1);
    goto rc_return;
    case 17:
      rc = (0);
    goto rc_return;
    case 18:
      *result = ber_strdup(string);
    rc = (*result != ((void *)0)) ? (0) : (-1);
    goto rc_return;
    case 19:
      context = rewrite_context_find(info, "default");
    break;
    }
  }
  rc = rewrite_context_apply(info, &op, context, string, result);
  ((void)(sizeof(((op.lo_depth == 0) ? 1 : 0))), __c_stmt_expr({ if (op.lo_depth == 0) { } else __assert_fail("op.lo_depth == 0", "info.c", 248, __PRETTY_FUNCTION__); }));
  switch (rc) {
  case (0):
  case (-2):
    rc = (0);
  break;
  case (-3):
  case (-1):
    if (*result != ((void *)0)) {
      if (*result != string) {
        ber_memfree(*result);
      }
      *result = ((void *)0);
    }
  default:
    break;
  }
  rc_return:
  ;
  if (op.lo_vars) {
    rewrite_var_delete(op.lo_vars);
  }
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Info
