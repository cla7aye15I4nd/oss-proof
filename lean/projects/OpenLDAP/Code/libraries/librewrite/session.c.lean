import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Session

open C99

c_tu_begin sourceTU "libraries/librewrite/session.c"

c_typedef char * __caddr_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef __caddr_t caddr_t;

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

c_typedef int (*AVL_CMP)(const void *, const void *);

c_typedef int (*AVL_DUP)(void *, void *);

c_typedef void (*AVL_FREE)(void *);

c_proto extern int ldap_avl_free(Avlnode * root, AVL_FREE dfree);

c_proto extern int ldap_avl_insert(Avlnode * * arg0, void * arg1, AVL_CMP arg2, AVL_DUP arg3);

c_proto extern void * ldap_avl_delete(Avlnode * * arg0, void * arg1, AVL_CMP arg2);

c_proto extern void * ldap_avl_find(Avlnode * arg0, const void * arg1, AVL_CMP arg2);

c_fwd struct rewrite_info;

c_fwd struct rewrite_session;

c_proto extern struct rewrite_session * rewrite_session_init(struct rewrite_info * info, const void * cookie);

c_proto extern int rewrite_session_var_set_f(struct rewrite_info * info, const void * cookie, const char * name, const char * value, int flags);

c_proto extern int rewrite_session_delete(struct rewrite_info * info, const void * cookie);

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef pthread_rwlock_t ldap_int_thread_rdwr_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_typedef ldap_int_thread_rdwr_t ldap_pvt_thread_rdwr_t;

c_proto extern int ldap_pvt_thread_mutex_init(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_destroy(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_rdwr_init(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_destroy(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_rlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_runlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_wlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_proto extern int ldap_pvt_thread_rdwr_wunlock(ldap_pvt_thread_rdwr_t * rdwrp);

c_struct rewrite_session {
  void * ls_cookie;
  Avlnode * ls_vars;
  ldap_pvt_thread_rdwr_t ls_vars_mutex;
  ldap_pvt_thread_mutex_t ls_mutex;
  int ls_count;
};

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

c_proto extern struct rewrite_session * rewrite_session_find(struct rewrite_info * info, const void * cookie);

c_proto extern int rewrite_session_var_get(struct rewrite_info * info, const void * cookie, const char * name, struct berval * val);

c_proto extern int rewrite_session_destroy(struct rewrite_info * info);

c_proto extern struct rewrite_var * rewrite_var_find(Avlnode * tree, const char * name);

c_proto extern int rewrite_var_replace(struct rewrite_var * var, const char * value, int flags);

c_proto extern struct rewrite_var * rewrite_var_insert_f(Avlnode * * tree, const char * name, const char * value, int flags);

c_proto extern int rewrite_var_delete(Avlnode * tree);

c_fn static int rewrite_cookie_cmp(const void * c1, const void * c2) {
  const struct rewrite_session * s1;
  const struct rewrite_session * s2;
  s1 = (const struct rewrite_session *)c1;
  s2 = (const struct rewrite_session *)c2;
  ((void)(sizeof(((s1 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s1 != ((void *)0)) { } else __assert_fail("s1 != NULL", "session.c", 38, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((s2 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s2 != ((void *)0)) { } else __assert_fail("s2 != NULL", "session.c", 39, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((s1->ls_cookie != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s1->ls_cookie != ((void *)0)) { } else __assert_fail("s1->ls_cookie != NULL", "session.c", 40, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((s2->ls_cookie != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s2->ls_cookie != ((void *)0)) { } else __assert_fail("s2->ls_cookie != NULL", "session.c", 41, __PRETTY_FUNCTION__); }));
  return ((s1->ls_cookie < s2->ls_cookie) ? -1 : ((s1->ls_cookie > s2->ls_cookie) ? 1 : 0));
}

c_fn static int rewrite_cookie_dup(void * c1, void * c2) {
  struct rewrite_session * s1;
  struct rewrite_session * s2;
  s1 = (struct rewrite_session *)c1;
  s2 = (struct rewrite_session *)c2;
  ((void)(sizeof(((s1 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s1 != ((void *)0)) { } else __assert_fail("s1 != NULL", "session.c", 61, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((s2 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s2 != ((void *)0)) { } else __assert_fail("s2 != NULL", "session.c", 62, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((s1->ls_cookie != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s1->ls_cookie != ((void *)0)) { } else __assert_fail("s1->ls_cookie != NULL", "session.c", 63, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((s2->ls_cookie != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s2->ls_cookie != ((void *)0)) { } else __assert_fail("s2->ls_cookie != NULL", "session.c", 64, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((s1->ls_cookie != s2->ls_cookie) ? 1 : 0))), __c_stmt_expr({ if (s1->ls_cookie != s2->ls_cookie) { } else __assert_fail("s1->ls_cookie != s2->ls_cookie", "session.c", 66, __PRETTY_FUNCTION__); }));
  return ((s1->ls_cookie == s2->ls_cookie) ? -1 : 0);
}

c_fn struct rewrite_session * rewrite_session_init(struct rewrite_info * info, const void * cookie) {
  struct rewrite_session * session;
  struct rewrite_session tmp;
  int rc;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "session.c", 83, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((cookie != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (cookie != ((void *)0)) { } else __assert_fail("cookie != NULL", "session.c", 84, __PRETTY_FUNCTION__); }));
  ldap_pvt_thread_rdwr_wlock(&info->li_cookies_mutex);
  tmp.ls_cookie = (void *)cookie;
  session = (struct rewrite_session *)ldap_avl_find(info->li_cookies, (caddr_t)&tmp, rewrite_cookie_cmp);
  if (session) {
    session->ls_count++;
    ldap_pvt_thread_rdwr_wunlock(&info->li_cookies_mutex);
    return session;
  }
  session = ber_memcalloc((sizeof(struct rewrite_session)), 1);
  if (session == ((void *)0)) {
    ldap_pvt_thread_rdwr_wunlock(&info->li_cookies_mutex);
    return ((void *)0);
  }
  session->ls_cookie = (void *)cookie;
  session->ls_count = 1;
  if (ldap_pvt_thread_mutex_init(&session->ls_mutex)) {
    ber_memfree(session);
    ldap_pvt_thread_rdwr_wunlock(&info->li_cookies_mutex);
    return ((void *)0);
  }
  if (ldap_pvt_thread_rdwr_init(&session->ls_vars_mutex)) {
    ldap_pvt_thread_mutex_destroy(&session->ls_mutex);
    ber_memfree(session);
    ldap_pvt_thread_rdwr_wunlock(&info->li_cookies_mutex);
    return ((void *)0);
  }
  rc = ldap_avl_insert(&info->li_cookies, (caddr_t)session, rewrite_cookie_cmp, rewrite_cookie_dup);
  info->li_num_cookies++;
  ldap_pvt_thread_rdwr_wunlock(&info->li_cookies_mutex);
  if (rc != 0) {
    ldap_pvt_thread_rdwr_destroy(&session->ls_vars_mutex);
    ldap_pvt_thread_mutex_destroy(&session->ls_mutex);
    ber_memfree(session);
    return ((void *)0);
  }
  return session;
}

c_fn struct rewrite_session * rewrite_session_find(struct rewrite_info * info, const void * cookie) {
  struct rewrite_session * session;
  struct rewrite_session tmp;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "session.c", 157, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((cookie != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (cookie != ((void *)0)) { } else __assert_fail("cookie != NULL", "session.c", 158, __PRETTY_FUNCTION__); }));
  tmp.ls_cookie = (void *)cookie;
  ldap_pvt_thread_rdwr_rlock(&info->li_cookies_mutex);
  session = (struct rewrite_session *)ldap_avl_find(info->li_cookies, (caddr_t)&tmp, rewrite_cookie_cmp);
  if (session) {
    ldap_pvt_thread_mutex_lock(&session->ls_mutex);
    session->ls_count++;
  }
  ldap_pvt_thread_rdwr_runlock(&info->li_cookies_mutex);
  return session;
}

c_fn void rewrite_session_return(struct rewrite_info * info, struct rewrite_session * session) {
  ((void)(sizeof(((session != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (session != ((void *)0)) { } else __assert_fail("session != NULL", "session.c", 186, __PRETTY_FUNCTION__); }));
  session->ls_count.-;
  ldap_pvt_thread_mutex_unlock(&session->ls_mutex);
}

c_fn int rewrite_session_var_set_f(struct rewrite_info * info, const void * cookie, const char * name, const char * value, int flags) {
  struct rewrite_session * session;
  struct rewrite_var * var;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "session.c", 208, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((cookie != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (cookie != ((void *)0)) { } else __assert_fail("cookie != NULL", "session.c", 209, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (name != ((void *)0)) { } else __assert_fail("name != NULL", "session.c", 210, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((value != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (value != ((void *)0)) { } else __assert_fail("value != NULL", "session.c", 211, __PRETTY_FUNCTION__); }));
  session = rewrite_session_find(info, cookie);
  if (session == ((void *)0)) {
    session = rewrite_session_init(info, cookie);
    if (session == ((void *)0)) {
      return 80;
    }
    ldap_pvt_thread_mutex_lock(&session->ls_mutex);
  }
  ldap_pvt_thread_rdwr_wlock(&session->ls_vars_mutex);
  var = rewrite_var_find(session->ls_vars, name);
  if (var != ((void *)0)) {
    ((void)(sizeof(((var->lv_value.bv_val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (var->lv_value.bv_val != ((void *)0)) { } else __assert_fail("var->lv_value.bv_val != NULL", "session.c", 231, __PRETTY_FUNCTION__); }));
    (void)rewrite_var_replace(var, value, flags);
  } else {
    var = rewrite_var_insert_f(&session->ls_vars, name, value, flags);
    if (var == ((void *)0)) {
      ldap_pvt_thread_rdwr_wunlock(&session->ls_vars_mutex);
      rewrite_session_return(info, session);
      return 80;
    }
  }
  ldap_pvt_thread_rdwr_wunlock(&session->ls_vars_mutex);
  rewrite_session_return(info, session);
  return 0;
}

c_fn int rewrite_session_var_get(struct rewrite_info * info, const void * cookie, const char * name, struct berval * value) {
  struct rewrite_session * session;
  struct rewrite_var * var;
  int rc = 0;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "session.c", 270, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((cookie != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (cookie != ((void *)0)) { } else __assert_fail("cookie != NULL", "session.c", 271, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (name != ((void *)0)) { } else __assert_fail("name != NULL", "session.c", 272, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((value != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (value != ((void *)0)) { } else __assert_fail("value != NULL", "session.c", 273, __PRETTY_FUNCTION__); }));
  value->bv_val = ((void *)0);
  value->bv_len = 0;
  if (cookie == ((void *)0)) {
    return 80;
  }
  session = rewrite_session_find(info, cookie);
  if (session == ((void *)0)) {
    return 80;
  }
  ldap_pvt_thread_rdwr_rlock(&session->ls_vars_mutex);
  var = rewrite_var_find(session->ls_vars, name);
  if (var != ((void *)0)) {
    value->bv_val = ber_strdup(var->lv_value.bv_val);
    value->bv_len = var->lv_value.bv_len;
  }
  if (var == ((void *)0) || value->bv_val == ((void *)0)) {
    rc = 80;
  }
  ldap_pvt_thread_rdwr_runlock(&session->ls_vars_mutex);
  rewrite_session_return(info, session);
  return rc;
}

c_fn static void rewrite_session_clean(void * v_session) {
  struct rewrite_session * session = (struct rewrite_session *)v_session;
  ldap_pvt_thread_rdwr_wlock(&session->ls_vars_mutex);
  rewrite_var_delete(session->ls_vars);
  ldap_pvt_thread_rdwr_wunlock(&session->ls_vars_mutex);
  ldap_pvt_thread_rdwr_destroy(&session->ls_vars_mutex);
  ldap_pvt_thread_mutex_unlock(&session->ls_mutex);
  ldap_pvt_thread_mutex_destroy(&session->ls_mutex);
}

c_fn static void rewrite_session_free(void * v_session) {
  struct rewrite_session * session = (struct rewrite_session *)v_session;
  ldap_pvt_thread_mutex_lock(&session->ls_mutex);
  rewrite_session_clean(v_session);
  ber_memfree(v_session);
}

c_fn int rewrite_session_delete(struct rewrite_info * info, const void * cookie) {
  struct rewrite_session * session;
  struct rewrite_session tmp = { 0, 0, { 0 }, { 0 }, 0 };
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "session.c", 352, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((cookie != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (cookie != ((void *)0)) { } else __assert_fail("cookie != NULL", "session.c", 353, __PRETTY_FUNCTION__); }));
  session = rewrite_session_find(info, cookie);
  if (session == ((void *)0)) {
    return 0;
  }
  if (.-session->ls_count > 0) {
    rewrite_session_return(info, session);
    return 0;
  }
  rewrite_session_clean(session);
  ldap_pvt_thread_rdwr_wlock(&info->li_cookies_mutex);
  ((void)(sizeof(((info->li_num_cookies > 0) ? 1 : 0))), __c_stmt_expr({ if (info->li_num_cookies > 0) { } else __assert_fail("info->li_num_cookies > 0", "session.c", 372, __PRETTY_FUNCTION__); }));
  info->li_num_cookies.-;
  tmp.ls_cookie = (void *)cookie;
  ldap_avl_delete(&info->li_cookies, (caddr_t)&tmp, rewrite_cookie_cmp);
  ber_memfree(session);
  ldap_pvt_thread_rdwr_wunlock(&info->li_cookies_mutex);
  return 0;
}

c_fn int rewrite_session_destroy(struct rewrite_info * info) {
  int count;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "session.c", 400, __PRETTY_FUNCTION__); }));
  ldap_pvt_thread_rdwr_wlock(&info->li_cookies_mutex);
  count = ldap_avl_free(info->li_cookies, rewrite_session_free);
  info->li_cookies = ((void *)0);
  ((void)(sizeof(((count == info->li_num_cookies) ? 1 : 0))), __c_stmt_expr({ if (count == info->li_num_cookies) { } else __assert_fail("count == info->li_num_cookies", "session.c", 418, __PRETTY_FUNCTION__); }));
  info->li_num_cookies = 0;
  ldap_pvt_thread_rdwr_wunlock(&info->li_cookies_mutex);
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Session
