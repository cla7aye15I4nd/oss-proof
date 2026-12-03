import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Context

open C99

c_tu_begin sourceTU "libraries/librewrite/context.c"


c_typedef unsigned long size_t;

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

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_proto extern void syslog(int __pri, const char * __fmt, ...);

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

c_global extern int ldap_syslog;

c_global extern int ldap_syslog_level;

c_proto extern void lutil_debug(int debug, int level, const char * fmt, ...);

c_struct ldapoptions_prefix {
  short ldo_valid;
  int ldo_debug;
};

c_fwd struct ldapoptions;

c_global extern struct ldapoptions ldap_int_global_options;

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

c_proto extern int ldap_avl_insert(Avlnode * * arg0, void * arg1, AVL_CMP arg2, AVL_DUP arg3);

c_proto extern void * ldap_avl_find(Avlnode * arg0, const void * arg1, AVL_CMP arg2);

c_fwd struct rewrite_info;

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef pthread_rwlock_t ldap_int_thread_rdwr_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_typedef ldap_int_thread_rdwr_t ldap_pvt_thread_rdwr_t;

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

c_proto extern int rewrite_rule_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_rule * rule, const char * string, char * * result);

c_proto extern int rewrite_rule_destroy(struct rewrite_rule * * rule);

c_proto extern struct rewrite_context * rewrite_context_find(struct rewrite_info * info, const char * rewriteContext);

c_proto extern struct rewrite_context * rewrite_context_create(struct rewrite_info * info, const char * rewriteContext);

c_proto extern int rewrite_context_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_context * context, const char * string, char * * result);

c_proto extern int rewrite_context_destroy(struct rewrite_context * * context);

c_proto extern void rewrite_context_free(void * tmp);

c_fn static int rewrite_context_cmp(const void * c1, const void * c2) {
  const struct rewrite_context * lc1;
  const struct rewrite_context * lc2;
  lc1 = (const struct rewrite_context *)c1;
  lc2 = (const struct rewrite_context *)c2;
  ((void)(sizeof(((c1 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (c1 != ((void *)0)) { } else __assert_fail("c1 != NULL", "context.c", 39, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((c2 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (c2 != ((void *)0)) { } else __assert_fail("c2 != NULL", "context.c", 40, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((lc1->lc_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lc1->lc_name != ((void *)0)) { } else __assert_fail("lc1->lc_name != NULL", "context.c", 41, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((lc2->lc_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lc2->lc_name != ((void *)0)) { } else __assert_fail("lc2->lc_name != NULL", "context.c", 42, __PRETTY_FUNCTION__); }));
  return strcasecmp(lc1->lc_name, lc2->lc_name);
}

c_fn static int rewrite_context_dup(void * c1, void * c2) {
  struct rewrite_context * lc1;
  struct rewrite_context * lc2;
  lc1 = (struct rewrite_context *)c1;
  lc2 = (struct rewrite_context *)c2;
  ((void)(sizeof(((c1 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (c1 != ((void *)0)) { } else __assert_fail("c1 != NULL", "context.c", 62, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((c2 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (c2 != ((void *)0)) { } else __assert_fail("c2 != NULL", "context.c", 63, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((lc1->lc_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lc1->lc_name != ((void *)0)) { } else __assert_fail("lc1->lc_name != NULL", "context.c", 64, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((lc2->lc_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lc2->lc_name != ((void *)0)) { } else __assert_fail("lc2->lc_name != NULL", "context.c", 65, __PRETTY_FUNCTION__); }));
  return (strcasecmp(lc1->lc_name, lc2->lc_name) == 0 ? -1 : 0);
}

c_fn struct rewrite_context * rewrite_context_find(struct rewrite_info * info, const char * rewriteContext) {
  struct rewrite_context * context;
  struct rewrite_context c;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "context.c", 81, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rewriteContext != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rewriteContext != ((void *)0)) { } else __assert_fail("rewriteContext != NULL", "context.c", 82, __PRETTY_FUNCTION__); }));
  c.lc_name = (char *)rewriteContext;
  context = (struct rewrite_context *)ldap_avl_find(info->li_context, (caddr_t)&c, rewrite_context_cmp);
  if (context == ((void *)0)) {
    return ((void *)0);
  }
  if (context->lc_alias) {
    return context->lc_alias;
  }
  return context;
}

c_fn struct rewrite_context * rewrite_context_create(struct rewrite_info * info, const char * rewriteContext) {
  struct rewrite_context * context;
  int rc;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "context.c", 116, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rewriteContext != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rewriteContext != ((void *)0)) { } else __assert_fail("rewriteContext != NULL", "context.c", 117, __PRETTY_FUNCTION__); }));
  context = ber_memcalloc((sizeof(struct rewrite_context)), 1);
  if (context == ((void *)0)) {
    return ((void *)0);
  }
  context->lc_name = ber_strdup(rewriteContext);
  if (context->lc_name == ((void *)0)) {
    ber_memfree(context);
    return ((void *)0);
  }
  context->lc_rule = ber_memcalloc((sizeof(struct rewrite_rule)), 1);
  if (context->lc_rule == ((void *)0)) {
    ber_memfree(context->lc_name);
    ber_memfree(context);
    return ((void *)0);
  }
  memset(context->lc_rule, 0, (sizeof(struct rewrite_rule)));
  rc = ldap_avl_insert(&info->li_context, (caddr_t)context, rewrite_context_cmp, rewrite_context_dup);
  if (rc == -1) {
    ber_memfree(context->lc_rule);
    ber_memfree(context->lc_name);
    ber_memfree(context);
    return ((void *)0);
  }
  return context;
}

c_fn static struct rewrite_rule * rewrite_action_goto(struct rewrite_action * action, struct rewrite_rule * rule) {
  int n;
  ((void)(sizeof(((action != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (action != ((void *)0)) { } else __assert_fail("action != NULL", "context.c", 172, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((action->la_args != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (action->la_args != ((void *)0)) { } else __assert_fail("action->la_args != NULL", "context.c", 173, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rule != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rule != ((void *)0)) { } else __assert_fail("rule != NULL", "context.c", 174, __PRETTY_FUNCTION__); }));
  n = ((int *)action->la_args)[0];
  if (n > 0) {
    for (; n > 1 && rule != ((void *)0); n.-) {
      rule = rule->lr_next;
    }
  } else
    if (n <= 0) {
      for (; n < 1 && rule != ((void *)0); n++) {
        rule = rule->lr_prev;
      }
    }
  return rule;
}

c_fn int rewrite_context_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_context * context, const char * string, char * * result) {
  struct rewrite_rule * rule;
  char * s;
  char * res = ((void *)0);
  int return_code = (0);
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "context.c", 210, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((op != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (op != ((void *)0)) { } else __assert_fail("op != NULL", "context.c", 211, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((context != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (context != ((void *)0)) { } else __assert_fail("context != NULL", "context.c", 212, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((context->lc_rule != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (context->lc_rule != ((void *)0)) { } else __assert_fail("context->lc_rule != NULL", "context.c", 213, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((string != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (string != ((void *)0)) { } else __assert_fail("string != NULL", "context.c", 214, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((result != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (result != ((void *)0)) { } else __assert_fail("result != NULL", "context.c", 215, __PRETTY_FUNCTION__); }));
  op->lo_depth++;
  do {
    if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & ((1)))
      lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), ((1)), "==> rewrite_context_apply [depth=%d] string='%s'\x0a", op->lo_depth, string);
    if (ldap_syslog & ((1)))
      syslog(((ldap_syslog_level)), "==> rewrite_context_apply [depth=%d] string='%s'\x0a", op->lo_depth, string);
  } while (0);
  ((void)(sizeof(((op->lo_depth > 0) ? 1 : 0))), __c_stmt_expr({ if (op->lo_depth > 0) { } else __assert_fail("op->lo_depth > 0", "context.c", 222, __PRETTY_FUNCTION__); }));
  s = (char *)string;
  for (rule = context->lc_rule->lr_next; rule != ((void *)0) && op->lo_num_passes < info->li_max_passes; rule = rule->lr_next, op->lo_num_passes++) {
    int rc;
    rc = rewrite_rule_apply(info, op, rule, s, &res);
    switch (rc) {
    case (-1):
      do {
        if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
          lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "==> rewrite_context_apply error ...\x0a");
        if (ldap_syslog & (((-1))))
          syslog(((ldap_syslog_level)), "==> rewrite_context_apply error ...\x0a");
      } while (0);
    if (rule->lr_action != ((void *)0)) {
      struct rewrite_action * action;
      int do_continue = 0;
      for (action = rule->lr_action; action != ((void *)0); action = action->la_next) {
        switch (action->la_type) {
        case 4:
          do {
            if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
              lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "==> rewrite_context_apply ignoring error ...\x0a");
            if (ldap_syslog & (((-1))))
              syslog(((ldap_syslog_level)), "==> rewrite_context_apply ignoring error ...\x0a");
          } while (0);
        do_continue = 1;
        break;
        case 3:
          if (do_continue) {
            rule = rewrite_action_goto(action, rule);
            if (rule == ((void *)0)) {
              return_code = (-1);
              goto rc_end_of_context;
            }
          }
        break;
        default:
          break;
        }
      }
      if (do_continue) {
        if (rule->lr_next == ((void *)0)) {
          res = s;
        }
        goto rc_continue;
      }
    }
    return_code = (-1);
    goto rc_end_of_context;
    case (0):
      if (res != ((void *)0)) {
        struct rewrite_action * action;
        if (s != string && s != res) {
          ber_memfree(s);
        }
        s = res;
        for (action = rule->lr_action; action != ((void *)0); action = action->la_next) {
          switch (action->la_type) {
          case 1:
            goto rc_end_of_context;
          case 2:
            return_code = (-3);
          goto rc_end_of_context;
          case 3:
            rule = rewrite_action_goto(action, rule);
          if (rule == ((void *)0)) {
            return_code = (-1);
            goto rc_end_of_context;
          }
          break;
          case 5:
            return_code = ((int *)action->la_args)[0];
          goto rc_end_of_context;
          default:
            break;
          }
        }
      } else
        if (rule->lr_next == ((void *)0)) {
          res = s;
        }
    break;
    case (-2):
      goto rc_end_of_context;
    case (-3):
      return_code = (-3);
    goto rc_end_of_context;
    default:
      ((void)(sizeof(((rc >= (1)) ? 1 : 0))), __c_stmt_expr({ if (rc >= (1)) { } else __assert_fail("rc >= REWRITE_REGEXEC_USER", "context.c", 407, __PRETTY_FUNCTION__); }));
    goto rc_end_of_context;
    }
    rc_continue:
    ;
  }
  rc_end_of_context:
  ;
  if (s != string && s != res) {
    ber_memfree(s);
  }
  *result = res;
  do {
    if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & ((1)))
      lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), ((1)), "==> rewrite_context_apply [depth=%d] res={%d,'%s'}\x0a", op->lo_depth, return_code, (res ? res : "NULL"));
    if (ldap_syslog & ((1)))
      syslog(((ldap_syslog_level)), "==> rewrite_context_apply [depth=%d] res={%d,'%s'}\x0a", op->lo_depth, return_code, (res ? res : "NULL"));
  } while (0);
  ((void)(sizeof(((op->lo_depth > 0) ? 1 : 0))), __c_stmt_expr({ if (op->lo_depth > 0) { } else __assert_fail("op->lo_depth > 0", "context.c", 426, __PRETTY_FUNCTION__); }));
  op->lo_depth.-;
  return return_code;
}

c_fn void rewrite_context_free(void * tmp) {
  struct rewrite_context * context = (struct rewrite_context *)tmp;
  ((void)(sizeof(((tmp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (tmp != ((void *)0)) { } else __assert_fail("tmp != NULL", "context.c", 439, __PRETTY_FUNCTION__); }));
  rewrite_context_destroy(&context);
}

c_fn int rewrite_context_destroy(struct rewrite_context * * pcontext) {
  struct rewrite_context * context;
  struct rewrite_rule * r;
  ((void)(sizeof(((pcontext != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (pcontext != ((void *)0)) { } else __assert_fail("pcontext != NULL", "context.c", 452, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*pcontext != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*pcontext != ((void *)0)) { } else __assert_fail("*pcontext != NULL", "context.c", 453, __PRETTY_FUNCTION__); }));
  context = *pcontext;
  ((void)(sizeof(((context->lc_rule != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (context->lc_rule != ((void *)0)) { } else __assert_fail("context->lc_rule != NULL", "context.c", 457, __PRETTY_FUNCTION__); }));
  for (r = context->lc_rule->lr_next; r; ) {
    struct rewrite_rule * cr = r;
    r = r->lr_next;
    rewrite_rule_destroy(&cr);
  }
  ber_memfree(context->lc_rule);
  context->lc_rule = ((void *)0);
  ((void)(sizeof(((context->lc_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (context->lc_name != ((void *)0)) { } else __assert_fail("context->lc_name != NULL", "context.c", 469, __PRETTY_FUNCTION__); }));
  ber_memfree(context->lc_name);
  context->lc_name = ((void *)0);
  ber_memfree(context);
  *pcontext = ((void *)0);
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Context
