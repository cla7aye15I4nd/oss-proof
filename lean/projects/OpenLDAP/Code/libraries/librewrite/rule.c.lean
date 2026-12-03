import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Rule

open C99

c_tu_begin sourceTU "libraries/librewrite/rule.c"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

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

c_typedef int regoff_t;

c_typedef struct {
  regoff_t rm_so;
  regoff_t rm_eo;
} regmatch_t;

c_proto extern int regcomp(regex_t * __preg, const char * __pattern, int __cflags);

c_proto extern int regexec(const regex_t * __preg, const char * __String, size_t __nmatch, regmatch_t * __pmatch, int __eflags);

c_proto extern void regfree(regex_t * __preg);

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc(ber_len_t s);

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

c_proto extern struct rewrite_subst * rewrite_subst_compile(struct rewrite_info * info, const char * result);

c_proto extern int rewrite_subst_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_subst * subst, const char * string, const regmatch_t * match, struct berval * val);

c_proto extern int rewrite_subst_destroy(struct rewrite_subst * * subst);

c_proto extern int rewrite_rule_compile(struct rewrite_info * info, struct rewrite_context * context, const char * pattern, const char * result, const char * flagstring);

c_proto extern int rewrite_rule_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_rule * rule, const char * string, char * * result);

c_proto extern int rewrite_rule_destroy(struct rewrite_rule * * rule);

c_fn static int append_rule(struct rewrite_context * context, struct rewrite_rule * rule) {
  struct rewrite_rule * r;
  ((void)(sizeof(((context != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (context != ((void *)0)) { } else __assert_fail("context != NULL", "rule.c", 36, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((context->lc_rule != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (context->lc_rule != ((void *)0)) { } else __assert_fail("context->lc_rule != NULL", "rule.c", 37, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rule != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rule != ((void *)0)) { } else __assert_fail("rule != NULL", "rule.c", 38, __PRETTY_FUNCTION__); }));
  for (r = context->lc_rule; r->lr_next != ((void *)0); r = r->lr_next)
    ;
  r->lr_next = rule;
  rule->lr_prev = r;
  return 0;
}

c_fn static int append_action(struct rewrite_action * * pbase, struct rewrite_action * action) {
  struct rewrite_action * * pa;
  ((void)(sizeof(((pbase != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (pbase != ((void *)0)) { } else __assert_fail("pbase != NULL", "rule.c", 59, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((action != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (action != ((void *)0)) { } else __assert_fail("action != NULL", "rule.c", 60, __PRETTY_FUNCTION__); }));
  for (pa = pbase; *pa != ((void *)0); pa = &(*pa)->la_next)
    ;
  *pa = action;
  return 0;
}

c_fn static int destroy_action(struct rewrite_action * * paction) {
  struct rewrite_action * action;
  ((void)(sizeof(((paction != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (paction != ((void *)0)) { } else __assert_fail("paction != NULL", "rule.c", 75, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*paction != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*paction != ((void *)0)) { } else __assert_fail("*paction != NULL", "rule.c", 76, __PRETTY_FUNCTION__); }));
  action = *paction;
  switch (action->la_type) {
  case 3:
  case 5:
    {
      int * pi = (int *)action->la_args;
      if (pi) {
        ber_memfree(pi);
      }
      break;
    }
  default:
    break;
  }
  ber_memfree(action);
  *paction = ((void *)0);
  return 0;
}

c_fn static void destroy_actions(struct rewrite_action * paction) {
  struct rewrite_action * next;
  for (; paction; paction = next) {
    next = paction->la_next;
    destroy_action(&paction);
  }
}

c_fn int rewrite_rule_compile(struct rewrite_info * info, struct rewrite_context * context, const char * pattern, const char * result, const char * flagstring) {
  int flags = 1 | (1 << 1);
  int mode = 1;
  int max_passes;
  int reg_compiled = 0;
  struct rewrite_rule * rule = ((void *)0);
  struct rewrite_subst * subst = ((void *)0);
  struct rewrite_action * action = ((void *)0);
  struct rewrite_action * first_action = ((void *)0);
  const char * p;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "rule.c", 137, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((context != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (context != ((void *)0)) { } else __assert_fail("context != NULL", "rule.c", 138, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((pattern != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (pattern != ((void *)0)) { } else __assert_fail("pattern != NULL", "rule.c", 139, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((result != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (result != ((void *)0)) { } else __assert_fail("result != NULL", "rule.c", 140, __PRETTY_FUNCTION__); }));
  if (flagstring == ((void *)0)) {
    flagstring = "";
  }
  max_passes = info->li_max_passes_per_rule;
  subst = rewrite_subst_compile(info, result);
  if (subst == ((void *)0)) {
    return 80;
  }
  for (p = flagstring; p[0] != '\x00'; p++) {
    switch (p[0]) {
    case 'C':
      flags &= ~(1 << 1);
    break;
    case 'R':
      flags &= ~1;
    break;
    case ':':
      mode &= ~1;
    mode |= 2;
    break;
    case '@':
      action = ber_memcalloc((sizeof(struct rewrite_action)), 1);
    if (action == ((void *)0)) {
      goto fail;
    }
    action->la_type = 1;
    break;
    case '#':
      action = ber_memcalloc((sizeof(struct rewrite_action)), 1);
    if (action == ((void *)0)) {
      goto fail;
    }
    mode &= ~1;
    mode |= 2;
    action->la_type = 2;
    break;
    case 'G':
    case 'U':
      {
        char * next = ((void *)0);
        int * d;
        if (p[1] != '{') {
          goto fail;
        }
        d = ber_memalloc((sizeof(int)));
        if (d == ((void *)0)) {
          goto fail;
        }
        d[0] = strtol(&p[2], &next, 0);
        if (next == &p[2] || next[0] != '}') {
          ber_memfree(d);
          goto fail;
        }
        action = ber_memcalloc((sizeof(struct rewrite_action)), 1);
        if (action == ((void *)0)) {
          ber_memfree(d);
          goto fail;
        }
        switch (p[0]) {
        case 'G':
          action->la_type = 3;
        break;
        case 'U':
          action->la_type = 5;
        break;
        default:
          ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", "rule.c", 266, __PRETTY_FUNCTION__); }));
        }
        action->la_args = (void *)d;
        p = next;
        break;
      }
    case 'M':
      {
        char * next = ((void *)0);
        if (p[1] != '{') {
          goto fail;
        }
        max_passes = strtol(&p[2], &next, 0);
        if (next == &p[2] || next[0] != '}') {
          goto fail;
        }
        if (max_passes < 1) {
          max_passes = 1;
        }
        p = next;
        break;
      }
    case 'I':
      action = ber_memcalloc((sizeof(struct rewrite_action)), 1);
    if (action == ((void *)0)) {
      goto fail;
    }
    action->la_type = 4;
    break;
    default:
      break;
    }
    if (action != ((void *)0)) {
      append_action(&first_action, action);
      action = ((void *)0);
    }
  }
  rule = ber_memcalloc((sizeof(struct rewrite_rule)), 1);
  if (rule == ((void *)0)) {
    goto fail;
  }
  if (regcomp(&rule->lr_regex, (char *)pattern, flags) != 0) {
    goto fail;
  }
  reg_compiled = 1;
  rule->lr_pattern = ber_strdup(pattern);
  rule->lr_subststring = ber_strdup(result);
  rule->lr_flagstring = ber_strdup(flagstring);
  if (rule->lr_pattern == ((void *)0) || rule->lr_subststring == ((void *)0) || rule->lr_flagstring == ((void *)0)) {
    goto fail;
  }
  rule->lr_subst = subst;
  rule->lr_flags = flags;
  rule->lr_mode = mode;
  rule->lr_max_passes = max_passes;
  rule->lr_action = first_action;
  append_rule(context, rule);
  return 0;
  fail:
  if (rule) {
    if (reg_compiled)
      regfree(&rule->lr_regex);
    if (rule->lr_pattern)
      ber_memfree(rule->lr_pattern);
    if (rule->lr_subststring)
      ber_memfree(rule->lr_subststring);
    if (rule->lr_flagstring)
      ber_memfree(rule->lr_flagstring);
    ber_memfree(rule);
  }
  destroy_actions(first_action);
  if (subst) {
    rewrite_subst_destroy(&subst);
  }
  return 80;
}

c_fn int rewrite_rule_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_rule * rule, const char * arg, char * * result) {
  size_t nmatch = 11;
  regmatch_t match[11];
  int rc = 0;
  char * string;
  int strcnt = 0;
  struct berval val = { 0, ((void *)0) };
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "rule.c", 420, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((op != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (op != ((void *)0)) { } else __assert_fail("op != NULL", "rule.c", 421, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rule != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rule != ((void *)0)) { } else __assert_fail("rule != NULL", "rule.c", 422, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((arg != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (arg != ((void *)0)) { } else __assert_fail("arg != NULL", "rule.c", 423, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((result != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (result != ((void *)0)) { } else __assert_fail("result != NULL", "rule.c", 424, __PRETTY_FUNCTION__); }));
  *result = ((void *)0);
  string = (char *)arg;
  recurse:
  ;
  do {
    if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & ((1)))
      lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), ((1)), "==> rewrite_rule_apply rule='%s' string='%s' [%d pass(es)]\x0a", rule->lr_pattern, string, strcnt + 1);
    if (ldap_syslog & ((1)))
      syslog(((ldap_syslog_level)), "==> rewrite_rule_apply rule='%s' string='%s' [%d pass(es)]\x0a", rule->lr_pattern, string, strcnt + 1);
  } while (0);
  op->lo_num_passes++;
  rc = regexec(&rule->lr_regex, string, nmatch, match, 0);
  if (rc != 0) {
    if (*result == ((void *)0) && string != arg) {
      ber_memfree(string);
    }
    return (0);
  }
  rc = rewrite_subst_apply(info, op, rule->lr_subst, string, match, &val);
  *result = val.bv_val;
  val.bv_val = ((void *)0);
  if (string != arg) {
    ber_memfree(string);
    string = ((void *)0);
  }
  if (rc != (0)) {
    return rc;
  }
  if ((rule->lr_mode & 1) == 1 && op->lo_num_passes < info->li_max_passes && ++strcnt < rule->lr_max_passes) {
    string = *result;
    goto recurse;
  }
  return (0);
}

c_fn int rewrite_rule_destroy(struct rewrite_rule * * prule) {
  struct rewrite_rule * rule;
  ((void)(sizeof(((prule != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (prule != ((void *)0)) { } else __assert_fail("prule != NULL", "rule.c", 485, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*prule != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*prule != ((void *)0)) { } else __assert_fail("*prule != NULL", "rule.c", 486, __PRETTY_FUNCTION__); }));
  rule = *prule;
  if (rule->lr_pattern) {
    ber_memfree(rule->lr_pattern);
    rule->lr_pattern = ((void *)0);
  }
  if (rule->lr_subststring) {
    ber_memfree(rule->lr_subststring);
    rule->lr_subststring = ((void *)0);
  }
  if (rule->lr_flagstring) {
    ber_memfree(rule->lr_flagstring);
    rule->lr_flagstring = ((void *)0);
  }
  if (rule->lr_subst) {
    rewrite_subst_destroy(&rule->lr_subst);
  }
  regfree(&rule->lr_regex);
  destroy_actions(rule->lr_action);
  ber_memfree(rule);
  *prule = ((void *)0);
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Rule
