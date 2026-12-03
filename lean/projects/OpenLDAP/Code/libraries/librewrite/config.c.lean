import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Config

open C99

c_tu_begin sourceTU "libraries/librewrite/config.c"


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

c_proto extern int lutil_atoix(int * v, const char * s, int x);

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

c_proto extern int rewrite_parse(struct rewrite_info * info, const char * fname, int lineno, int argc, char * * argv);

c_proto extern int rewrite_param_set(struct rewrite_info * info, const char * name, const char * value);

c_fwd struct rewrite_mapper;

c_typedef_fn void * rewrite_mapper_config(const char *, int, int, char * *);

c_typedef_fn int rewrite_mapper_apply(void *, const char *, struct berval *);

c_typedef_fn int rewrite_mapper_destroy(void *);

c_struct rewrite_mapper {
  char * rm_name;
  rewrite_mapper_config * rm_config;
  rewrite_mapper_apply * rm_apply;
  rewrite_mapper_destroy * rm_destroy;
};

c_typedef struct rewrite_mapper rewrite_mapper;

c_proto extern const rewrite_mapper * rewrite_mapper_find(const char * name);

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef pthread_rwlock_t ldap_int_thread_rdwr_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_typedef ldap_int_thread_rdwr_t ldap_pvt_thread_rdwr_t;

c_proto extern int ldap_pvt_thread_mutex_init(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_destroy(ldap_pvt_thread_mutex_t * mutex);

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

c_struct rewrite_builtin_map {
  int lb_type;
  char * lb_name;
  void * lb_private;
  const rewrite_mapper * lb_mapper;
  ldap_pvt_thread_mutex_t lb_mutex;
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

c_proto extern int rewrite_rule_compile(struct rewrite_info * info, struct rewrite_context * context, const char * pattern, const char * result, const char * flagstring);

c_proto extern struct rewrite_context * rewrite_context_find(struct rewrite_info * info, const char * rewriteContext);

c_proto extern struct rewrite_context * rewrite_context_create(struct rewrite_info * info, const char * rewriteContext);

c_proto extern struct rewrite_builtin_map * rewrite_builtin_map_find(struct rewrite_info * info, const char * name);

c_proto static int rewrite_parse_builtin_map(struct rewrite_info * info, const char * fname, int lineno, int argc, char * * argv);

c_fn int rewrite_parse(struct rewrite_info * info, const char * fname, int lineno, int argc, char * * argv) {
  int rc = -1;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "config.c", 59, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((fname != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (fname != ((void *)0)) { } else __assert_fail("fname != NULL", "config.c", 60, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((argv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (argv != ((void *)0)) { } else __assert_fail("argv != NULL", "config.c", 61, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((argc > 0) ? 1 : 0))), __c_stmt_expr({ if (argc > 0) { } else __assert_fail("argc > 0", "config.c", 62, __PRETTY_FUNCTION__); }));
  if (strcasecmp(argv[0], "rewriteEngine") == 0) {
    if (argc < 2) {
      do {
        if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
          lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] rewriteEngine needs 'state'\x0a", fname, lineno);
        if (ldap_syslog & (((-1))))
          syslog(((ldap_syslog_level)), "[%s:%d] rewriteEngine needs 'state'\x0a", fname, lineno);
      } while (0);
      return -1;
    } else
      if (argc > 2) {
        do {
          if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
            lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] extra fields in rewriteEngine will be discarded\x0a", fname, lineno);
          if (ldap_syslog & (((-1))))
            syslog(((ldap_syslog_level)), "[%s:%d] extra fields in rewriteEngine will be discarded\x0a", fname, lineno);
        } while (0);
      }
    if (strcasecmp(argv[1], "on") == 0) {
      info->li_state = 1;
    } else
      if (strcasecmp(argv[1], "off") == 0) {
        info->li_state = 0;
      } else {
        do {
          if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
            lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] unknown 'state' in rewriteEngine; assuming 'on'\x0a", fname, lineno);
          if (ldap_syslog & (((-1))))
            syslog(((ldap_syslog_level)), "[%s:%d] unknown 'state' in rewriteEngine; assuming 'on'\x0a", fname, lineno);
        } while (0);
        info->li_state = 1;
      }
    rc = 0;
  } else
    if (strcasecmp(argv[0], "rewriteMaxPasses") == 0) {
      if (argc < 2) {
        do {
          if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
            lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] rewriteMaxPasses needs 'value'\x0a", fname, lineno);
          if (ldap_syslog & (((-1))))
            syslog(((ldap_syslog_level)), "[%s:%d] rewriteMaxPasses needs 'value'\x0a", fname, lineno);
        } while (0);
        return -1;
      }
      if (lutil_atoix((&info->li_max_passes), (argv[1]), 10) != 0) {
        do {
          if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
            lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] unable to parse rewriteMaxPasses=\"%s\"\x0a", fname, lineno, argv[1]);
          if (ldap_syslog & (((-1))))
            syslog(((ldap_syslog_level)), "[%s:%d] unable to parse rewriteMaxPasses=\"%s\"\x0a", fname, lineno, argv[1]);
        } while (0);
        return -1;
      }
      if (info->li_max_passes <= 0) {
        do {
          if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
            lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] negative or null rewriteMaxPasses\x0a", fname, lineno);
          if (ldap_syslog & (((-1))))
            syslog(((ldap_syslog_level)), "[%s:%d] negative or null rewriteMaxPasses\x0a", fname, lineno);
        } while (0);
        return -1;
      }
      if (argc > 2) {
        if (lutil_atoix((&info->li_max_passes_per_rule), (argv[2]), 10) != 0) {
          do {
            if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
              lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] unable to parse rewriteMaxPassesPerRule=\"%s\"\x0a", fname, lineno, argv[2]);
            if (ldap_syslog & (((-1))))
              syslog(((ldap_syslog_level)), "[%s:%d] unable to parse rewriteMaxPassesPerRule=\"%s\"\x0a", fname, lineno, argv[2]);
          } while (0);
          return -1;
        }
        if (info->li_max_passes_per_rule <= 0) {
          do {
            if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
              lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] negative or null rewriteMaxPassesPerRule\x0a", fname, lineno);
            if (ldap_syslog & (((-1))))
              syslog(((ldap_syslog_level)), "[%s:%d] negative or null rewriteMaxPassesPerRule\x0a", fname, lineno);
          } while (0);
          return -1;
        }
      } else {
        info->li_max_passes_per_rule = info->li_max_passes;
      }
      rc = 0;
    } else
      if (strcasecmp(argv[0], "rewriteContext") == 0) {
        if (argc < 2) {
          do {
            if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
              lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] rewriteContext needs 'name'\x0a", fname, lineno);
            if (ldap_syslog & (((-1))))
              syslog(((ldap_syslog_level)), "[%s:%d] rewriteContext needs 'name'\x0a", fname, lineno);
          } while (0);
          return -1;
        }
        rewrite_int_curr_context = rewrite_context_find(info, argv[1]);
        if (rewrite_int_curr_context == ((void *)0)) {
          rewrite_int_curr_context = rewrite_context_create(info, argv[1]);
        }
        if (rewrite_int_curr_context == ((void *)0)) {
          return -1;
        }
        if (argc > 2) {
          if (strcasecmp(argv[2], "alias") == 0) {
            struct rewrite_context * aliased;
            if (argc == 3) {
              do {
                if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                  lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] rewriteContext needs 'name' after 'alias'\x0a", fname, lineno);
                if (ldap_syslog & (((-1))))
                  syslog(((ldap_syslog_level)), "[%s:%d] rewriteContext needs 'name' after 'alias'\x0a", fname, lineno);
              } while (0);
              return -1;
            } else
              if (argc > 4) {
                do {
                  if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                    lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] extra fields in rewriteContext after aliased name will be discarded\x0a", fname, lineno);
                  if (ldap_syslog & (((-1))))
                    syslog(((ldap_syslog_level)), "[%s:%d] extra fields in rewriteContext after aliased name will be discarded\x0a", fname, lineno);
                } while (0);
              }
            aliased = rewrite_context_find(info, argv[3]);
            if (aliased == ((void *)0)) {
              do {
                if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                  lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] aliased rewriteContext '%s' does not exists\x0a", fname, lineno, argv[3]);
                if (ldap_syslog & (((-1))))
                  syslog(((ldap_syslog_level)), "[%s:%d] aliased rewriteContext '%s' does not exists\x0a", fname, lineno, argv[3]);
              } while (0);
              return -1;
            }
            rewrite_int_curr_context->lc_alias = aliased;
            rewrite_int_curr_context = aliased;
          } else {
            do {
              if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] extra fields in rewriteContext will be discarded\x0a", fname, lineno);
              if (ldap_syslog & (((-1))))
                syslog(((ldap_syslog_level)), "[%s:%d] extra fields in rewriteContext will be discarded\x0a", fname, lineno);
            } while (0);
          }
        }
        rc = 0;
      } else
        if (strcasecmp(argv[0], "rewriteRule") == 0) {
          if (argc < 3) {
            do {
              if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] rewriteRule needs 'pattern' 'subst' ['flags']\x0a", fname, lineno);
              if (ldap_syslog & (((-1))))
                syslog(((ldap_syslog_level)), "[%s:%d] rewriteRule needs 'pattern' 'subst' ['flags']\x0a", fname, lineno);
            } while (0);
            return -1;
          } else
            if (argc > 4) {
              do {
                if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                  lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] extra fields in rewriteRule will be discarded\x0a", fname, lineno);
                if (ldap_syslog & (((-1))))
                  syslog(((ldap_syslog_level)), "[%s:%d] extra fields in rewriteRule will be discarded\x0a", fname, lineno);
              } while (0);
            }
          if (rewrite_int_curr_context != ((void *)0) && (rewrite_int_curr_context->lc_name == ((void *)0) || rewrite_context_find(info, rewrite_int_curr_context->lc_name) != rewrite_int_curr_context)) {
            rewrite_int_curr_context = ((void *)0);
          }
          if (rewrite_int_curr_context == ((void *)0)) {
            do {
              if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] rewriteRule outside a context; will add to default\x0a", fname, lineno);
              if (ldap_syslog & (((-1))))
                syslog(((ldap_syslog_level)), "[%s:%d] rewriteRule outside a context; will add to default\x0a", fname, lineno);
            } while (0);
            rewrite_int_curr_context = rewrite_context_find(info, "default");
            ((void)(sizeof(((rewrite_int_curr_context != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rewrite_int_curr_context != ((void *)0)) { } else __assert_fail("rewrite_int_curr_context != NULL", "config.c", 257, __PRETTY_FUNCTION__); }));
          }
          rc = rewrite_rule_compile(info, rewrite_int_curr_context, argv[1], argv[2], (argc == 4 ? argv[3] : ""));
        } else
          if (strcasecmp(argv[0], "rewriteMap") == 0) {
            if (argc < 3) {
              do {
                if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                  lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] rewriteMap needs at least 'type' and 'name' ['args']\x0a", fname, lineno);
                if (ldap_syslog & (((-1))))
                  syslog(((ldap_syslog_level)), "[%s:%d] rewriteMap needs at least 'type' and 'name' ['args']\x0a", fname, lineno);
              } while (0);
              return -1;
            }
            rc = rewrite_parse_builtin_map(info, fname, lineno, argc, argv);
          } else
            if (strcasecmp(argv[0], "rewriteParam") == 0) {
              if (argc < 3) {
                do {
                  if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                    lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] rewriteParam needs 'name' and 'value'\x0a", fname, lineno);
                  if (ldap_syslog & (((-1))))
                    syslog(((ldap_syslog_level)), "[%s:%d] rewriteParam needs 'name' and 'value'\x0a", fname, lineno);
                } while (0);
                return -1;
              }
              rc = rewrite_param_set(info, argv[1], argv[2]);
            } else {
              do {
                if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                  lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] unknown command '%s'\x0a", fname, lineno, argv[0]);
                if (ldap_syslog & (((-1))))
                  syslog(((ldap_syslog_level)), "[%s:%d] unknown command '%s'\x0a", fname, lineno, argv[0]);
              } while (0);
              return -1;
            }
  return rc;
}

c_fn static int rewrite_builtin_map_cmp(const void * c1, const void * c2) {
  const struct rewrite_builtin_map * m1;
  const struct rewrite_builtin_map * m2;
  m1 = (const struct rewrite_builtin_map *)c1;
  m2 = (const struct rewrite_builtin_map *)c2;
  ((void)(sizeof(((m1 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (m1 != ((void *)0)) { } else __assert_fail("m1 != NULL", "config.c", 319, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((m2 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (m2 != ((void *)0)) { } else __assert_fail("m2 != NULL", "config.c", 320, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((m1->lb_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (m1->lb_name != ((void *)0)) { } else __assert_fail("m1->lb_name != NULL", "config.c", 321, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((m2->lb_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (m2->lb_name != ((void *)0)) { } else __assert_fail("m2->lb_name != NULL", "config.c", 322, __PRETTY_FUNCTION__); }));
  return strcasecmp(m1->lb_name, m2->lb_name);
}

c_fn static int rewrite_builtin_map_dup(void * c1, void * c2) {
  struct rewrite_builtin_map * m1;
  struct rewrite_builtin_map * m2;
  m1 = (struct rewrite_builtin_map *)c1;
  m2 = (struct rewrite_builtin_map *)c2;
  ((void)(sizeof(((m1 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (m1 != ((void *)0)) { } else __assert_fail("m1 != NULL", "config.c", 341, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((m2 != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (m2 != ((void *)0)) { } else __assert_fail("m2 != NULL", "config.c", 342, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((m1->lb_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (m1->lb_name != ((void *)0)) { } else __assert_fail("m1->lb_name != NULL", "config.c", 343, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((m2->lb_name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (m2->lb_name != ((void *)0)) { } else __assert_fail("m2->lb_name != NULL", "config.c", 344, __PRETTY_FUNCTION__); }));
  return (strcasecmp(m1->lb_name, m2->lb_name) == 0 ? -1 : 0);
}

c_fn static int rewrite_builtin_map_insert(struct rewrite_info * info, struct rewrite_builtin_map * map) {
  return ldap_avl_insert(&info->li_maps, (caddr_t)map, rewrite_builtin_map_cmp, rewrite_builtin_map_dup);
}

c_fn struct rewrite_builtin_map * rewrite_builtin_map_find(struct rewrite_info * info, const char * name) {
  struct rewrite_builtin_map tmp;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "config.c", 377, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((name != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (name != ((void *)0)) { } else __assert_fail("name != NULL", "config.c", 378, __PRETTY_FUNCTION__); }));
  tmp.lb_name = (char *)name;
  return (struct rewrite_builtin_map *)ldap_avl_find(info->li_maps, (caddr_t)&tmp, rewrite_builtin_map_cmp);
}

c_fn static int rewrite_parse_builtin_map(struct rewrite_info * info, const char * fname, int lineno, int argc, char * * argv) {
  struct rewrite_builtin_map * map;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "config.c", 403, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((fname != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (fname != ((void *)0)) { } else __assert_fail("fname != NULL", "config.c", 404, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((argc > 2) ? 1 : 0))), __c_stmt_expr({ if (argc > 2) { } else __assert_fail("argc > 2", "config.c", 405, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((argv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (argv != ((void *)0)) { } else __assert_fail("argv != NULL", "config.c", 406, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((strcasecmp(argv[0], "rewriteMap") == 0) ? 1 : 0))), __c_stmt_expr({ if (strcasecmp(argv[0], "rewriteMap") == 0) { } else __assert_fail("strcasecmp( argv[ 0 ], \"rewriteMap\" ) == 0", "config.c", 407, __PRETTY_FUNCTION__); }));
  map = ber_memcalloc((sizeof(struct rewrite_builtin_map)), 1);
  if (map == ((void *)0)) {
    return 80;
  }
  map->lb_name = ber_strdup(argv[2]);
  if (map->lb_name == ((void *)0)) {
    ber_memfree(map);
    return 80;
  }
  if ((map->lb_mapper = rewrite_mapper_find(argv[1]))) {
    map->lb_type = 512;
    if (ldap_pvt_thread_mutex_init(&map->lb_mutex)) {
      ber_memfree(map->lb_name);
      ber_memfree(map);
      return 80;
    }
    map->lb_private = map->lb_mapper->rm_config(fname, lineno, argc - 3, argv + 3);
    if (map->lb_private == ((void *)0)) {
      ldap_pvt_thread_mutex_destroy(&map->lb_mutex);
      ber_memfree(map->lb_name);
      ber_memfree(map);
      return -1;
    }
  } else {
    ber_memfree(map->lb_name);
    ber_memfree(map);
    do {
      if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
        lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] unknown map type\x0a", fname, lineno);
      if (ldap_syslog & (((-1))))
        syslog(((ldap_syslog_level)), "[%s:%d] unknown map type\x0a", fname, lineno);
    } while (0);
    return -1;
  }
  if (rewrite_builtin_map_insert(info, map) != 0) {
    if (map->lb_mapper && map->lb_mapper->rm_destroy) {
      map->lb_mapper->rm_destroy(map->lb_private);
    }
    ldap_pvt_thread_mutex_destroy(&map->lb_mutex);
    ber_memfree(map->lb_name);
    ber_memfree(map);
    return -1;
  }
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Config
