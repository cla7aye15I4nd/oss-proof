import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Map

open C99

c_tu_begin sourceTU "libraries/librewrite/map.c"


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

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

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

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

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

c_fwd struct rewrite_info;

c_proto extern int rewrite_session_var_set_f(struct rewrite_info * info, const void * cookie, const char * name, const char * value, int flags);

c_proto extern int rewrite_param_get(struct rewrite_info * info, const char * name, struct berval * value);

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

c_proto extern int rewrite_mapper_register(const rewrite_mapper * map);

c_proto extern int rewrite_mapper_unregister(const rewrite_mapper * map);

c_proto extern const rewrite_mapper * rewrite_mapper_find(const char * name);

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef pthread_rwlock_t ldap_int_thread_rdwr_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_typedef ldap_int_thread_rdwr_t ldap_pvt_thread_rdwr_t;

c_proto extern int ldap_pvt_thread_mutex_init(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_destroy(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex);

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

c_struct rewrite_var {
  char * lv_name;
  int lv_flags;
  struct berval lv_value;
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

c_proto extern struct rewrite_map * rewrite_map_parse(struct rewrite_info * info, const char * s, const char * * end);

c_proto extern int rewrite_map_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_map * map, struct berval * key, struct berval * val);

c_proto extern int rewrite_map_destroy(struct rewrite_map * * map);

c_proto extern void rewrite_builtin_map_free(void * map);

c_proto extern struct rewrite_subst * rewrite_subst_compile(struct rewrite_info * info, const char * result);

c_proto extern int rewrite_subst_destroy(struct rewrite_subst * * subst);

c_proto extern int rewrite_session_var_get(struct rewrite_info * info, const void * cookie, const char * name, struct berval * val);

c_proto extern struct rewrite_var * rewrite_var_find(Avlnode * tree, const char * name);

c_proto extern struct rewrite_var * rewrite_var_set_f(Avlnode * * tree, const char * name, const char * value, int flags);

c_proto extern struct rewrite_context * rewrite_context_find(struct rewrite_info * info, const char * rewriteContext);

c_proto extern int rewrite_context_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_context * context, const char * string, char * * result);

c_proto extern struct rewrite_builtin_map * rewrite_builtin_map_find(struct rewrite_info * info, const char * name);

c_global static int num_mappers;

c_global static const rewrite_mapper * * mappers;

c_fn struct rewrite_map * rewrite_map_parse(struct rewrite_info * info, const char * string, const char * * currpos) {
  struct rewrite_map * map = ((void *)0);
  struct rewrite_subst * subst = ((void *)0);
  char * s;
  char * begin = ((void *)0);
  char * end;
  const char * p;
  int l;
  int cnt;
  int mtx = 0;
  int rc = 0;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "map.c", 48, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((string != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (string != ((void *)0)) { } else __assert_fail("string != NULL", "map.c", 49, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((currpos != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (currpos != ((void *)0)) { } else __assert_fail("currpos != NULL", "map.c", 50, __PRETTY_FUNCTION__); }));
  *currpos = ((void *)0);
  for (p = string, cnt = 1; p[0] != '\x00' && cnt > 0; p++) {
    if (((p[0]) == '$' || (p[0]) == '%')) {
      if (p[1] == '{') {
        cnt++;
      } else
        if (((*__ctype_b_loc())[(int)(((unsigned char)p[1]))] & (unsigned short)_ISdigit) && p[2] == '{') {
          cnt++;
          p++;
        }
      if (p[1] != '\x00') {
        p++;
      }
    } else
      if (p[0] == '}') {
        cnt.-;
      }
  }
  if (cnt != 0) {
    return ((void *)0);
  }
  *currpos = p;
  l = p - string - 1;
  s = ber_memcalloc((sizeof(char)), l + 1);
  if (s == ((void *)0)) {
    return ((void *)0);
  }
  (memmove(((s)), ((string)), ((l))));
  s[l] = 0;
  switch (s[0]) {
  case '*':
  case '$':
    break;
  default:
    begin = strchr(s, '(');
  if (begin == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  begin[0] = '\x00';
  begin++;
  break;
  }
  p = s;
  switch (p[0]) {
  case '>':
  case '|':
  case '&':
  case '*':
  case '$':
    p++;
  break;
  }
  switch (p[0]) {
  case '&':
  case '*':
    p++;
  break;
  }
  if (p[0] == '*') {
    p++;
  }
  if (!((*__ctype_b_loc())[(int)(((unsigned char)p[0]))] & (unsigned short)_ISalpha)) {
    rc = -1;
    goto cleanup;
  }
  for (p++; p[0] != '\x00'; p++) {
    if (!((*__ctype_b_loc())[(int)(((unsigned char)p[0]))] & (unsigned short)_ISalnum)) {
      rc = -1;
      goto cleanup;
    }
  }
  switch (s[0]) {
  case '*':
  case '$':
    break;
  default:
    end = strrchr(begin, ')');
  if (end == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  end[0] = '\x00';
  subst = rewrite_subst_compile(info, begin);
  if (subst == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  break;
  }
  map = ber_memcalloc((sizeof(struct rewrite_map)), 1);
  if (map == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  memset(map, 0, (sizeof(struct rewrite_map)));
  if (ldap_pvt_thread_mutex_init(&map->lm_mutex)) {
    rc = -1;
    goto cleanup;
  }
  ++mtx;
  switch (s[0]) {
  case '*':
  case '$':
    break;
  default:
    map->lm_union._lm_subst = subst;
  break;
  }
  switch (s[0]) {
  case '>':
    map->lm_type = 257;
  map->lm_name = ber_strdup(s + 1);
  if (map->lm_name == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  map->lm_data = rewrite_context_find(info, s + 1);
  if (map->lm_data == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  break;
  case '|':
    rc = -1;
  goto cleanup;
  case '&':
    if (s[1] == '&') {
      if (s[2] == '*') {
        map->lm_type = 262;
        map->lm_name = ber_strdup(s + 3);
      } else {
        map->lm_type = 261;
        map->lm_name = ber_strdup(s + 2);
      }
    } else {
      if (s[1] == '*') {
        map->lm_type = 259;
        map->lm_name = ber_strdup(s + 2);
      } else {
        map->lm_type = 258;
        map->lm_name = ber_strdup(s + 1);
      }
    }
  if (map->lm_name == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  break;
  case '*':
    if (s[1] == '*') {
      map->lm_type = 263;
      map->lm_name = ber_strdup(s + 2);
    } else {
      map->lm_type = 260;
      map->lm_name = ber_strdup(s + 1);
    }
  if (map->lm_name == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  break;
  case '$':
    map->lm_type = 264;
  map->lm_name = ber_strdup(s + 1);
  if (map->lm_name == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  break;
  default:
    map->lm_type = 265;
  map->lm_name = ber_strdup(s);
  if (map->lm_name == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  map->lm_data = rewrite_builtin_map_find(info, s);
  if (map->lm_data == ((void *)0)) {
    rc = -1;
    goto cleanup;
  }
  break;
  }
  cleanup:
  ber_memfree(s);
  if (rc) {
    if (subst != ((void *)0)) {
      rewrite_subst_destroy(&subst);
    }
    if (map) {
      if (mtx) {
        ldap_pvt_thread_mutex_destroy(&map->lm_mutex);
      }
      if (map->lm_name) {
        ber_memfree(map->lm_name);
        map->lm_name = ((void *)0);
      }
      ber_memfree(map);
      map = ((void *)0);
    }
  }
  return map;
}

c_fn int rewrite_map_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_map * map, struct berval * key, struct berval * val) {
  int rc = 0;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "map.c", 369, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((op != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (op != ((void *)0)) { } else __assert_fail("op != NULL", "map.c", 370, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((map != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (map != ((void *)0)) { } else __assert_fail("map != NULL", "map.c", 371, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((key != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (key != ((void *)0)) { } else __assert_fail("key != NULL", "map.c", 372, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "map.c", 373, __PRETTY_FUNCTION__); }));
  val->bv_val = ((void *)0);
  val->bv_len = 0;
  switch (map->lm_type) {
  case 257:
    rc = rewrite_context_apply(info, op, (struct rewrite_context *)map->lm_data, key->bv_val, &val->bv_val);
  if (val->bv_val != ((void *)0)) {
    if (val->bv_val == key->bv_val) {
      val->bv_len = key->bv_len;
      key->bv_val = ((void *)0);
    } else {
      val->bv_len = strlen(val->bv_val);
    }
  }
  break;
  case 258:
  case 259:
    rc = rewrite_var_set_f((&op->lo_vars), (map->lm_name), (key->bv_val), 2 | 4 | 8 | ((1) ? 1 : 0)) ? 0 : 80;
  if (rc == 0) {
    if (map->lm_type == 258) {
      val->bv_val = ber_strdup("");
    } else {
      val->bv_val = ber_strdup(key->bv_val);
      val->bv_len = key->bv_len;
    }
    if (val->bv_val == ((void *)0)) {
      rc = 80;
    }
  }
  break;
  case 260:
    {
      struct rewrite_var * var;
      var = rewrite_var_find(op->lo_vars, map->lm_name);
      if (var == ((void *)0)) {
        rc = 80;
      } else {
        val->bv_val = ber_strdup(var->lv_value.bv_val);
        val->bv_len = var->lv_value.bv_len;
        if (val->bv_val == ((void *)0)) {
          rc = 80;
        }
      }
      break;
    }
  case 261:
  case 262:
    if (op->lo_cookie == ((void *)0)) {
      rc = 80;
      break;
    }
  rc = rewrite_session_var_set_f((info), (op->lo_cookie), (map->lm_name), (key->bv_val), 1 | 2 | 4 | 8);
  if (rc == 0) {
    if (map->lm_type == 261) {
      val->bv_val = ber_strdup("");
    } else {
      val->bv_val = ber_strdup(key->bv_val);
      val->bv_len = key->bv_len;
    }
    if (val->bv_val == ((void *)0)) {
      rc = 80;
    }
  }
  break;
  case 263:
    if (op->lo_cookie == ((void *)0)) {
      rc = 80;
      break;
    }
  rc = rewrite_session_var_get(info, op->lo_cookie, map->lm_name, val);
  break;
  case 264:
    rc = rewrite_param_get(info, map->lm_name, val);
  break;
  case 265:
    {
      struct rewrite_builtin_map * bmap = map->lm_data;
      if (bmap->lb_mapper && bmap->lb_mapper->rm_apply)
        rc = bmap->lb_mapper->rm_apply(bmap->lb_private, key->bv_val, val);
      else
        rc = 80;
      break;
    }
  default:
    rc = 80;
  break;
  }
  return rc;
}

c_fn void rewrite_builtin_map_free(void * tmp) {
  struct rewrite_builtin_map * map = (struct rewrite_builtin_map *)tmp;
  ((void)(sizeof(((map != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (map != ((void *)0)) { } else __assert_fail("map != NULL", "map.c", 487, __PRETTY_FUNCTION__); }));
  if (map->lb_mapper && map->lb_mapper->rm_destroy)
    map->lb_mapper->rm_destroy(map->lb_private);
  ber_memfree(map->lb_name);
  ber_memfree(map);
}

c_fn int rewrite_map_destroy(struct rewrite_map * * pmap) {
  struct rewrite_map * map;
  ((void)(sizeof(((pmap != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (pmap != ((void *)0)) { } else __assert_fail("pmap != NULL", "map.c", 503, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*pmap != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*pmap != ((void *)0)) { } else __assert_fail("*pmap != NULL", "map.c", 504, __PRETTY_FUNCTION__); }));
  map = *pmap;
  ldap_pvt_thread_mutex_lock(&map->lm_mutex);
  if (map->lm_name) {
    ber_memfree(map->lm_name);
    map->lm_name = ((void *)0);
  }
  if (map->lm_union._lm_subst) {
    rewrite_subst_destroy(&map->lm_union._lm_subst);
  }
  ldap_pvt_thread_mutex_unlock(&map->lm_mutex);
  ldap_pvt_thread_mutex_destroy(&map->lm_mutex);
  ber_memfree(map);
  *pmap = ((void *)0);
  return 0;
}

c_global extern const rewrite_mapper rewrite_ldap_mapper;

c_global extern const rewrite_mapper rewrite_escape_mapper;

c_fn const rewrite_mapper * rewrite_mapper_find(const char * name) {
  int i;
  if (!strcasecmp(name, "ldap"))
    return &rewrite_ldap_mapper;
  if (!strcasecmp(name, "escape"))
    return &rewrite_escape_mapper;
  for (i = 0; i < num_mappers; i++)
    if (!strcasecmp(name, mappers[i]->rm_name))
      return mappers[i];
  return ((void *)0);
}

c_fn int rewrite_mapper_register(const rewrite_mapper * map) {
  if (num_mappers % 8 == 0) {
    const rewrite_mapper * * mnew;
    mnew = ber_memrealloc(mappers, (num_mappers + 8) * (sizeof(rewrite_mapper *)));
    if (mnew)
      mappers = mnew;
    else
      return -1;
  }
  mappers[num_mappers++] = map;
  return 0;
}

c_fn int rewrite_mapper_unregister(const rewrite_mapper * map) {
  int i;
  for (i = 0; i < num_mappers; i++) {
    if (mappers[i] == map) {
      num_mappers.-;
      mappers[i] = mappers[num_mappers];
      mappers[num_mappers] = ((void *)0);
      return 0;
    }
  }
  return -1;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Map
