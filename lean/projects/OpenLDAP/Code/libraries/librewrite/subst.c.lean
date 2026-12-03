import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Subst

open C99

c_tu_begin sourceTU "libraries/librewrite/subst.c"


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

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto extern void syslog(int __pri, const char * __fmt, ...);

c_typedef int regoff_t;

c_typedef struct {
  regoff_t rm_so;
  regoff_t rm_eo;
} regmatch_t;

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

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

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

c_proto extern struct rewrite_map * rewrite_xmap_parse(struct rewrite_info * info, const char * s, const char * * end);

c_proto extern int rewrite_map_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_map * map, struct berval * key, struct berval * val);

c_proto extern int rewrite_xmap_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_map * map, struct berval * key, struct berval * val);

c_proto extern int rewrite_map_destroy(struct rewrite_map * * map);

c_proto extern int rewrite_xmap_destroy(struct rewrite_map * * map);

c_proto extern struct rewrite_subst * rewrite_subst_compile(struct rewrite_info * info, const char * result);

c_proto extern int rewrite_subst_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_subst * subst, const char * string, const regmatch_t * match, struct berval * val);

c_proto extern int rewrite_subst_destroy(struct rewrite_subst * * subst);

c_fn struct rewrite_subst * rewrite_subst_compile(struct rewrite_info * info, const char * str) {
  size_t subs_len;
  struct berval * subs = ((void *)0);
  struct berval * tmps;
  struct rewrite_submatch * submatch = ((void *)0);
  struct rewrite_submatch * tmpsm;
  struct rewrite_subst * s = ((void *)0);
  char * result;
  char * begin;
  char * p;
  int nsub = 0;
  int l;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "subst.c", 42, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "subst.c", 43, __PRETTY_FUNCTION__); }));
  result = ber_strdup(str);
  if (result == ((void *)0)) {
    return ((void *)0);
  }
  for (p = begin = result, subs_len = 0; p[0] != '\x00'; p++) {
    if (!((p[0]) == '$' || (p[0]) == '%')) {
      continue;
    }
    if (((p[1]) == '$' || (p[1]) == '%')) {
      (memmove((((char *)p)), ((&p[1])), ((strlen(p)))));
      continue;
    }
    tmps = (struct berval *)ber_memrealloc(subs, (sizeof(struct berval)) * (nsub + 1));
    if (tmps == ((void *)0)) {
      goto cleanup;
    }
    subs = tmps;
    subs[nsub].bv_val = ((void *)0);
    tmpsm = (struct rewrite_submatch *)ber_memrealloc(submatch, (sizeof(struct rewrite_submatch)) * (nsub + 1));
    if (tmpsm == ((void *)0)) {
      goto cleanup;
    }
    submatch = tmpsm;
    submatch[nsub].ls_type = 0;
    submatch[nsub].ls_map = ((void *)0);
    l = p - begin;
    if (l > 0) {
      subs_len += l;
      subs[nsub].bv_len = l;
      subs[nsub].bv_val = ber_memalloc(l + 1);
      if (subs[nsub].bv_val == ((void *)0)) {
        goto cleanup;
      }
      (memmove(((subs[nsub].bv_val)), ((begin)), ((l))));
      subs[nsub].bv_val[l] = '\x00';
    } else {
      subs[nsub].bv_val = ((void *)0);
      subs[nsub].bv_len = 0;
    }
    if (((*__ctype_b_loc())[(int)(((unsigned char)p[1]))] & (unsigned short)_ISdigit)) {
      int d = p[1] - '0';
      submatch[nsub].ls_submatch = d;
      if (p[2] != '{') {
        submatch[nsub].ls_type = 0;
        submatch[nsub].ls_map = ((void *)0);
        begin = ++p + 1;
      } else {
        struct rewrite_map * map;
        submatch[nsub].ls_type = 1;
        map = rewrite_xmap_parse(info, p + 3, (const char * *)&begin);
        if (map == ((void *)0)) {
          nsub++;
          goto cleanup;
        }
        submatch[nsub].ls_map = map;
        p = begin - 1;
      }
    } else
      if (p[1] == '{') {
        struct rewrite_map * map;
        map = rewrite_map_parse(info, p + 2, (const char * *)&begin);
        if (map == ((void *)0)) {
          nsub++;
          goto cleanup;
        }
        p = begin - 1;
        submatch[nsub].ls_type = 2;
        submatch[nsub].ls_map = map;
      } else
        if (p[1] == '%') {
          (memmove(((&p[1])), ((&p[2])), ((strlen(&p[1])))));
          continue;
        } else {
          nsub++;
          goto cleanup;
        }
    nsub++;
  }
  tmps = (struct berval *)ber_memrealloc(subs, (sizeof(struct berval)) * (nsub + 1));
  if (tmps == ((void *)0)) {
    goto cleanup;
  }
  subs = tmps;
  l = p - begin;
  if (l > 0) {
    subs_len += l;
    subs[nsub].bv_len = l;
    subs[nsub].bv_val = ber_memalloc(l + 1);
    if (subs[nsub].bv_val == ((void *)0)) {
      goto cleanup;
    }
    (memmove(((subs[nsub].bv_val)), ((begin)), ((l))));
    subs[nsub].bv_val[l] = '\x00';
  } else {
    subs[nsub].bv_val = ((void *)0);
    subs[nsub].bv_len = 0;
  }
  s = ber_memcalloc((sizeof(struct rewrite_subst)), 1);
  if (s == ((void *)0)) {
    nsub++;
    goto cleanup;
  }
  s->lt_subs_len = subs_len;
  s->lt_subs = subs;
  s->lt_num_submatch = nsub;
  s->lt_submatch = submatch;
  subs = ((void *)0);
  submatch = ((void *)0);
  cleanup:
  ;
  if (subs) {
    for (l = 0; l < nsub; l++) {
      ber_memfree(subs[l].bv_val);
    }
    ber_memfree(subs);
  }
  if (submatch) {
    for (l = 0; l < nsub; l++) {
      if (submatch[l].ls_map != ((void *)0)) {
        switch (submatch[l].ls_type) {
        case 1:
          rewrite_xmap_destroy(&submatch[l].ls_map);
        break;
        case 2:
          rewrite_map_destroy(&submatch[l].ls_map);
        break;
        default:
          ber_memfree(submatch[l].ls_map);
        break;
        }
      }
    }
    ber_memfree(submatch);
  }
  ber_memfree(result);
  return s;
}

c_fn static int submatch_copy(struct rewrite_submatch * submatch, const char * string, const regmatch_t * match, struct berval * val) {
  int c;
  int l;
  const char * s;
  ((void)(sizeof(((submatch != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (submatch != ((void *)0)) { } else __assert_fail("submatch != NULL", "subst.c", 259, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((submatch->ls_type == 0 || submatch->ls_type == 1) ? 1 : 0))), __c_stmt_expr({ if (submatch->ls_type == 0 || submatch->ls_type == 1) { } else __assert_fail("submatch->ls_type == REWRITE_SUBMATCH_ASIS || submatch->ls_type == REWRITE_SUBMATCH_XMAP", "subst.c", 261, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((string != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (string != ((void *)0)) { } else __assert_fail("string != NULL", "subst.c", 262, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((match != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (match != ((void *)0)) { } else __assert_fail("match != NULL", "subst.c", 263, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "subst.c", 264, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val->bv_val == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val->bv_val == ((void *)0)) { } else __assert_fail("val->bv_val == NULL", "subst.c", 265, __PRETTY_FUNCTION__); }));
  c = submatch->ls_submatch;
  if (match[c].rm_so < 0 || match[c].rm_eo < match[c].rm_so) {
    val->bv_len = 0;
    val->bv_val = ber_memalloc(1);
    if (val->bv_val == ((void *)0)) {
      return 80;
    }
    val->bv_val[0] = '\x00';
    return 0;
  }
  s = string + match[c].rm_so;
  l = match[c].rm_eo - match[c].rm_so;
  val->bv_len = l;
  val->bv_val = ber_memalloc(l + 1);
  if (val->bv_val == ((void *)0)) {
    return 80;
  }
  (memmove(((val->bv_val)), ((s)), ((l))));
  val->bv_val[l] = '\x00';
  return 0;
}

c_fn int rewrite_subst_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_subst * subst, const char * string, const regmatch_t * match, struct berval * val) {
  struct berval * submatch = ((void *)0);
  char * res = ((void *)0);
  int n = 0;
  int l;
  int cl;
  int rc = (0);
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "subst.c", 311, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((op != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (op != ((void *)0)) { } else __assert_fail("op != NULL", "subst.c", 312, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((subst != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (subst != ((void *)0)) { } else __assert_fail("subst != NULL", "subst.c", 313, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((string != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (string != ((void *)0)) { } else __assert_fail("string != NULL", "subst.c", 314, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((match != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (match != ((void *)0)) { } else __assert_fail("match != NULL", "subst.c", 315, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "subst.c", 316, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val->bv_val == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val->bv_val == ((void *)0)) { } else __assert_fail("val->bv_val == NULL", "subst.c", 318, __PRETTY_FUNCTION__); }));
  val->bv_val = ((void *)0);
  val->bv_len = 0;
  if (subst->lt_num_submatch > 0) {
    submatch = ber_memcalloc((sizeof(struct berval)), subst->lt_num_submatch);
    if (submatch == ((void *)0)) {
      return (-1);
    }
  }
  for (n = 0, l = 0; n < subst->lt_num_submatch; n++) {
    struct berval key = { 0, ((void *)0) };
    submatch[n].bv_val = ((void *)0);
    switch (subst->lt_submatch[n].ls_type) {
    case 0:
    case 1:
      rc = submatch_copy(&subst->lt_submatch[n], string, match, &key);
    if (rc != 0) {
      rc = (-1);
      goto cleanup;
    }
    break;
    case 2:
      switch (subst->lt_submatch[n].ls_map->lm_type) {
      case 260:
      case 263:
      case 264:
        rc = 0;
      break;
      default:
        rc = rewrite_subst_apply(info, op, subst->lt_submatch[n].ls_map->lm_union._lm_subst, string, match, &key);
      }
    if (rc != 0) {
      goto cleanup;
    }
    break;
    default:
      do {
        if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
          lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "Not Implemented\x0a");
        if (ldap_syslog & (((-1))))
          syslog(((ldap_syslog_level)), "Not Implemented\x0a");
      } while (0);
    rc = 80;
    break;
    }
    if (rc != 0) {
      rc = (-1);
      goto cleanup;
    }
    switch (subst->lt_submatch[n].ls_type) {
    case 0:
      submatch[n] = key;
    rc = 0;
    break;
    case 1:
      rc = rewrite_xmap_apply(info, op, subst->lt_submatch[n].ls_map, &key, &submatch[n]);
    ber_memfree(key.bv_val);
    key.bv_val = ((void *)0);
    break;
    case 2:
      rc = rewrite_map_apply(info, op, subst->lt_submatch[n].ls_map, &key, &submatch[n]);
    ber_memfree(key.bv_val);
    key.bv_val = ((void *)0);
    break;
    default:
      rc = 80;
    break;
    }
    if (rc != 0) {
      if (submatch[n].bv_val != ((void *)0)) {
        ber_memfree(submatch[n].bv_val);
        submatch[n].bv_val = ((void *)0);
      }
      rc = (-1);
      goto cleanup;
    }
    l += submatch[n].bv_len;
  }
  l += subst->lt_subs_len;
  res = ber_memalloc(l + 1);
  if (res == ((void *)0)) {
    rc = (-1);
    goto cleanup;
  }
  for (n = 0, cl = 0; n < subst->lt_num_submatch; n++) {
    if (subst->lt_subs[n].bv_val != ((void *)0)) {
      (memmove(((res + cl)), ((subst->lt_subs[n].bv_val)), ((subst->lt_subs[n].bv_len))));
      cl += subst->lt_subs[n].bv_len;
    }
    (memmove(((res + cl)), ((submatch[n].bv_val)), ((submatch[n].bv_len))));
    cl += submatch[n].bv_len;
  }
  if (subst->lt_subs[n].bv_val != ((void *)0)) {
    (memmove(((res + cl)), ((subst->lt_subs[n].bv_val)), ((subst->lt_subs[n].bv_len))));
    cl += subst->lt_subs[n].bv_len;
  }
  res[cl] = '\x00';
  val->bv_val = res;
  val->bv_len = l;
  cleanup:
  ;
  if (submatch) {
    for (; .-n >= 0; ) {
      if (submatch[n].bv_val) {
        ber_memfree(submatch[n].bv_val);
      }
    }
    ber_memfree(submatch);
  }
  return rc;
}

c_fn int rewrite_subst_destroy(struct rewrite_subst * * psubst) {
  int n;
  struct rewrite_subst * subst;
  ((void)(sizeof(((psubst != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (psubst != ((void *)0)) { } else __assert_fail("psubst != NULL", "subst.c", 494, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*psubst != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*psubst != ((void *)0)) { } else __assert_fail("*psubst != NULL", "subst.c", 495, __PRETTY_FUNCTION__); }));
  subst = *psubst;
  for (n = 0; n < subst->lt_num_submatch; n++) {
    if (subst->lt_subs[n].bv_val) {
      ber_memfree(subst->lt_subs[n].bv_val);
      subst->lt_subs[n].bv_val = ((void *)0);
    }
    switch (subst->lt_submatch[n].ls_type) {
    case 0:
      break;
    case 1:
      rewrite_xmap_destroy(&subst->lt_submatch[n].ls_map);
    break;
    case 2:
      rewrite_map_destroy(&subst->lt_submatch[n].ls_map);
    break;
    default:
      break;
    }
  }
  ber_memfree(subst->lt_submatch);
  subst->lt_submatch = ((void *)0);
  if (subst->lt_subs[n].bv_val) {
    ber_memfree(subst->lt_subs[n].bv_val);
    subst->lt_subs[n].bv_val = ((void *)0);
  }
  ber_memfree(subst->lt_subs);
  subst->lt_subs = ((void *)0);
  ber_memfree(subst);
  *psubst = ((void *)0);
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Subst
