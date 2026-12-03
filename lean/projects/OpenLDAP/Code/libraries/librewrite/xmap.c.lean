import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Xmap

open C99

c_tu_begin sourceTU "libraries/librewrite/xmap.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __uid_t;

c_typedef unsigned int __gid_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern char * fgets(char *restrict, int, FILE *restrict) __attribute__((nonnull(3)));"
c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

c_pp "extern void rewind(FILE *) __attribute__((nonnull(1)));"
c_proto extern void rewind(FILE * __stream);

c_struct passwd {
  char * pw_name;
  char * pw_passwd;
  __uid_t pw_uid;
  __gid_t pw_gid;
  char * pw_gecos;
  char * pw_dir;
  char * pw_shell;
};

c_pp "extern struct passwd * getpwnam(const char *) __attribute__((nonnull(1)));"
c_proto extern struct passwd * getpwnam(const char * __name);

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

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strtok(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(2)));"
c_proto extern char * strtok(char * __s, const char * __delim);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_proto extern void syslog(int __pri, const char * __fmt, ...);

c_typedef unsigned long ber_len_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memcalloc(ber_len_t n, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern char * ber_strdup(const char * arg0);

c_fwd struct ldapmsg;

c_typedef struct ldapmsg LDAPMessage;

c_fwd struct ldap;

c_typedef struct ldap LDAP;

c_struct ldap_url_desc {
  struct ldap_url_desc * lud_next;
  char * lud_scheme;
  char * lud_host;
  int lud_port;
  char * lud_dn;
  char * * lud_attrs;
  int lud_scope;
  char * lud_filter;
  char * * lud_exts;
  int lud_crit_exts;
};

c_typedef struct ldap_url_desc LDAPURLDesc;

c_proto extern LDAP * ldap_init(const char * host, int port);

c_proto extern LDAPMessage * ldap_first_entry(LDAP * ld, LDAPMessage * chain);

c_proto extern int ldap_count_entries(LDAP * ld, LDAPMessage * chain);

c_proto extern char * ldap_get_dn(LDAP * ld, LDAPMessage * entry);

c_proto extern char * * ldap_get_values(LDAP * ld, LDAPMessage * entry, const char * target);

c_proto extern void ldap_value_free(char * * vals);

c_proto extern int ldap_msgfree(LDAPMessage * lm);

c_proto extern int ldap_search_s(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPMessage * * res);

c_proto extern int ldap_unbind(LDAP * ld);

c_proto extern int ldap_url_parse(const char * url, LDAPURLDesc * * ludpp);

c_proto extern void ldap_free_urldesc(LDAPURLDesc * ludp);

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

c_proto extern int ldap_pvt_thread_mutex_init(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_destroy(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex);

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

c_proto extern struct rewrite_map * rewrite_xmap_parse(struct rewrite_info * info, const char * s, const char * * end);

c_proto extern int rewrite_xmap_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_map * map, struct berval * key, struct berval * val);

c_proto extern int rewrite_xmap_destroy(struct rewrite_map * * map);

c_global ldap_pvt_thread_mutex_t xpasswd_mutex;

c_global static int xpasswd_mutex_init = 0;

c_fn struct rewrite_map * rewrite_xmap_parse(struct rewrite_info * info, const char * s, const char * * currpos) {
  struct rewrite_map * map;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "xmap.c", 54, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((s != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s != ((void *)0)) { } else __assert_fail("s != NULL", "xmap.c", 55, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((currpos != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (currpos != ((void *)0)) { } else __assert_fail("currpos != NULL", "xmap.c", 56, __PRETTY_FUNCTION__); }));
  do {
    if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & ((4)))
      lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), ((4)), "rewrite_xmap_parse: %s\x0a", s);
    if (ldap_syslog & ((4)))
      syslog(((ldap_syslog_level)), "rewrite_xmap_parse: %s\x0a", s);
  } while (0);
  *currpos = ((void *)0);
  map = ber_memcalloc((sizeof(struct rewrite_map)), 1);
  if (map == ((void *)0)) {
    do {
      if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
        lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "rewrite_xmap_parse: calloc failed\x0a");
      if (ldap_syslog & (((-1))))
        syslog(((ldap_syslog_level)), "rewrite_xmap_parse: calloc failed\x0a");
    } while (0);
    return ((void *)0);
  }
  if (strncasecmp(s, "xpasswd", 7) == 0) {
    map->lm_type = 2;
    map->lm_name = ber_strdup("xpasswd");
    if (map->lm_name == ((void *)0)) {
      ber_memfree(map);
      return ((void *)0);
    }
    if (s[7] != '}') {
      ber_memfree(map->lm_name);
      ber_memfree(map);
      return ((void *)0);
    }
    *currpos = s + 8;
    if (!xpasswd_mutex_init) {
      if (ldap_pvt_thread_mutex_init(&xpasswd_mutex)) {
        ber_memfree(map->lm_name);
        ber_memfree(map);
        return ((void *)0);
      }
    }
    ++xpasswd_mutex_init;
    return map;
  } else
    if (strncasecmp(s, "xfile", 5) == 0) {
      char * filename;
      const char * p;
      int l;
      int c = 5;
      map->lm_type = 1;
      if (s[c] != '(') {
        ber_memfree(map);
        return ((void *)0);
      }
      c++;
      if (s[c] != '/') {
        ber_memfree(map);
        return ((void *)0);
      }
      for (p = s + c; p[0] != '\x00' && p[0] != ')'; p++)
        ;
      if (p[0] != ')') {
        ber_memfree(map);
        return ((void *)0);
      }
      l = p - s - c;
      filename = ber_memcalloc((sizeof(char)), l + 1);
      if (filename == ((void *)0)) {
        ber_memfree(map);
        return ((void *)0);
      }
      (memmove(((filename)), ((s + c)), ((l))));
      filename[l] = '\x00';
      map->lm_union._lm_args = (void *)fopen(filename, "r");
      ber_memfree(filename);
      if (map->lm_union._lm_args == ((void *)0)) {
        ber_memfree(map);
        return ((void *)0);
      }
      *currpos = p + 1;
      if (ldap_pvt_thread_mutex_init(&map->lm_mutex)) {
        fclose((FILE *)map->lm_union._lm_args);
        ber_memfree(map);
        return ((void *)0);
      }
      return map;
    } else
      if (strncasecmp(s, "xldap", 5) == 0) {
        char * p;
        char * url;
        int l;
        int rc;
        int c = 5;
        LDAPURLDesc * lud;
        if (s[c] != '(') {
          ber_memfree(map);
          return ((void *)0);
        }
        c++;
        p = strchr(s, '}');
        if (p == ((void *)0) || p - s <= c) {
          ber_memfree(map);
          return ((void *)0);
        }
        p.-;
        *currpos = p + 2;
        l = p - s - c;
        url = ber_memcalloc((sizeof(char)), l + 3);
        if (url == ((void *)0)) {
          ber_memfree(map);
          return ((void *)0);
        }
        (memmove(((url)), ((s + c)), ((l))));
        url[l] = '\x00';
        p = strchr(url, '%');
        if (p != ((void *)0)) {
          (memmove(((p + 3)), ((p + 1)), ((strlen(p + 1) + 1))));
          p[1] = '2';
          p[2] = '5';
        }
        rc = ldap_url_parse(url, &lud);
        ber_memfree(url);
        if (rc != 0 || lud->lud_filter == ((void *)0) || lud->lud_attrs == ((void *)0) || lud->lud_attrs[0] == ((void *)0)) {
          if (rc == 0) {
            ldap_free_urldesc(lud);
          }
          ber_memfree(map);
          return ((void *)0);
        }
        ((void)(sizeof(((lud != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lud != ((void *)0)) { } else __assert_fail("lud != NULL", "xmap.c", 222, __PRETTY_FUNCTION__); }));
        map->lm_union._lm_args = (void *)lud;
        map->lm_type = 3;
        if (ldap_pvt_thread_mutex_init(&map->lm_mutex)) {
          ldap_free_urldesc(lud);
          ber_memfree(map);
          return ((void *)0);
        }
        return map;
      }
  ber_memfree(map);
  return ((void *)0);
}

c_fn int rewrite_xmap_apply(struct rewrite_info * info, struct rewrite_op * op, struct rewrite_map * map, struct berval * key, struct berval * val) {
  int rc = 0;
  ((void)(sizeof(((info != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (info != ((void *)0)) { } else __assert_fail("info != NULL", "xmap.c", 260, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((op != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (op != ((void *)0)) { } else __assert_fail("op != NULL", "xmap.c", 261, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((map != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (map != ((void *)0)) { } else __assert_fail("map != NULL", "xmap.c", 262, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((key != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (key != ((void *)0)) { } else __assert_fail("key != NULL", "xmap.c", 263, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "xmap.c", 264, __PRETTY_FUNCTION__); }));
  val->bv_val = ((void *)0);
  val->bv_len = 0;
  switch (map->lm_type) {
  case 2:
    {
      struct passwd * pwd;
      ldap_pvt_thread_mutex_lock(&xpasswd_mutex);
      pwd = getpwnam(key->bv_val);
      if (pwd == ((void *)0)) {
        ldap_pvt_thread_mutex_unlock(&xpasswd_mutex);
        rc = 32;
        break;
      }
      if (pwd->pw_gecos != ((void *)0) && pwd->pw_gecos[0] != '\x00') {
        int l = strlen(pwd->pw_gecos);
        val->bv_val = ber_strdup(pwd->pw_gecos);
        val->bv_len = l;
      } else {
        val->bv_val = ber_strdup(key->bv_val);
        val->bv_len = key->bv_len;
      }
      ldap_pvt_thread_mutex_unlock(&xpasswd_mutex);
      if (val->bv_val == ((void *)0)) {
        rc = 80;
      }
      break;
    }
  case 1:
    {
      char buf[1024];
      if (map->lm_union._lm_args == ((void *)0)) {
        rc = 80;
        break;
      }
      ldap_pvt_thread_mutex_lock(&map->lm_mutex);
      rewind((FILE *)map->lm_union._lm_args);
      while (fgets(buf, (sizeof((buf))), (FILE *)map->lm_union._lm_args)) {
        char * p;
        int blen;
        blen = strlen(buf);
        if (blen > 0 && buf[blen - 1] == '\x0a') {
          buf[blen - 1] = '\x00';
        }
        p = strtok(buf, " ");
        if (p == ((void *)0)) {
          ldap_pvt_thread_mutex_unlock(&map->lm_mutex);
          rc = 80;
          goto rc_return;
        }
        if (strcasecmp(p, key->bv_val) == 0 && (p = strtok(((void *)0), ""))) {
          val->bv_val = ber_strdup(p);
          if (val->bv_val == ((void *)0)) {
            ldap_pvt_thread_mutex_unlock(&map->lm_mutex);
            rc = 80;
            goto rc_return;
          }
          val->bv_len = strlen(p);
          ldap_pvt_thread_mutex_unlock(&map->lm_mutex);
          goto rc_return;
        }
      }
      ldap_pvt_thread_mutex_unlock(&map->lm_mutex);
      rc = 80;
      break;
    }
  case 3:
    {
      LDAP * ld;
      char filter[1024];
      LDAPMessage * res = ((void *)0);
      LDAPMessage * entry;
      LDAPURLDesc * lud = (LDAPURLDesc *)map->lm_union._lm_args;
      int attrsonly = 0;
      char * * values;
      ((void)(sizeof(((lud != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lud != ((void *)0)) { } else __assert_fail("lud != NULL", "xmap.c", 382, __PRETTY_FUNCTION__); }));
      ld = ldap_init(lud->lud_host, lud->lud_port);
      if (ld == ((void *)0)) {
        rc = 80;
        goto rc_return;
      }
      {
        const char * fp = lud->lud_filter;
        size_t out = 0;
        int used = 0;
        while (*fp != '\x00') {
          if (*fp == '%') {
            if (fp[1] == '%') {
              if (out + 1 >= (sizeof((filter)))) {
                ldap_unbind(ld);
                rc = 80;
                goto rc_return;
              }
              filter[out++] = '%';
              fp += 2;
            } else
              if (fp[1] == 's' && !used) {
                if (key->bv_len >= (sizeof((filter))) - out) {
                  ldap_unbind(ld);
                  rc = 80;
                  goto rc_return;
                }
                (memmove(((filter + out)), ((key->bv_val)), ((key->bv_len))));
                out += key->bv_len;
                used = 1;
                fp += 2;
              } else {
                ldap_unbind(ld);
                rc = 80;
                goto rc_return;
              }
          } else {
            if (out + 1 >= (sizeof((filter)))) {
              ldap_unbind(ld);
              rc = 80;
              goto rc_return;
            }
            filter[out++] = *fp++;
          }
        }
        filter[out] = '\x00';
      }
      if (strcasecmp(lud->lud_attrs[0], "dn") == 0) {
        attrsonly = 1;
      }
      rc = ldap_search_s(ld, lud->lud_dn, lud->lud_scope, filter, lud->lud_attrs, attrsonly, &res);
      if (rc != 0) {
        if (res != ((void *)0)) {
          ldap_msgfree(res);
        }
        ldap_unbind(ld);
        rc = 80;
        goto rc_return;
      }
      if (ldap_count_entries(ld, res) != 1) {
        ldap_msgfree(res);
        ldap_unbind(ld);
        rc = 80;
        goto rc_return;
      }
      entry = ldap_first_entry(ld, res);
      if (entry == ((void *)0)) {
        ldap_msgfree(res);
        ldap_unbind(ld);
        rc = 80;
        goto rc_return;
      }
      if (attrsonly == 1) {
        val->bv_val = ldap_get_dn(ld, entry);
      } else {
        values = ldap_get_values(ld, entry, lud->lud_attrs[0]);
        if (values != ((void *)0)) {
          if (values[0] != ((void *)0)) {
            val->bv_val = ber_strdup(values[0]);
          }
          ldap_value_free(values);
        }
      }
      ldap_msgfree(res);
      ldap_unbind(ld);
      if (val->bv_val == ((void *)0)) {
        rc = 80;
        goto rc_return;
      }
      val->bv_len = strlen(val->bv_val);
      rc = 0;
    }
  break;
  }
  rc_return:
  ;
  return rc;
}

c_fn int rewrite_xmap_destroy(struct rewrite_map * * pmap) {
  struct rewrite_map * map;
  ((void)(sizeof(((pmap != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (pmap != ((void *)0)) { } else __assert_fail("pmap != NULL", "xmap.c", 502, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*pmap != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*pmap != ((void *)0)) { } else __assert_fail("*pmap != NULL", "xmap.c", 503, __PRETTY_FUNCTION__); }));
  map = *pmap;
  switch (map->lm_type) {
  case 2:
    .-xpasswd_mutex_init;
  if (!xpasswd_mutex_init) {
    ldap_pvt_thread_mutex_destroy(&xpasswd_mutex);
  }
  break;
  case 1:
    ldap_pvt_thread_mutex_lock(&map->lm_mutex);
  if (map->lm_union._lm_args) {
    fclose((FILE *)map->lm_union._lm_args);
    map->lm_union._lm_args = ((void *)0);
  }
  ldap_pvt_thread_mutex_unlock(&map->lm_mutex);
  ldap_pvt_thread_mutex_destroy(&map->lm_mutex);
  break;
  case 3:
    ldap_pvt_thread_mutex_lock(&map->lm_mutex);
  if (map->lm_union._lm_args) {
    ldap_free_urldesc((LDAPURLDesc *)map->lm_union._lm_args);
    map->lm_union._lm_args = ((void *)0);
  }
  ldap_pvt_thread_mutex_unlock(&map->lm_mutex);
  ldap_pvt_thread_mutex_destroy(&map->lm_mutex);
  break;
  default:
    break;
  }
  ber_memfree(map->lm_name);
  ber_memfree(map);
  *pmap = ((void *)0);
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Librewrite.Xmap
