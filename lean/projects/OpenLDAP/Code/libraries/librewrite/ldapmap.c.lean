import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Ldapmap

open C99

c_tu_begin sourceTU "libraries/librewrite/ldapmap.c"


c_typedef unsigned long size_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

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

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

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

c_proto extern struct berval * ber_dupbv(struct berval * dst, struct berval * src);

c_proto extern struct berval * ber_str2bv(const char * arg0, ber_len_t len, int duplicate, struct berval * bv);

c_proto extern char * ber_strdup(const char * arg0);

c_struct ldapcontrol {
  char * ldctl_oid;
  struct berval ldctl_value;
  char ldctl_iscritical;
};

c_typedef struct ldapcontrol LDAPControl;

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

c_proto extern int ldap_set_option(LDAP * ld, int option, const void * invalue);

c_proto extern int ldap_sasl_bind_s(LDAP * ld, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * serverctrls, LDAPControl * * clientctrls, struct berval * * servercredp);

c_proto extern int ldap_initialize(LDAP * * ldp, const char * url);

c_proto extern LDAPMessage * ldap_first_entry(LDAP * ld, LDAPMessage * chain);

c_proto extern int ldap_count_entries(LDAP * ld, LDAPMessage * chain);

c_proto extern char * ldap_get_dn(LDAP * ld, LDAPMessage * entry);

c_proto extern struct berval * * ldap_get_values_len(LDAP * ld, LDAPMessage * entry, const char * target);

c_proto extern void ldap_value_free_len(struct berval * * vals);

c_proto extern int ldap_msgfree(LDAPMessage * lm);

c_proto extern int ldap_search_ext_s(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPControl * * serverctrls, LDAPControl * * clientctrls, struct timeval * timeout, int sizelimit, LDAPMessage * * res);

c_proto extern int ldap_unbind_ext(LDAP * ld, LDAPControl * * serverctrls, LDAPControl * * clientctrls);

c_proto extern void ldap_memfree(void * p);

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

c_proto extern int lutil_atoix(int * v, const char * s, int x);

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

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_proto extern int ldap_pvt_thread_mutex_init(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex);

c_typedef enum { MAP_LDAP_UNKNOWN, MAP_LDAP_EVERYTIME, MAP_LDAP_NOW, MAP_LDAP_LATER } bindwhen_t;

c_struct ldap_map_data {
  char * lm_url;
  LDAPURLDesc * lm_lud;
  int lm_version;
  char * lm_binddn;
  struct berval lm_cred;
  bindwhen_t lm_when;
  LDAP * lm_ld;
  int lm_wantdn;
  char * lm_attrs[2];
  ldap_pvt_thread_mutex_t lm_mutex;
};

c_fn static void map_ldap_free(struct ldap_map_data * data) {
  ((void)(sizeof(((data != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (data != ((void *)0)) { } else __assert_fail("data != NULL", "ldapmap.c", 60, __PRETTY_FUNCTION__); }));
  if (data->lm_url != ((void *)0)) {
    ber_memfree(data->lm_url);
  }
  if (data->lm_lud != ((void *)0)) {
    ldap_free_urldesc(data->lm_lud);
  }
  if (data->lm_binddn != ((void *)0)) {
    ber_memfree(data->lm_binddn);
  }
  if (data->lm_cred.bv_val != ((void *)0)) {
    memset(data->lm_cred.bv_val, 0, data->lm_cred.bv_len);
    ber_memfree(data->lm_cred.bv_val);
    data->lm_cred.bv_val = ((void *)0);
    data->lm_cred.bv_len = 0;
  }
  if (data->lm_ld != ((void *)0)) {
    ldap_unbind_ext(data->lm_ld, ((void *)0), ((void *)0));
  }
  ber_memfree(data);
}

c_fn static void * map_ldap_parse(const char * fname, int lineno, int argc, char * * argv) {
  struct ldap_map_data * data;
  char * p;
  char * uri;
  ((void)(sizeof(((fname != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (fname != ((void *)0)) { } else __assert_fail("fname != NULL", "ldapmap.c", 99, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((argv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (argv != ((void *)0)) { } else __assert_fail("argv != NULL", "ldapmap.c", 100, __PRETTY_FUNCTION__); }));
  data = ber_memcalloc((sizeof(struct ldap_map_data)), 1);
  if (data == ((void *)0)) {
    return ((void *)0);
  }
  if (argc < 1) {
    do {
      if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
        lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] ldap map needs URI\x0a", fname, lineno);
      if (ldap_syslog & (((-1))))
        syslog(((ldap_syslog_level)), "[%s:%d] ldap map needs URI\x0a", fname, lineno);
    } while (0);
    ber_memfree(data);
    return ((void *)0);
  }
  uri = argv[0];
  if (strncasecmp(uri, "uri=", ((sizeof(("uri="))) - 1)) == 0) {
    uri += ((sizeof(("uri="))) - 1);
  }
  data->lm_url = ber_strdup(uri);
  if (data->lm_url == ((void *)0)) {
    map_ldap_free(data);
    return ((void *)0);
  }
  if (ldap_url_parse(uri, &data->lm_lud) != 0) {
    do {
      if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
        lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] illegal URI '%s'\x0a", fname, lineno, argv[0]);
      if (ldap_syslog & (((-1))))
        syslog(((ldap_syslog_level)), "[%s:%d] illegal URI '%s'\x0a", fname, lineno, argv[0]);
    } while (0);
    map_ldap_free(data);
    return ((void *)0);
  }
  p = strchr(data->lm_url, '/');
  ((void)(sizeof(((p[1] == '/') ? 1 : 0))), __c_stmt_expr({ if (p[1] == '/') { } else __assert_fail("p[ 1 ] == '/'", "ldapmap.c", 136, __PRETTY_FUNCTION__); }));
  if ((p = strchr(p + 2, '/')) != ((void *)0)) {
    p[0] = '\x00';
  }
  if (data->lm_lud->lud_attrs == ((void *)0) || data->lm_lud->lud_attrs[0] == ((void *)0)) {
    data->lm_attrs[0] = "1.1";
    data->lm_wantdn = 1;
  } else {
    if (data->lm_lud->lud_attrs[1] != ((void *)0)) {
      do {
        if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
          lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] only one attribute allowed in URI\x0a", fname, lineno);
        if (ldap_syslog & (((-1))))
          syslog(((ldap_syslog_level)), "[%s:%d] only one attribute allowed in URI\x0a", fname, lineno);
      } while (0);
      map_ldap_free(data);
      return ((void *)0);
    }
    if (strcasecmp(data->lm_lud->lud_attrs[0], "dn") == 0 || strcasecmp(data->lm_lud->lud_attrs[0], "entryDN") == 0) {
      ldap_memfree(data->lm_lud->lud_attrs[0]);
      ldap_memfree(data->lm_lud->lud_attrs);
      data->lm_lud->lud_attrs = ((void *)0);
      data->lm_attrs[0] = "1.1";
      data->lm_wantdn = 1;
    } else {
      data->lm_attrs[0] = data->lm_lud->lud_attrs[0];
    }
  }
  data->lm_attrs[1] = ((void *)0);
  data->lm_version = 3;
  for (argc.-, argv++; argc > 0; argc.-, argv++) {
    if (strncasecmp(argv[0], "binddn=", ((sizeof(("binddn="))) - 1)) == 0) {
      char * p = argv[0] + ((sizeof(("binddn="))) - 1);
      int l;
      if (p[0] == '"' || p[0] == '\x27') {
        char q = p[0];
        l = strlen(p) - 2;
        p++;
        if (l < 0 || p[l] != q) {
          map_ldap_free(data);
          return ((void *)0);
        }
      } else {
        l = strlen(p);
      }
      if (data->lm_binddn != ((void *)0)) {
        ber_memfree(data->lm_binddn);
        data->lm_binddn = ((void *)0);
      }
      data->lm_binddn = ber_strdup(p);
      if (data->lm_binddn == ((void *)0)) {
        map_ldap_free(data);
        return ((void *)0);
      }
      if (data->lm_binddn[l] == '"' || data->lm_binddn[l] == '\x27') {
        data->lm_binddn[l] = '\x00';
      }
    } else
      if (strncasecmp(argv[0], "bindpw=", ((sizeof(("bindpw="))) - 1)) == 0) {
        if (data->lm_cred.bv_val != ((void *)0)) {
          memset(data->lm_cred.bv_val, 0, data->lm_cred.bv_len);
          ber_memfree(data->lm_cred.bv_val);
          data->lm_cred.bv_val = ((void *)0);
          data->lm_cred.bv_len = 0;
        }
        ber_str2bv(argv[0] + ((sizeof(("bindpw="))) - 1), 0, 1, &data->lm_cred);
        if (data->lm_cred.bv_val == ((void *)0)) {
          map_ldap_free(data);
          return ((void *)0);
        }
      } else
        if (strncasecmp(argv[0], "credentials=", ((sizeof(("credentials="))) - 1)) == 0) {
          if (data->lm_cred.bv_val != ((void *)0)) {
            memset(data->lm_cred.bv_val, 0, data->lm_cred.bv_len);
            ber_memfree(data->lm_cred.bv_val);
            data->lm_cred.bv_val = ((void *)0);
            data->lm_cred.bv_len = 0;
          }
          ber_str2bv(argv[0] + ((sizeof(("credentials="))) - 1), 0, 1, &data->lm_cred);
          if (data->lm_cred.bv_val == ((void *)0)) {
            map_ldap_free(data);
            return ((void *)0);
          }
        } else
          if (strncasecmp(argv[0], "bindwhen=", ((sizeof(("bindwhen="))) - 1)) == 0) {
            char * p = argv[0] + ((sizeof(("bindwhen="))) - 1);
            if (strcasecmp(p, "now") == 0) {
              int rc;
              data->lm_when = MAP_LDAP_NOW;
              if (data->lm_ld != ((void *)0)) {
                ldap_unbind_ext(data->lm_ld, ((void *)0), ((void *)0));
                data->lm_ld = ((void *)0);
              }
              rc = ldap_initialize(&data->lm_ld, data->lm_url);
              if (rc != 0) {
                map_ldap_free(data);
                return ((void *)0);
              }
              ldap_set_option(data->lm_ld, 17, (void *)&data->lm_version);
              ldap_pvt_thread_mutex_init(&data->lm_mutex);
            } else
              if (strcasecmp(p, "later") == 0) {
                data->lm_when = MAP_LDAP_LATER;
                ldap_pvt_thread_mutex_init(&data->lm_mutex);
              } else
                if (strcasecmp(p, "everytime") == 0) {
                  data->lm_when = MAP_LDAP_EVERYTIME;
                } else {
                }
          } else
            if (strncasecmp(argv[0], "version=", ((sizeof(("version="))) - 1)) == 0) {
              if (lutil_atoix((&data->lm_version), (argv[0] + ((sizeof(("version="))) - 1)), 10)) {
                map_ldap_free(data);
                return ((void *)0);
              }
              switch (data->lm_version) {
              case 2:
              case 3:
                break;
              default:
                do {
                  if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                    lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] unknown version %s\x0a", fname, lineno, argv[0] + ((sizeof(("version="))) - 1));
                  if (ldap_syslog & (((-1))))
                    syslog(((ldap_syslog_level)), "[%s:%d] unknown version %s\x0a", fname, lineno, argv[0] + ((sizeof(("version="))) - 1));
                } while (0);
              map_ldap_free(data);
              return ((void *)0);
              }
            } else {
              do {
                if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                  lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] unknown option %s (ignored)\x0a", fname, lineno, argv[0]);
                if (ldap_syslog & (((-1))))
                  syslog(((ldap_syslog_level)), "[%s:%d] unknown option %s (ignored)\x0a", fname, lineno, argv[0]);
              } while (0);
            }
  }
  if (data->lm_when == MAP_LDAP_UNKNOWN) {
    data->lm_when = MAP_LDAP_EVERYTIME;
  }
  return (void *)data;
}

c_fn static int map_ldap_apply(void * private, const char * filter, struct berval * val) {
  LDAP * ld;
  LDAPMessage * res = ((void *)0);
  LDAPMessage * entry;
  int rc;
  struct ldap_map_data * data = private;
  LDAPURLDesc * lud = data->lm_lud;
  int first_try = 1;
  int set_version = 0;
  ((void)(sizeof(((private != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (private != ((void *)0)) { } else __assert_fail("private != NULL", "ldapmap.c", 324, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((filter != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (filter != ((void *)0)) { } else __assert_fail("filter != NULL", "ldapmap.c", 325, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "ldapmap.c", 326, __PRETTY_FUNCTION__); }));
  val->bv_val = ((void *)0);
  val->bv_len = 0;
  if (data->lm_when == MAP_LDAP_EVERYTIME) {
    rc = ldap_initialize(&ld, data->lm_url);
    set_version = 1;
  } else {
    ldap_pvt_thread_mutex_lock(&data->lm_mutex);
    rc = 0;
    if (data->lm_when == MAP_LDAP_LATER && data->lm_ld == ((void *)0)) {
      rc = ldap_initialize(&data->lm_ld, data->lm_url);
      set_version = 1;
    }
    ld = data->lm_ld;
  }
  if (rc != 0) {
    rc = 80;
    goto rc_return;
  }
  do_bind:
  ;
  if (set_version) {
    ldap_set_option(ld, 17, (void *)&data->lm_version);
    set_version = 0;
  }
  if (data->lm_binddn != ((void *)0)) {
    rc = ldap_sasl_bind_s(ld, data->lm_binddn, ((char *)0), &data->lm_cred, ((void *)0), ((void *)0), ((void *)0));
    if (rc == (-1) && first_try) {
      first_try = 0;
      ldap_unbind_ext(ld, ((void *)0), ((void *)0));
      ld = ((void *)0);
      if (ldap_initialize(&ld, data->lm_url) != 0) {
        rc = 80;
        goto rc_return;
      }
      set_version = 1;
      goto do_bind;
    } else
      if (rc != 0) {
        rc = 80;
        goto rc_return;
      }
  }
  rc = ldap_search_ext_s(ld, lud->lud_dn, lud->lud_scope, (char *)filter, data->lm_attrs, 0, ((void *)0), ((void *)0), ((void *)0), 1, &res);
  if (rc == (-1) && first_try) {
    first_try = 0;
    ldap_unbind_ext(ld, ((void *)0), ((void *)0));
    ld = ((void *)0);
    if (ldap_initialize(&ld, data->lm_url) != 0) {
      rc = 80;
      goto rc_return;
    }
    set_version = 1;
    ldap_msgfree(res);
    res = ((void *)0);
    goto do_bind;
  } else
    if (rc != 0) {
      rc = 80;
      goto rc_return;
    }
  if (ldap_count_entries(ld, res) != 1) {
    rc = 80;
    goto rc_return;
  }
  entry = ldap_first_entry(ld, res);
  ((void)(sizeof(((entry != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (entry != ((void *)0)) { } else __assert_fail("entry != NULL", "ldapmap.c", 409, __PRETTY_FUNCTION__); }));
  if (data->lm_wantdn == 1) {
    val->bv_val = ldap_get_dn(ld, entry);
    if (val->bv_val != ((void *)0)) {
      val->bv_len = strlen(val->bv_val);
    }
  } else {
    struct berval * * values;
    values = ldap_get_values_len(ld, entry, data->lm_attrs[0]);
    if (values != ((void *)0)) {
      if (values[0] != ((void *)0) && values[0]->bv_val != ((void *)0)) {
        ber_dupbv(val, values[0]);
      }
      ldap_value_free_len(values);
    }
  }
  if (val->bv_val == ((void *)0)) {
    rc = 80;
    goto rc_return;
  }
  rc_return:
  ;
  ldap_msgfree(res);
  if (data->lm_when == MAP_LDAP_EVERYTIME) {
    if (ld != ((void *)0)) {
      ldap_unbind_ext(ld, ((void *)0), ((void *)0));
    }
  } else {
    data->lm_ld = ld;
    ldap_pvt_thread_mutex_unlock(&data->lm_mutex);
  }
  return rc;
}

c_fn static int map_ldap_destroy(void * private) {
  struct ldap_map_data * data = private;
  ((void)(sizeof(((private != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (private != ((void *)0)) { } else __assert_fail("private != NULL", "ldapmap.c", 470, __PRETTY_FUNCTION__); }));
  map_ldap_free(data);
  return 0;
}

c_global const rewrite_mapper rewrite_ldap_mapper = { "ldap", map_ldap_parse, map_ldap_apply, map_ldap_destroy };

c_tu_end sourceTU

end OpenLDAP.Librewrite.Ldapmap
