import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Librewrite.Escapemap

open C99

c_tu_begin sourceTU "libraries/librewrite/escapemap.c"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_proto extern void syslog(int __pri, const char * __fmt, ...);

c_typedef unsigned long ber_len_t;

c_typedef long ber_slen_t;

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void * ber_memcalloc(ber_len_t n, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern struct berval * ber_dupbv(struct berval * dst, struct berval * src);

c_proto extern struct berval * ber_str2bv(const char * arg0, ber_len_t len, int duplicate, struct berval * bv);

c_struct ldap_ava {
  struct berval la_attr;
  struct berval la_value;
  unsigned int la_flags;
  void * la_private;
};

c_typedef struct ldap_ava LDAPAVA;

c_typedef LDAPAVA * * LDAPRDN;

c_typedef LDAPRDN * LDAPDN;

c_proto extern void ldap_dnfree(LDAPDN dn);

c_proto extern int ldap_bv2dn(struct berval * bv, LDAPDN * dn, unsigned int flags);

c_proto extern int ldap_dn2bv(LDAPDN dn, struct berval * bv, unsigned int flags);

c_proto extern int ldap_bv2escaped_filter_value(struct berval * in, struct berval * out);

c_global extern int ldap_syslog;

c_global extern int ldap_syslog_level;

c_proto extern void lutil_debug(int debug, int level, const char * fmt, ...);

c_struct ldapoptions_prefix {
  short ldo_valid;
  int ldo_debug;
};

c_fwd struct ldapoptions;

c_global extern struct ldapoptions ldap_int_global_options;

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

c_proto extern ber_slen_t ldap_pvt_filter_value_unescape(char * filter);

c_typedef_fn int escape_fn(struct berval *, struct berval *);

c_struct escape_map_data {
  escape_fn * * fn;
};

c_fn static int map_escape_to_filter(struct berval * input, struct berval * output) {
  int rc = ldap_bv2escaped_filter_value(input, output);
  if (rc == 0 && output->bv_val == ((void *)0)) {
    if (ber_str2bv("", 0, 1, output) == ((void *)0)) {
      return 80;
    }
  }
  return rc;
}

c_fn static int map_unescape_filter(struct berval * input, struct berval * output) {
  ber_slen_t len;
  if (ber_dupbv(output, input) == ((void *)0)) {
    return 80;
  }
  if (output->bv_val == ((void *)0)) {
    if (ber_str2bv("", 0, 1, output) == ((void *)0)) {
      return 80;
    }
    return 0;
  }
  len = ldap_pvt_filter_value_unescape(output->bv_val);
  if (len < 0) {
    ber_memfree(output->bv_val);
    do {
      (output)->bv_len = 0;
      (output)->bv_val = ((void *)0);
    } while (0);
    return 80;
  }
  output->bv_len = len;
  return 0;
}

c_fn static int map_escape_to_dn(struct berval * input, struct berval * output) {
  LDAPAVA ava = { { ((sizeof(("uid"))) - 1), (char *)("uid") }, *input, 1U, 0 };
  LDAPAVA * ava_[2] = { &ava, ((void *)0) };
  LDAPRDN rdn[2] = { ava_, ((void *)0) };
  LDAPDN dn = rdn;
  struct berval dnstr;
  char * p;
  int rc;
  rc = ldap_dn2bv(dn, &dnstr, 16U);
  if (rc != 0) {
    return 80;
  }
  p = strchr(dnstr.bv_val, '=');
  p++;
  output->bv_len = dnstr.bv_len - (p - dnstr.bv_val);
  output->bv_val = ber_memalloc(output->bv_len + 1);
  if (output->bv_val == ((void *)0)) {
    ber_memfree(dnstr.bv_val);
    return 80;
  }
  memcpy(output->bv_val, p, output->bv_len);
  output->bv_val[output->bv_len] = '\x00';
  ber_memfree(dnstr.bv_val);
  return 0;
}

c_fn static int map_unescape_dn(struct berval * input, struct berval * output) {
  LDAPDN dn;
  struct berval fake_dn;
  char * p;
  int rc = 0;
  fake_dn.bv_len = ((sizeof(("uid="))) - 1) + input->bv_len;
  fake_dn.bv_val = p = ber_memalloc(fake_dn.bv_len + 1);
  if (p == ((void *)0)) {
    return 80;
  }
  memcpy(p, "uid=", ((sizeof(("uid="))) - 1));
  p += ((sizeof(("uid="))) - 1);
  memcpy(p, input->bv_val, input->bv_len);
  fake_dn.bv_val[fake_dn.bv_len] = '\x00';
  if (ldap_bv2dn(&fake_dn, &dn, 16U) != 0) {
    ber_memfree(fake_dn.bv_val);
    return 80;
  }
  if (ber_dupbv(output, &dn[0][0]->la_value) == ((void *)0)) {
    rc = 80;
  }
  ldap_dnfree(dn);
  ber_memfree(fake_dn.bv_val);
  return rc;
}

c_fn static void * map_escape_parse(const char * fname, int lineno, int argc, char * * argv) {
  escape_fn * * fns;
  int i;
  ((void)(sizeof(((fname != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (fname != ((void *)0)) { } else __assert_fail("fname != NULL", "escapemap.c", 157, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((argv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (argv != ((void *)0)) { } else __assert_fail("argv != NULL", "escapemap.c", 158, __PRETTY_FUNCTION__); }));
  if (argc < 1) {
    do {
      if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
        lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] escape map needs at least one operation\x0a", fname, lineno);
      if (ldap_syslog & (((-1))))
        syslog(((ldap_syslog_level)), "[%s:%d] escape map needs at least one operation\x0a", fname, lineno);
    } while (0);
    return ((void *)0);
  }
  fns = ber_memcalloc((sizeof(escape_fn *)), argc + 1);
  if (fns == ((void *)0)) {
    return ((void *)0);
  }
  for (i = 0; i < argc; i++) {
    if (strcasecmp(argv[i], "escape2dn") == 0) {
      fns[i] = map_escape_to_dn;
    } else
      if (strcasecmp(argv[i], "escape2filter") == 0) {
        fns[i] = map_escape_to_filter;
      } else
        if (strcasecmp(argv[i], "unescapedn") == 0) {
          fns[i] = map_unescape_dn;
        } else
          if (strcasecmp(argv[i], "unescapefilter") == 0) {
            fns[i] = map_unescape_filter;
          } else {
            do {
              if ((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))) & (((-1))))
                lutil_debug((*(int *)((char *)&ldap_int_global_options + __builtin_offsetof(struct ldapoptions_prefix, ldo_debug))), (((-1))), "[%s:%d] unknown option %s (ignored)\x0a", fname, lineno, argv[i]);
              if (ldap_syslog & (((-1))))
                syslog(((ldap_syslog_level)), "[%s:%d] unknown option %s (ignored)\x0a", fname, lineno, argv[i]);
            } while (0);
            ber_memfree(fns);
            return ((void *)0);
          }
  }
  return (void *)fns;
}

c_fn static int map_escape_apply(void * private, const char * input, struct berval * output) {
  escape_fn * * fns = private;
  struct berval tmpin;
  struct berval tmpout = { 0L, ((void *)0) };
  int i;
  ((void)(sizeof(((private != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (private != ((void *)0)) { } else __assert_fail("private != NULL", "escapemap.c", 203, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((input != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (input != ((void *)0)) { } else __assert_fail("input != NULL", "escapemap.c", 204, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((output != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (output != ((void *)0)) { } else __assert_fail("output != NULL", "escapemap.c", 205, __PRETTY_FUNCTION__); }));
  ber_str2bv(input, 0, 1, &tmpin);
  for (i = 0; fns[i]; i++) {
    int rc = fns[i](&tmpin, &tmpout);
    ber_memfree(tmpin.bv_val);
    if (rc != 0) {
      return rc;
    }
    tmpin = tmpout;
    do {
      (&tmpout)->bv_len = 0;
      (&tmpout)->bv_val = ((void *)0);
    } while (0);
  }
  *output = tmpin;
  return 0;
}

c_fwd struct ldap_map_data;

c_fn static int map_escape_destroy(void * private) {
  struct ldap_map_data * data = private;
  ((void)(sizeof(((private != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (private != ((void *)0)) { } else __assert_fail("private != NULL", "escapemap.c", 230, __PRETTY_FUNCTION__); }));
  ber_memfree(data);
  return 0;
}

c_global const rewrite_mapper rewrite_escape_mapper = { "escape", map_escape_parse, map_escape_apply, map_escape_destroy };

c_tu_end sourceTU

end OpenLDAP.Librewrite.Escapemap
