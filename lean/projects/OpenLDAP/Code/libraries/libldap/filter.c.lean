import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Filter

open C99

c_tu_begin sourceTU "libraries/libldap/filter.c"

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef __time_t time_t;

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

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_typedef int ber_int_t;

c_typedef unsigned int ber_uint_t;

c_typedef unsigned long ber_tag_t;

c_typedef int ber_socket_t;

c_typedef unsigned long ber_len_t;

c_typedef long ber_slen_t;

c_fwd struct berelement;

c_typedef struct berelement BerElement;

c_fwd struct sockbuf;

c_typedef struct sockbuf Sockbuf;

c_fwd struct sockbuf_io;

c_typedef struct sockbuf_io Sockbuf_IO;

c_struct sockbuf_io_desc {
  int sbiod_level;
  Sockbuf * sbiod_sb;
  Sockbuf_IO * sbiod_io;
  void * sbiod_pvt;
  struct sockbuf_io_desc * sbiod_next;
};

c_typedef struct sockbuf_io_desc Sockbuf_IO_Desc;

c_struct sockbuf_io {
  int (*sbi_setup)(Sockbuf_IO_Desc *, void *);
  int (*sbi_remove)(Sockbuf_IO_Desc *);
  int (*sbi_ctrl)(Sockbuf_IO_Desc *, int, void *);
  ber_slen_t (*sbi_read)(Sockbuf_IO_Desc *, void *, ber_len_t);
  ber_slen_t (*sbi_write)(Sockbuf_IO_Desc *, void *, ber_len_t);
  int (*sbi_close)(Sockbuf_IO_Desc *);
};

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern int ber_printf(BerElement * ber, const char * fmt, ...);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern char * ber_strdup_x(const char * arg0, void * ctx);

c_struct lber_options {
  short lbo_valid;
  unsigned short lbo_options;
  int lbo_debug;
};

c_struct berelement {
  struct lber_options ber_opts;
  ber_tag_t ber_tag;
  ber_len_t ber_len;
  ber_tag_t ber_usertag;
  char * ber_buf;
  char * ber_ptr;
  char * ber_end;
  char * ber_sos_ptr;
  char * ber_rwptr;
  void * ber_memctx;
};

c_struct sockbuf {
  struct lber_options sb_opts;
  Sockbuf_IO_Desc * sb_iod;
  ber_socket_t sb_fd;
  ber_len_t sb_max_incoming;
  unsigned int sb_trans_needs_read : 1;
  unsigned int sb_trans_needs_write : 1;
};

c_fwd struct tavlnode;

c_typedef struct tavlnode TAvlnode;

c_struct tavlnode {
  void * avl_data;
  struct tavlnode * avl_link[2];
  char avl_bits[2];
  signed char avl_bf;
};

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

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

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

c_proto extern int ldap_put_vrFilter(BerElement * ber, const char * vrf);

c_proto extern int ldap_pvt_put_filter(BerElement * ber, const char * str);

c_proto extern int ldap_pvt_filter_depth(const char * str);

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_proto extern char * ldap_pvt_find_wildcard(const char * s);

c_proto extern ber_slen_t ldap_pvt_filter_value_unescape(char * filter);

c_typedef_fn int LDAP_TLS_CONNECT_CB(struct ldap *, void *, void *, void *);

c_struct ldapmsg {
  ber_int_t lm_msgid;
  ber_tag_t lm_msgtype;
  BerElement * lm_ber;
  struct ldapmsg * lm_chain;
  struct ldapmsg * lm_chain_tail;
  struct ldapmsg * lm_next;
  time_t lm_time;
};

c_struct ldaptls {
  char * lt_certfile;
  char * lt_keyfile;
  char * lt_dhfile;
  char * lt_cacertfile;
  char * lt_cacertdir;
  char * lt_ciphersuite;
  char * lt_crlfile;
  char * lt_randfile;
  char * lt_ecname;
  int lt_protocol_min;
  int lt_protocol_max;
  struct berval lt_cacert;
  struct berval lt_cert;
  struct berval lt_key;
  char * * lt_cacerturis;
  char * * lt_uris;
};

c_struct ldaplist {
  struct ldaplist * ll_next;
  void * ll_data;
};

c_typedef struct ldaplist ldaplist;

c_struct ldapsourceip {
  char * local_ip_addrs;
  struct in_addr ip4_addr;
  unsigned short has_ipv4;
  struct in6_addr ip6_addr;
  unsigned short has_ipv6;
};

c_struct ldapoptions {
  short ldo_valid;
  int ldo_debug;
  ber_int_t ldo_version;
  ber_int_t ldo_deref;
  ber_int_t ldo_timelimit;
  ber_int_t ldo_sizelimit;
  struct timeval ldo_tm_api;
  struct timeval ldo_tm_net;
  LDAPURLDesc * ldo_defludp;
  int ldo_defport;
  char * ldo_defbase;
  char * ldo_defbinddn;
  ber_int_t ldo_keepalive_idle;
  ber_int_t ldo_keepalive_probes;
  ber_int_t ldo_keepalive_interval;
  ber_uint_t ldo_tcp_user_timeout;
  int ldo_refhoplimit;
  LDAPControl * * ldo_sctrls;
  LDAPControl * * ldo_cctrls;
  LDAP_REBIND_PROC * ldo_rebind_proc;
  void * ldo_rebind_params;
  LDAP_NEXTREF_PROC * ldo_nextref_proc;
  void * ldo_nextref_params;
  LDAP_URLLIST_PROC * ldo_urllist_proc;
  void * ldo_urllist_params;
  ldaplist * ldo_conn_cbs;
  unsigned long ldo_booleans;
  struct ldapsourceip ldo_local_ip_addrs;
  void * ldo_tls_ctx;
  LDAP_TLS_CONNECT_CB * ldo_tls_connect_cb;
  void * ldo_tls_connect_arg;
  struct ldaptls ldo_tls_info;
  int ldo_tls_mode;
  int ldo_tls_require_cert;
  int ldo_tls_impl;
  int ldo_tls_crlcheck;
  int ldo_tls_require_san;
  char * ldo_tls_pin_hashalg;
  struct berval ldo_tls_pin;
  ldap_pvt_thread_mutex_t ldo_mutex;
};

c_fwd struct ldapreq;

c_struct ldap_refreq {
  struct ldapreq * lr_origreq;
  struct ldapreq * lr_lr;
  char * * lr_refarray;
};

c_typedef struct ldap_refreq LDAPRefreq;

c_struct ldap_conn {
  Sockbuf * lconn_sb;
  int lconn_refcnt;
  time_t lconn_created;
  time_t lconn_lastused;
  int lconn_rebind_inprogress;
  LDAPRefreq * lconn_rebind_queue;
  int lconn_status;
  LDAPURLDesc * lconn_server;
  BerElement * lconn_ber;
  struct ldap_conn * lconn_next;
};

c_typedef struct ldap_conn LDAPConn;

c_struct ldapreq {
  ber_int_t lr_msgid;
  int lr_status;
  int lr_refcnt;
  int lr_outrefcnt;
  int lr_abandoned;
  ber_int_t lr_origid;
  int lr_parentcnt;
  ber_tag_t lr_res_msgtype;
  ber_int_t lr_res_errno;
  char * lr_res_error;
  char * lr_res_matched;
  BerElement * lr_ber;
  LDAPConn * lr_conn;
  struct berval lr_dn;
  struct ldapreq * lr_parent;
  struct ldapreq * lr_child;
  struct ldapreq * lr_refnext;
  struct ldapreq * lr_prev;
  struct ldapreq * lr_next;
};

c_struct ldapcache {
  LDAPMessage * lc_buckets[31];
  LDAPMessage * lc_requests;
  long lc_timeout;
  ber_len_t lc_maxmem;
  ber_len_t lc_memused;
  int lc_enabled;
  unsigned long lc_options;
};

c_typedef struct ldapcache LDAPCache;

c_struct ldap_common {
  Sockbuf * ldc_sb;
  unsigned short ldc_lberoptions;
  ber_len_t ldc_msgid;
  TAvlnode * ldc_requests;
  LDAPMessage * ldc_responses;
  ber_len_t ldc_nabandoned;
  ber_int_t * ldc_abandoned;
  LDAPCache * ldc_cache;
  LDAPConn * ldc_defconn;
  LDAPConn * ldc_conns;
  void * ldc_selectinfo;
  unsigned int ldc_refcnt;
  struct ldapoptions ldc_options;
  ldap_pvt_thread_mutex_t ldc_mutex;
  ldap_pvt_thread_mutex_t ldc_msgid_mutex;
  ldap_pvt_thread_mutex_t ldc_conn_mutex;
  ldap_pvt_thread_mutex_t ldc_req_mutex;
  ldap_pvt_thread_mutex_t ldc_res_mutex;
  ldap_pvt_thread_mutex_t ldc_abandon_mutex;
};

c_struct ldap {
  struct ldap_common * ldc;
  ber_int_t ld_errno;
  char * ld_error;
  char * ld_matched;
  char * * ld_referrals;
};

c_global extern struct ldapoptions ldap_int_global_options;

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_proto static int put_simple_vrFilter(BerElement * ber, char * str);

c_proto static int put_vrFilter_list(BerElement * ber, char * str);

c_proto static char * put_complex_filter(BerElement * ber, char * str, ber_tag_t tag, int not);

c_proto static int put_simple_filter(BerElement * ber, char * str);

c_proto static int put_substring_filter(BerElement * ber, char * type, char * str, char * nextstar);

c_proto static int put_filter_list(BerElement * ber, char * str, ber_tag_t tag);

c_fn static int ldap_is_oid(const char * str) {
  int i;
  if ((((str[0]) >= 'a' && (str[0]) <= 'z') || ((str[0]) >= 'A' && (str[0]) <= 'Z'))) {
    for (i = 1; str[i]; i++) {
      if (!(((((str[i]) >= 'a' && (str[i]) <= 'z') || ((str[i]) >= 'A' && (str[i]) <= 'Z')) || ((str[i]) >= '0' && (str[i]) <= '9')) || (str[i]) == '-')) {
        return 0;
      }
    }
    return 1;
  } else
    if ((str[0]) >= '0' && (str[0]) <= '9') {
      int dot = 0;
      for (i = 1; str[i]; i++) {
        if (((str[i]) >= '0' && (str[i]) <= '9')) {
          dot = 0;
        } else
          if (str[i] == '.') {
            if (++dot > 1)
              return 0;
          } else {
            return 0;
          }
      }
      return !dot;
    }
  return 0;
}

c_fn static int ldap_is_desc(const char * str) {
  int i;
  if ((((str[0]) >= 'a' && (str[0]) <= 'z') || ((str[0]) >= 'A' && (str[0]) <= 'Z'))) {
    for (i = 1; str[i]; i++) {
      if (str[i] == ';') {
        str = &str[i + 1];
        goto options;
      }
      if (!(((((str[i]) >= 'a' && (str[i]) <= 'z') || ((str[i]) >= 'A' && (str[i]) <= 'Z')) || ((str[i]) >= '0' && (str[i]) <= '9')) || (str[i]) == '-')) {
        return 0;
      }
    }
    return 1;
  } else
    if ((str[0]) >= '0' && (str[0]) <= '9') {
      int dot = 0;
      for (i = 1; str[i]; i++) {
        if (str[i] == ';') {
          if (dot)
            return 0;
          str = &str[i + 1];
          goto options;
        }
        if (((str[i]) >= '0' && (str[i]) <= '9')) {
          dot = 0;
        } else
          if (str[i] == '.') {
            if (++dot > 1)
              return 0;
          } else {
            return 0;
          }
      }
      return !dot;
    }
  return 0;
  options:
  if (!(((((str[0]) >= 'a' && (str[0]) <= 'z') || ((str[0]) >= 'A' && (str[0]) <= 'Z')) || ((str[0]) >= '0' && (str[0]) <= '9')) || (str[0]) == '-')) {
    return 0;
  }
  for (i = 1; str[i]; i++) {
    if (str[i] == ';') {
      str = &str[i + 1];
      goto options;
    }
    if (!(((((str[i]) >= 'a' && (str[i]) <= 'z') || ((str[i]) >= 'A' && (str[i]) <= 'Z')) || ((str[i]) >= '0' && (str[i]) <= '9')) || (str[i]) == '-')) {
      return 0;
    }
  }
  return 1;
}

c_fn static char * find_right_paren(char * s) {
  int balance;
  int escape;
  balance = 1;
  escape = 0;
  while (*s && balance) {
    if (!escape) {
      if (*s == '(') {
        balance++;
      } else
        if (*s == ')') {
          balance.-;
        }
    }
    escape = (*s == '\x5c' && !escape);
    if (balance)
      s++;
  }
  return *s ? s : ((void *)0);
}

c_fn static int hex2value(int c) {
  if (c >= '0' && c <= '9') {
    return c - '0';
  }
  if (c >= 'A' && c <= 'F') {
    return c + (10 - (int)'A');
  }
  if (c >= 'a' && c <= 'f') {
    return c + (10 - (int)'a');
  }
  return -1;
}

c_fn char * ldap_pvt_find_wildcard(const char * s) {
  for (; *s; s++) {
    switch (*s) {
    case '*':
      return (char *)s;
    case '(':
    case ')':
      return ((void *)0);
    case '\x5c':
      if (s[1] == '\x00')
        return ((void *)0);
    if ((((s[1]) >= '0' && (s[1]) <= '9') || ((s[1]) >= 'a' && (s[1]) <= 'f') || ((s[1]) >= 'A' && (s[1]) <= 'F')) && (((s[2]) >= '0' && (s[2]) <= '9') || ((s[2]) >= 'a' && (s[2]) <= 'f') || ((s[2]) >= 'A' && (s[2]) <= 'F'))) {
      s += 2;
    } else
      switch (s[1]) {
      default:
        return ((void *)0);
      case '*':
      case '(':
      case ')':
      case '\x5c':
        s++;
      }
    }
  }
  return (char *)s;
}

c_fn int ldap_pvt_filter_depth(const char * s) {
  int depth = 0;
  int max = 0;
  if (*s != '(')
    return 0;
  for (; *s; s++) {
    switch (*s) {
    case '(':
      depth++;
    if (depth > max)
      max = depth;
    break;
    case ')':
      depth.-;
    break;
    case '\x5c':
      if (!s[1])
        break;
    s++;
    }
  }
  return max - 1;
}

c_fn ber_slen_t ldap_pvt_filter_value_unescape(char * fval) {
  ber_slen_t r;
  ber_slen_t v;
  int v1;
  int v2;
  for (r = v = 0; fval[v] != '\x00'; v++) {
    switch (fval[v]) {
    case '(':
    case ')':
    case '*':
      return -1;
    case '\x5c':
      v++;
    if (fval[v] == '\x00') {
      return -1;
    }
    if ((v1 = hex2value(fval[v])) >= 0) {
      if ((v2 = hex2value(fval[v + 1])) < 0) {
        return -1;
      }
      fval[r++] = v1 * 16 + v2;
      v++;
    } else {
      switch (fval[v]) {
      case '(':
      case ')':
      case '*':
      case '\x5c':
        fval[r++] = fval[v];
      break;
      default:
        return -1;
      }
    }
    break;
    default:
      fval[r++] = fval[v];
    }
  }
  fval[r] = '\x00';
  return r;
}

c_fn static char * put_complex_filter(BerElement * ber, char * str, ber_tag_t tag, int not) {
  char * next;
  if (ber_printf(ber, "t{", tag) == -1) {
    return ((void *)0);
  }
  str++;
  if ((next = find_right_paren(str)) == ((void *)0)) {
    return ((void *)0);
  }
  *next = '\x00';
  if (put_filter_list(ber, str, tag) == -1) {
    return ((void *)0);
  }
  *next++ = ')';
  if (ber_printf(ber, "N}") == -1) {
    return ((void *)0);
  }
  return next;
}

c_fn int ldap_pvt_put_filter(BerElement * ber, const char * str_in) {
  int rc;
  char * freeme;
  char * str;
  char * next;
  int parens;
  int balance;
  int escape;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "put_filter: \"%s\"\x0a", str_in);
  } while (0);
  freeme = (ber_strdup_x((str_in), ((void *)0)));
  if (freeme == ((void *)0))
    return (-10);
  str = freeme;
  parens = 0;
  while (*str) {
    switch (*str) {
    case '(':
      str++;
    parens++;
    while (((*str) == ' ' || (*str) == '\x09' || (*str) == '\x0a'))
      str++;
    switch (*str) {
    case '&':
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "put_filter: AND\x0a");
      } while (0);
    str = put_complex_filter(ber, str, ((ber_tag_t)160U), 0);
    if (str == ((void *)0)) {
      rc = -1;
      goto done;
    }
    parens.-;
    break;
    case '|':
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "put_filter: OR\x0a");
      } while (0);
    str = put_complex_filter(ber, str, ((ber_tag_t)161U), 0);
    if (str == ((void *)0)) {
      rc = -1;
      goto done;
    }
    parens.-;
    break;
    case '!':
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "put_filter: NOT\x0a");
      } while (0);
    str = put_complex_filter(ber, str, ((ber_tag_t)162U), 0);
    if (str == ((void *)0)) {
      rc = -1;
      goto done;
    }
    parens.-;
    break;
    case '(':
      rc = -1;
    goto done;
    default:
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "put_filter: simple\x0a");
      } while (0);
    balance = 1;
    escape = 0;
    next = str;
    while (*next && balance) {
      if (escape == 0) {
        if (*next == '(') {
          balance++;
        } else
          if (*next == ')') {
            balance.-;
          }
      }
      if (*next == '\x5c' && !escape) {
        escape = 1;
      } else {
        escape = 0;
      }
      if (balance)
        next++;
    }
    if (balance != 0) {
      rc = -1;
      goto done;
    }
    *next = '\x00';
    if (put_simple_filter(ber, str) == -1) {
      rc = -1;
      goto done;
    }
    *next++ = ')';
    str = next;
    parens.-;
    break;
    }
    break;
    case ')':
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "put_filter: end\x0a");
      } while (0);
    if (ber_printf(ber, "]") == -1) {
      rc = -1;
      goto done;
    }
    str++;
    parens.-;
    break;
    case ' ':
      str++;
    break;
    default:
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "put_filter: default\x0a");
      } while (0);
    next = strchr(str, '\x00');
    if (put_simple_filter(ber, str) == -1) {
      rc = -1;
      goto done;
    }
    str = next;
    break;
    }
    if (!parens)
      break;
  }
  rc = (parens || *str) ? -1 : 0;
  done:
  (ber_memfree_x((freeme), ((void *)0)));
  return rc;
}

c_fn static int put_filter_list(BerElement * ber, char * str, ber_tag_t tag) {
  char * next = ((void *)0);
  char save;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "put_filter_list \"%s\"\x0a", str);
  } while (0);
  while (*str) {
    while (*str && (((unsigned char)*str) == ' ' || ((unsigned char)*str) == '\x09' || ((unsigned char)*str) == '\x0a')) {
      str++;
    }
    if (*str == '\x00')
      break;
    if ((next = find_right_paren(str + 1)) == ((void *)0)) {
      return -1;
    }
    save = *++next;
    *next = '\x00';
    if (ldap_pvt_put_filter(ber, str) == -1)
      return -1;
    *next = save;
    str = next;
    if (tag == ((ber_tag_t)162U))
      break;
  }
  if (tag == ((ber_tag_t)162U) && (next == ((void *)0) || *str)) {
    return -1;
  }
  return 0;
}

c_fn static int put_simple_filter(BerElement * ber, char * str) {
  char * s;
  char * value;
  ber_tag_t ftype;
  int rc = -1;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "put_simple_filter: \"%s\"\x0a", str);
  } while (0);
  if (str[0] == '=')
    return -1;
  str = (ber_strdup_x((str), ((void *)0)));
  if (str == ((void *)0))
    return -1;
  if ((s = strchr(str, '=')) == ((void *)0)) {
    goto done;
  }
  value = s + 1;
  *s.- = '\x00';
  switch (*s) {
  case '<':
    ftype = ((ber_tag_t)166U);
  *s = '\x00';
  break;
  case '>':
    ftype = ((ber_tag_t)165U);
  *s = '\x00';
  break;
  case '~':
    ftype = ((ber_tag_t)168U);
  *s = '\x00';
  break;
  case ':':
    ftype = ((ber_tag_t)169U);
  *s = '\x00';
  {
    char * dn = strchr(str, ':');
    char * rule = ((void *)0);
    if (dn != ((void *)0)) {
      *dn++ = '\x00';
      rule = strchr(dn, ':');
      if (rule == ((void *)0)) {
        if (strcasecmp(dn, "dn") == 0) {
          if (!ldap_is_desc(str)) {
            goto done;
          }
          rule = "";
        } else {
          rule = dn;
          dn = ((void *)0);
        }
      } else {
        *rule++ = '\x00';
        if (strcasecmp(dn, "dn") != 0) {
          goto done;
        }
      }
    }
    if (*str == '\x00' && (!rule || *rule == '\x00')) {
      goto done;
    }
    if (*str != '\x00' && !ldap_is_desc(str)) {
      goto done;
    }
    if (rule && *rule != '\x00' && !ldap_is_oid(rule)) {
      goto done;
    }
    rc = ber_printf(ber, "t{", ftype);
    if (rc != -1 && rule && *rule != '\x00') {
      rc = ber_printf(ber, "ts", ((ber_tag_t)129U), rule);
    }
    if (rc != -1 && *str != '\x00') {
      rc = ber_printf(ber, "ts", ((ber_tag_t)130U), str);
    }
    if (rc != -1) {
      ber_slen_t len = ldap_pvt_filter_value_unescape(value);
      if (len >= 0) {
        rc = ber_printf(ber, "to", ((ber_tag_t)131U), value, len);
      } else {
        rc = -1;
      }
    }
    if (rc != -1 && dn) {
      rc = ber_printf(ber, "tb", ((ber_tag_t)132U), (ber_int_t)1);
    }
    if (rc != -1) {
      rc = ber_printf(ber, "N}");
    }
  }
  goto done;
  default:
    if (!ldap_is_desc(str)) {
      goto done;
    } else {
      char * nextstar = ldap_pvt_find_wildcard(value);
      if (nextstar == ((void *)0)) {
        goto done;
      } else
        if (*nextstar == '\x00') {
          ftype = ((ber_tag_t)163U);
        } else
          if (strcmp(value, "*") == 0) {
            ftype = ((ber_tag_t)135U);
          } else {
            rc = put_substring_filter(ber, str, value, nextstar);
            goto done;
          }
    }
  break;
  }
  if (!ldap_is_desc(str))
    goto done;
  if (ftype == ((ber_tag_t)135U)) {
    rc = ber_printf(ber, "ts", ftype, str);
  } else {
    ber_slen_t len = ldap_pvt_filter_value_unescape(value);
    if (len >= 0) {
      rc = ber_printf(ber, "t{soN}", ftype, str, value, len);
    }
  }
  done:
  if (rc != -1)
    rc = 0;
  (ber_memfree_x((str), ((void *)0)));
  return rc;
}

c_fn static int put_substring_filter(BerElement * ber, char * type, char * val, char * nextstar) {
  int gotstar = 0;
  ber_tag_t ftype = ((ber_tag_t)164U);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "put_substring_filter \"%s=%s\"\x0a", type, val);
  } while (0);
  if (ber_printf(ber, "t{s{", ftype, type) == -1) {
    return -1;
  }
  for (; *val; val = nextstar) {
    if (gotstar)
      nextstar = ldap_pvt_find_wildcard(val);
    if (nextstar == ((void *)0)) {
      return -1;
    }
    if (*nextstar == '\x00') {
      ftype = ((ber_tag_t)130U);
    } else {
      *nextstar++ = '\x00';
      if (gotstar++ == 0) {
        ftype = ((ber_tag_t)128U);
      } else {
        ftype = ((ber_tag_t)129U);
      }
    }
    if (*val != '\x00' || ftype == ((ber_tag_t)129U)) {
      ber_slen_t len = ldap_pvt_filter_value_unescape(val);
      if (len <= 0) {
        return -1;
      }
      if (ber_printf(ber, "to", ftype, val, len) == -1) {
        return -1;
      }
    }
  }
  if (ber_printf(ber, "N}N}") == -1) {
    return -1;
  }
  return 0;
}

c_fn static int put_vrFilter(BerElement * ber, const char * str_in) {
  int rc;
  char * freeme;
  char * str;
  char * next;
  int parens;
  int balance;
  int escape;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "put_vrFilter: \"%s\"\x0a", str_in);
  } while (0);
  freeme = (ber_strdup_x((str_in), ((void *)0)));
  if (freeme == ((void *)0))
    return (-10);
  str = freeme;
  parens = 0;
  while (*str) {
    switch (*str) {
    case '(':
      str++;
    parens++;
    while (((*str) == ' ' || (*str) == '\x09' || (*str) == '\x0a'))
      str++;
    switch (*str) {
    case '(':
      if ((next = find_right_paren(str)) == ((void *)0)) {
        rc = -1;
        goto done;
      }
    *next = '\x00';
    if (put_vrFilter_list(ber, str) == -1) {
      rc = -1;
      goto done;
    }
    *next++ = ')';
    str = next;
    parens.-;
    break;
    default:
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "put_vrFilter: simple\x0a");
      } while (0);
    balance = 1;
    escape = 0;
    next = str;
    while (*next && balance) {
      if (escape == 0) {
        if (*next == '(') {
          balance++;
        } else
          if (*next == ')') {
            balance.-;
          }
      }
      if (*next == '\x5c' && !escape) {
        escape = 1;
      } else {
        escape = 0;
      }
      if (balance)
        next++;
    }
    if (balance != 0) {
      rc = -1;
      goto done;
    }
    *next = '\x00';
    if (put_simple_vrFilter(ber, str) == -1) {
      rc = -1;
      goto done;
    }
    *next++ = ')';
    str = next;
    parens.-;
    break;
    }
    break;
    case ')':
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "put_vrFilter: end\x0a");
      } while (0);
    if (ber_printf(ber, "]") == -1) {
      rc = -1;
      goto done;
    }
    str++;
    parens.-;
    break;
    case ' ':
      str++;
    break;
    default:
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "put_vrFilter: default\x0a");
      } while (0);
    next = strchr(str, '\x00');
    if (put_simple_vrFilter(ber, str) == -1) {
      rc = -1;
      goto done;
    }
    str = next;
    break;
    }
  }
  rc = parens ? -1 : 0;
  done:
  (ber_memfree_x((freeme), ((void *)0)));
  return rc;
}

c_fn int ldap_put_vrFilter(BerElement * ber, const char * str_in) {
  int rc = 0;
  if (ber_printf(ber, "{") == -1) {
    return -1;
  }
  rc = put_vrFilter(ber, str_in);
  if (ber_printf(ber, "N}") == -1) {
    rc = -1;
  }
  return rc;
}

c_fn static int put_vrFilter_list(BerElement * ber, char * str) {
  char * next = ((void *)0);
  char save;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "put_vrFilter_list \"%s\"\x0a", str);
  } while (0);
  while (*str) {
    while (*str && (((unsigned char)*str) == ' ' || ((unsigned char)*str) == '\x09' || ((unsigned char)*str) == '\x0a')) {
      str++;
    }
    if (*str == '\x00')
      break;
    if ((next = find_right_paren(str + 1)) == ((void *)0)) {
      return -1;
    }
    save = *++next;
    *next = '\x00';
    if (put_vrFilter(ber, str) == -1)
      return -1;
    *next = save;
    str = next;
  }
  return 0;
}

c_fn static int put_simple_vrFilter(BerElement * ber, char * str) {
  char * s;
  char * value;
  ber_tag_t ftype;
  int rc = -1;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "put_simple_vrFilter: \"%s\"\x0a", str);
  } while (0);
  if (str[0] == '=')
    return -1;
  str = (ber_strdup_x((str), ((void *)0)));
  if (str == ((void *)0))
    return -1;
  if ((s = strchr(str, '=')) == ((void *)0)) {
    goto done;
  }
  value = s + 1;
  *s.- = '\x00';
  switch (*s) {
  case '<':
    ftype = ((ber_tag_t)166U);
  *s = '\x00';
  break;
  case '>':
    ftype = ((ber_tag_t)165U);
  *s = '\x00';
  break;
  case '~':
    ftype = ((ber_tag_t)168U);
  *s = '\x00';
  break;
  case ':':
    ftype = ((ber_tag_t)169U);
  *s = '\x00';
  {
    char * rule = strchr(str, ':');
    if (rule == ((void *)0)) {
      if (!ldap_is_desc(str)) {
        goto done;
      }
      rule = "";
    } else {
      *rule++ = '\x00';
    }
    if (*str == '\x00' && (!rule || *rule == '\x00')) {
      goto done;
    }
    if (*str != '\x00' && !ldap_is_desc(str)) {
      goto done;
    }
    if (rule && *rule != '\x00' && !ldap_is_oid(rule)) {
      goto done;
    }
    rc = ber_printf(ber, "t{", ftype);
    if (rc != -1 && rule && *rule != '\x00') {
      rc = ber_printf(ber, "ts", ((ber_tag_t)129U), rule);
    }
    if (rc != -1 && *str != '\x00') {
      rc = ber_printf(ber, "ts", ((ber_tag_t)130U), str);
    }
    if (rc != -1) {
      ber_slen_t len = ldap_pvt_filter_value_unescape(value);
      if (len >= 0) {
        rc = ber_printf(ber, "to", ((ber_tag_t)131U), value, len);
      } else {
        rc = -1;
      }
    }
    if (rc != -1) {
      rc = ber_printf(ber, "N}");
    }
  }
  goto done;
  default:
    if (!ldap_is_desc(str)) {
      goto done;
    } else {
      char * nextstar = ldap_pvt_find_wildcard(value);
      if (nextstar == ((void *)0)) {
        goto done;
      } else
        if (*nextstar == '\x00') {
          ftype = ((ber_tag_t)163U);
        } else
          if (strcmp(value, "*") == 0) {
            ftype = ((ber_tag_t)135U);
          } else {
            rc = put_substring_filter(ber, str, value, nextstar);
            goto done;
          }
    }
  break;
  }
  if (!ldap_is_desc(str))
    goto done;
  if (ftype == ((ber_tag_t)135U)) {
    rc = ber_printf(ber, "ts", ftype, str);
  } else {
    ber_slen_t len = ldap_pvt_filter_value_unescape(value);
    if (len >= 0) {
      rc = ber_printf(ber, "t{soN}", ftype, str, value, len);
    }
  }
  done:
  if (rc != -1)
    rc = 0;
  (ber_memfree_x((str), ((void *)0)));
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Filter
