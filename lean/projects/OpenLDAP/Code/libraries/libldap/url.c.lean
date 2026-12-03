import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Url

open C99

c_tu_begin sourceTU "libraries/libldap/url.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern int sprintf(char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sprintf(char * __s, const char * __format, ...);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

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

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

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

c_proto extern struct berval * ber_str2bv(const char * arg0, ber_len_t len, int duplicate, struct berval * bv);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern void ber_memvfree_x(void * * vector, void * ctx);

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

c_proto extern int ldap_is_ldap_url(const char * url);

c_proto extern int ldap_is_ldaps_url(const char * url);

c_proto extern int ldap_is_ldapi_url(const char * url);

c_proto extern int ldap_url_parse(const char * url, LDAPURLDesc * * ludpp);

c_proto extern char * ldap_url_desc2str(LDAPURLDesc * ludp);

c_proto extern void ldap_free_urldesc(LDAPURLDesc * ludp);

c_proto extern int ldap_pvt_url_scheme2proto(const char * arg0);

c_proto extern int ldap_pvt_url_scheme2tls(const char * arg0);

c_proto extern int ldap_pvt_url_scheme2proxied(const char * arg0);

c_proto extern int ldap_pvt_url_scheme_port(const char * arg0, int arg1);

c_proto extern int ldap_url_parse_ext(const char * url, struct ldap_url_desc * * ludpp, unsigned int flags);

c_proto extern int ldap_url_parselist(struct ldap_url_desc * * ludlist, const char * url);

c_proto extern int ldap_url_parselist_ext(struct ldap_url_desc * * ludlist, const char * url, const char * sep, unsigned int flags);

c_proto extern int ldap_url_check_ext(struct ldap_url_desc * ludlist);

c_proto extern char * ldap_url_list2urls(struct ldap_url_desc * ludlist);

c_proto extern void ldap_free_urllist(struct ldap_url_desc * ludlist);

c_proto extern int ldap_pvt_scope2bv(int scope, struct berval * bv);

c_proto extern const char * ldap_pvt_scope2str(int scope);

c_proto extern int ldap_pvt_bv2scope(struct berval * bv);

c_proto extern int ldap_pvt_str2scope(const char * arg0);

c_proto extern void ldap_charray_free(char * * a);

c_proto extern char * * ldap_charray_dup(char * * a);

c_proto extern char * * ldap_str2charray(const char * str, const char * brkstr);

c_proto extern void ldap_pvt_hex_unescape(char * s);

c_fwd struct ldap;

c_fwd struct ldapmsg;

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

c_proto extern LDAPURLDesc * ldap_url_dup(LDAPURLDesc * ludp);

c_proto extern LDAPURLDesc * ldap_url_duplist(LDAPURLDesc * ludlist);

c_proto extern int ldap_url_parsehosts(LDAPURLDesc * * ludlist, const char * hosts, int port);

c_proto extern char * ldap_url_list2hosts(LDAPURLDesc * ludlist);

c_proto static const char * skip_url_prefix(const char * url, int * enclosedp, const char * * scheme);

c_fn int ldap_pvt_url_scheme2proto(const char * scheme) {
  ((void)(sizeof(((scheme != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (scheme != ((void *)0)) { } else __assert_fail("scheme != NULL", "url.c", 56, __PRETTY_FUNCTION__); }));
  if (scheme == ((void *)0)) {
    return -1;
  }
  if (strcmp("ldap", scheme) == 0 || strcmp("pldap", scheme) == 0) {
    return 1;
  }
  if (strcmp("ldapi", scheme) == 0) {
    return 3;
  }
  if (strcmp("ldaps", scheme) == 0 || strcmp("pldaps", scheme) == 0) {
    return 1;
  }
  return -1;
}

c_fn int ldap_pvt_url_scheme_port(const char * scheme, int port) {
  ((void)(sizeof(((scheme != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (scheme != ((void *)0)) { } else __assert_fail("scheme != NULL", "url.c", 84, __PRETTY_FUNCTION__); }));
  if (port)
    return port;
  if (scheme == ((void *)0))
    return port;
  if (strcmp("ldap", scheme) == 0 || strcmp("pldap", scheme) == 0) {
    return 389;
  }
  if (strcmp("ldapi", scheme) == 0) {
    return -1;
  }
  if (strcmp("ldaps", scheme) == 0 || strcmp("pldaps", scheme) == 0) {
    return 636;
  }
  return -1;
}

c_fn int ldap_pvt_url_scheme2tls(const char * scheme) {
  ((void)(sizeof(((scheme != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (scheme != ((void *)0)) { } else __assert_fail("scheme != NULL", "url.c", 113, __PRETTY_FUNCTION__); }));
  if (scheme == ((void *)0)) {
    return -1;
  }
  return strcmp("ldaps", scheme) == 0 || strcmp("pldaps", scheme) == 0;
}

c_fn int ldap_pvt_url_scheme2proxied(const char * scheme) {
  ((void)(sizeof(((scheme != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (scheme != ((void *)0)) { } else __assert_fail("scheme != NULL", "url.c", 125, __PRETTY_FUNCTION__); }));
  if (scheme == ((void *)0)) {
    return -1;
  }
  return strcmp("pldap", scheme) == 0 || strcmp("pldaps", scheme) == 0;
}

c_fn int ldap_is_ldap_url(const char * url) {
  int enclosed;
  const char * scheme;
  if (url == ((void *)0)) {
    return 0;
  }
  if (skip_url_prefix(url, &enclosed, &scheme) == ((void *)0)) {
    return 0;
  }
  return 1;
}

c_fn int ldap_is_ldaps_url(const char * url) {
  int enclosed;
  const char * scheme;
  if (url == ((void *)0)) {
    return 0;
  }
  if (skip_url_prefix(url, &enclosed, &scheme) == ((void *)0)) {
    return 0;
  }
  return strcmp(scheme, "ldaps") == 0 || strcmp(scheme, "pldaps") == 0;
}

c_fn int ldap_is_ldapi_url(const char * url) {
  int enclosed;
  const char * scheme;
  if (url == ((void *)0)) {
    return 0;
  }
  if (skip_url_prefix(url, &enclosed, &scheme) == ((void *)0)) {
    return 0;
  }
  return strcmp(scheme, "ldapi") == 0;
}

c_fn static const char * skip_url_prefix(const char * url, int * enclosedp, const char * * scheme) {
  const char * p;
  if (url == ((void *)0)) {
    return (((void *)0));
  }
  p = url;
  if (*p == '<') {
    *enclosedp = 1;
    ++p;
  } else {
    *enclosedp = 0;
  }
  if (strncasecmp(p, "URL:", ((sizeof(("URL:"))) - 1)) == 0) {
    p += ((sizeof(("URL:"))) - 1);
  }
  if (strncasecmp(p, "ldap://", ((sizeof(("ldap://"))) - 1)) == 0) {
    p += ((sizeof(("ldap://"))) - 1);
    *scheme = "ldap";
    return (p);
  }
  if (strncasecmp(p, "pldap://", ((sizeof(("pldap://"))) - 1)) == 0) {
    p += ((sizeof(("pldap://"))) - 1);
    *scheme = "pldap";
    return (p);
  }
  if (strncasecmp(p, "ldaps://", ((sizeof(("ldaps://"))) - 1)) == 0) {
    p += ((sizeof(("ldaps://"))) - 1);
    *scheme = "ldaps";
    return (p);
  }
  if (strncasecmp(p, "pldaps://", ((sizeof(("pldaps://"))) - 1)) == 0) {
    p += ((sizeof(("pldaps://"))) - 1);
    *scheme = "pldaps";
    return (p);
  }
  if (strncasecmp(p, "ldapi://", ((sizeof(("ldapi://"))) - 1)) == 0) {
    p += ((sizeof(("ldapi://"))) - 1);
    *scheme = "ldapi";
    return (p);
  }
  return (((void *)0));
}

c_fn int ldap_pvt_scope2bv(int scope, struct berval * bv) {
  switch (scope) {
  case ((ber_int_t)0):
    do {
      (bv)->bv_len = ((sizeof(("base"))) - 1);
      (bv)->bv_val = ("base");
    } while (0);
  break;
  case ((ber_int_t)1):
    do {
      (bv)->bv_len = ((sizeof(("one"))) - 1);
      (bv)->bv_val = ("one");
    } while (0);
  break;
  case ((ber_int_t)2):
    do {
      (bv)->bv_len = ((sizeof(("sub"))) - 1);
      (bv)->bv_val = ("sub");
    } while (0);
  break;
  case ((ber_int_t)3):
    do {
      (bv)->bv_len = ((sizeof(("subordinate"))) - 1);
      (bv)->bv_val = ("subordinate");
    } while (0);
  break;
  default:
    return 80;
  }
  return 0;
}

c_fn const char * ldap_pvt_scope2str(int scope) {
  struct berval bv;
  if (ldap_pvt_scope2bv(scope, &bv) == 0) {
    return bv.bv_val;
  }
  return ((void *)0);
}

c_struct c2lean_anon_1 {
  struct berval bv;
  int scope;
};

c_fn int ldap_pvt_bv2scope(struct berval * bv) {
  static struct c2lean_anon_1 v[9] = {
    { { ((sizeof(("one"))) - 1), (char *)("one") }, ((ber_int_t)1) }, { { ((sizeof(("onelevel"))) - 1), (char *)("onelevel") }, ((ber_int_t)1) }, { { ((sizeof(("base"))) - 1), (char *)("base") }, ((ber_int_t)0) }, { { ((sizeof(("sub"))) - 1), (char *)("sub") }, ((ber_int_t)2) }, { { ((sizeof(("subtree"))) - 1), (char *)("subtree") }, ((ber_int_t)2) }, { { ((sizeof(("subord"))) - 1), (char *)("subord") }, ((ber_int_t)3) }, { { ((sizeof(("subordinate"))) - 1), (char *)("subordinate") }, ((ber_int_t)3) }, { { ((sizeof(("children"))) - 1), (char *)("children") }, ((ber_int_t)3) },
    { { 0L, ((void *)0) }, -1 }
  };
  int i;
  for (i = 0; v[i].scope != -1; i++) {
    if (((bv)->bv_len < (&v[i].bv)->bv_len ? -1 : ((bv)->bv_len > (&v[i].bv)->bv_len ? 1 : strncasecmp((bv)->bv_val, (&v[i].bv)->bv_val, (bv)->bv_len))) == 0) {
      return v[i].scope;
    }
  }
  return (-1);
}

c_fn int ldap_pvt_str2scope(const char * p) {
  struct berval bv;
  ber_str2bv(p, 0, 0, &bv);
  return ldap_pvt_bv2scope(&bv);
}

c_global static const char hex[17] = "0123456789ABCDEF";

c_fn static int hex_escape_len(const char * s, unsigned int list) {
  int len;
  if (s == ((void *)0)) {
    return 0;
  }
  for (len = 0; s[0]; s++) {
    switch (s[0]) {
    case '?':
      len += 3;
    break;
    case ',':
      if (list & 1U) {
        len += 3;
      } else {
        len++;
      }
    break;
    case '/':
      if (list & 2U) {
        len += 3;
      } else {
        len++;
      }
    break;
    case ';':
    case ':':
    case '@':
    case '&':
    case '=':
    case '+':
    case '$':
    case '-':
    case '_':
    case '.':
    case '!':
    case '~':
    case '*':
    case '\x27':
    case '(':
    case ')':
      len++;
    break;
    default:
      if (!((*__ctype_b_loc())[(int)(((unsigned char)s[0]))] & (unsigned short)_ISalnum)) {
        len += 3;
      } else {
        len++;
      }
    break;
    }
  }
  return len;
}

c_fn static int hex_escape(char * buf, int len, const char * s, unsigned int list) {
  int i;
  int pos;
  if (s == ((void *)0)) {
    return 0;
  }
  for (pos = 0, i = 0; s[i] && pos < len; i++) {
    int escape = 0;
    switch (s[i]) {
    case '?':
      escape = 1;
    break;
    case ',':
      if (list & 1U) {
        escape = 1;
      }
    break;
    case '/':
      if (list & 2U) {
        escape = 1;
      }
    break;
    case ';':
    case ':':
    case '@':
    case '&':
    case '=':
    case '+':
    case '$':
    case '-':
    case '_':
    case '.':
    case '!':
    case '~':
    case '*':
    case '\x27':
    case '(':
    case ')':
      break;
    default:
      if (!((*__ctype_b_loc())[(int)(((unsigned char)s[i]))] & (unsigned short)_ISalnum)) {
        escape = 1;
      }
    break;
    }
    if (escape) {
      buf[pos++] = '%';
      buf[pos++] = hex[(s[i] >> 4) & 15];
      buf[pos++] = hex[s[i] & 15];
    } else {
      buf[pos++] = s[i];
    }
  }
  buf[pos] = '\x00';
  return pos;
}

c_fn static int hex_escape_len_list(char * * s, unsigned int flags) {
  int len;
  int i;
  if (s == ((void *)0)) {
    return 0;
  }
  len = 0;
  for (i = 0; s[i] != ((void *)0); i++) {
    if (len) {
      len++;
    }
    len += hex_escape_len(s[i], flags);
  }
  return len;
}

c_fn static int hex_escape_list(char * buf, int len, char * * s, unsigned int flags) {
  int pos;
  int i;
  if (s == ((void *)0)) {
    return 0;
  }
  pos = 0;
  for (i = 0; s[i] != ((void *)0); i++) {
    int curlen;
    if (pos) {
      buf[pos++] = ',';
      len.-;
    }
    curlen = hex_escape(&buf[pos], len, s[i], flags);
    len -= curlen;
    pos += curlen;
  }
  return pos;
}

c_fn static int desc2str_len(LDAPURLDesc * u) {
  int sep = 0;
  int len = 0;
  int is_ipc = 0;
  struct berval scope;
  if (u == ((void *)0) || u->lud_scheme == ((void *)0)) {
    return -1;
  }
  if (!strcmp("ldapi", u->lud_scheme)) {
    is_ipc = 1;
  }
  if (u->lud_exts) {
    len += hex_escape_len_list(u->lud_exts, 1U);
    if (!sep) {
      sep = 5;
    }
  }
  if (u->lud_filter) {
    len += hex_escape_len(u->lud_filter, 0U);
    if (!sep) {
      sep = 4;
    }
  }
  if (ldap_pvt_scope2bv(u->lud_scope, &scope) == 0) {
    len += scope.bv_len;
    if (!sep) {
      sep = 3;
    }
  }
  if (u->lud_attrs) {
    len += hex_escape_len_list(u->lud_attrs, 0U);
    if (!sep) {
      sep = 2;
    }
  }
  if (u->lud_dn && u->lud_dn[0]) {
    len += hex_escape_len(u->lud_dn, 0U);
    if (!sep) {
      sep = 1;
    }
  }
  ;
  len += sep;
  if (u->lud_port) {
    unsigned int p = u->lud_port;
    if (p > 65535)
      return -1;
    len += (p > 999 ? 5 + (p > 9999) : p > 99 ? 4 : 2 + (p > 9));
  }
  if (u->lud_host && u->lud_host[0]) {
    char * ptr;
    len += hex_escape_len(u->lud_host, 2U);
    if (!is_ipc && (ptr = strchr(u->lud_host, ':'))) {
      if (strchr(ptr + 1, ':'))
        len += 2;
    }
  }
  len += strlen(u->lud_scheme) + ((sizeof(("://"))) - 1);
  return len;
}

c_fn static int desc2str(LDAPURLDesc * u, char * s, int len) {
  int i;
  int sep = 0;
  int sofar = 0;
  int is_v6 = 0;
  int is_ipc = 0;
  struct berval scope = { 0L, ((void *)0) };
  char * ptr;
  if (u == ((void *)0)) {
    return -1;
  }
  if (s == ((void *)0)) {
    return -1;
  }
  if (u->lud_scheme && !strcmp("ldapi", u->lud_scheme)) {
    is_ipc = 1;
  }
  ldap_pvt_scope2bv(u->lud_scope, &scope);
  if (u->lud_exts) {
    sep = 5;
  } else
    if (u->lud_filter) {
      sep = 4;
    } else
      if (!((&scope)->bv_len == 0)) {
        sep = 3;
      } else
        if (u->lud_attrs) {
          sep = 2;
        } else
          if (u->lud_dn && u->lud_dn[0]) {
            sep = 1;
          }
  if (!is_ipc && u->lud_host && (ptr = strchr(u->lud_host, ':'))) {
    if (strchr(ptr + 1, ':'))
      is_v6 = 1;
  }
  if (u->lud_port) {
    sofar = sprintf(s, "%s://%s%s%s:%d", u->lud_scheme, is_v6 ? "[" : "", u->lud_host ? u->lud_host : "", is_v6 ? "]" : "", u->lud_port);
    len -= sofar;
  } else {
    sofar = sprintf(s, "%s://", u->lud_scheme);
    len -= sofar;
    if (u->lud_host && u->lud_host[0]) {
      if (is_v6) {
        s[sofar++] = '[';
        len.-;
      }
      i = hex_escape(&s[sofar], len, u->lud_host, 2U);
      sofar += i;
      len -= i;
      if (is_v6) {
        s[sofar++] = ']';
        len.-;
      }
    }
  }
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 702, __PRETTY_FUNCTION__); }));
  if (sep < 1) {
    goto done;
  }
  s[sofar++] = '/';
  len.-;
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 711, __PRETTY_FUNCTION__); }));
  if (u->lud_dn && u->lud_dn[0]) {
    i = hex_escape(&s[sofar], len, u->lud_dn, 0U);
    sofar += i;
    len -= i;
    ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 718, __PRETTY_FUNCTION__); }));
  }
  if (sep < 2) {
    goto done;
  }
  s[sofar++] = '?';
  len.-;
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 727, __PRETTY_FUNCTION__); }));
  i = hex_escape_list(&s[sofar], len, u->lud_attrs, 0U);
  sofar += i;
  len -= i;
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 733, __PRETTY_FUNCTION__); }));
  if (sep < 3) {
    goto done;
  }
  s[sofar++] = '?';
  len.-;
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 741, __PRETTY_FUNCTION__); }));
  if (!((&scope)->bv_val == ((void *)0))) {
    strcpy(&s[sofar], scope.bv_val);
    sofar += scope.bv_len;
    len -= scope.bv_len;
  }
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 749, __PRETTY_FUNCTION__); }));
  if (sep < 4) {
    goto done;
  }
  s[sofar++] = '?';
  len.-;
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 757, __PRETTY_FUNCTION__); }));
  i = hex_escape(&s[sofar], len, u->lud_filter, 0U);
  sofar += i;
  len -= i;
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 763, __PRETTY_FUNCTION__); }));
  if (sep < 5) {
    goto done;
  }
  s[sofar++] = '?';
  len.-;
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 771, __PRETTY_FUNCTION__); }));
  i = hex_escape_list(&s[sofar], len, u->lud_exts, 1U);
  sofar += i;
  len -= i;
  ((void)(sizeof(((len >= 0) ? 1 : 0))), __c_stmt_expr({ if (len >= 0) { } else __assert_fail("len >= 0", "url.c", 777, __PRETTY_FUNCTION__); }));
  done:
  if (len < 0) {
    return -1;
  }
  return sofar;
}

c_fn char * ldap_url_desc2str(LDAPURLDesc * u) {
  int len;
  char * s;
  if (u == ((void *)0)) {
    return ((void *)0);
  }
  len = desc2str_len(u);
  if (len < 0) {
    return ((void *)0);
  }
  s = (ber_memalloc_x((len + 1), ((void *)0)));
  if (s == ((void *)0)) {
    return ((void *)0);
  }
  if (desc2str(u, s, len) != len) {
    (ber_memfree_x((s), ((void *)0)));
    return ((void *)0);
  }
  s[len] = '\x00';
  return s;
}

c_fn int ldap_url_parse_ext(const char * url_in, LDAPURLDesc * * ludpp, unsigned int flags) {
  LDAPURLDesc * ludp;
  char * p;
  char * q;
  char * r;
  int i;
  int enclosed;
  int proto;
  int is_v6 = 0;
  const char * scheme = ((void *)0);
  const char * url_tmp;
  char * url;
  int check_dn = 1;
  if (url_in == ((void *)0) || ludpp == ((void *)0)) {
    return 2;
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_url_parse_ext(%s)\x0a", url_in);
  } while (0);
  *ludpp = ((void *)0);
  url_tmp = skip_url_prefix(url_in, &enclosed, &scheme);
  if (url_tmp == ((void *)0)) {
    return 3;
  }
  ((void)(sizeof(((scheme != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (scheme != ((void *)0)) { } else __assert_fail("scheme != NULL", "url.c", 856, __PRETTY_FUNCTION__); }));
  proto = ldap_pvt_url_scheme2proto(scheme);
  if (proto == -1) {
    return 3;
  }
  url = (ber_strdup_x((url_tmp), ((void *)0)));
  if (url == ((void *)0)) {
    return 1;
  }
  if (enclosed) {
    if (!*url) {
      (ber_memfree_x((url), ((void *)0)));
      return 4;
    }
    p = &url[strlen(url) - 1];
    if (*p != '>') {
      (ber_memfree_x((url), ((void *)0)));
      return 4;
    }
    *p = '\x00';
  }
  ludp = (LDAPURLDesc *)(ber_memcalloc_x((1), ((sizeof(LDAPURLDesc))), ((void *)0)));
  if (ludp == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    return 1;
  }
  ludp->lud_next = ((void *)0);
  ludp->lud_host = ((void *)0);
  ludp->lud_port = 0;
  ludp->lud_dn = ((void *)0);
  ludp->lud_attrs = ((void *)0);
  ludp->lud_scope = (flags & (8U)) ? ((ber_int_t)0) : ((ber_int_t)-1);
  ludp->lud_filter = ((void *)0);
  ludp->lud_exts = ((void *)0);
  ludp->lud_scheme = (ber_strdup_x((scheme), ((void *)0)));
  if (ludp->lud_scheme == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    ldap_free_urldesc(ludp);
    return 1;
  }
  p = strchr(url, '/');
  q = ((void *)0);
  if (p != ((void *)0)) {
    *p++ = '\x00';
  } else {
    p = strchr(url, '?');
    if (p) {
      *p++ = '\x00';
      q = p;
      p = ((void *)0);
    }
  }
  if (proto != 3) {
    if (*url == '[') {
      r = strchr(url, ']');
      if (r == ((void *)0)) {
        (ber_memfree_x((url), ((void *)0)));
        ldap_free_urldesc(ludp);
        return 5;
      }
      *r++ = '\x00';
      q = strchr(r, ':');
      if (q && q != r) {
        (ber_memfree_x((url), ((void *)0)));
        ldap_free_urldesc(ludp);
        return 5;
      }
      is_v6 = 1;
    } else {
      q = strchr(url, ':');
    }
    i = !q;
    if (q != ((void *)0)) {
      char * next;
      *q++ = '\x00';
      ldap_pvt_hex_unescape(q);
      if (*q == '\x00') {
        (ber_memfree_x((url), ((void *)0)));
        ldap_free_urldesc(ludp);
        return 5;
      }
      ludp->lud_port = strtol(q, &next, 10);
      if (next == q || next[0] != '\x00') {
        (ber_memfree_x((url), ((void *)0)));
        ldap_free_urldesc(ludp);
        return 5;
      }
      if (!p) {
        if (*next != '\x00') {
          q = &next[1];
        } else {
          q = ((void *)0);
        }
      }
    }
    if ((flags & (2U)) && i) {
      if (strcmp(ludp->lud_scheme, "ldaps") == 0) {
        ludp->lud_port = 636;
      } else {
        ludp->lud_port = 389;
      }
    }
  }
  ldap_pvt_hex_unescape(url);
  ludp->lud_host = (ber_strdup_x((url + is_v6), ((void *)0)));
  if (ludp->lud_host == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    ldap_free_urldesc(ludp);
    return 1;
  }
  if ((flags & (1U)) && ludp->lud_host != ((void *)0) && *ludp->lud_host == '\x00') {
    (ber_memfree_x((ludp->lud_host), ((void *)0)));
    ludp->lud_host = ((void *)0);
  }
  if ((p == ((void *)0)) && (q != ((void *)0)) && (*q == '?')) {
    q++;
    if (*q != '\x00') {
      ldap_pvt_hex_unescape(q);
      ludp->lud_dn = (ber_strdup_x((q), ((void *)0)));
    } else
      if (!(flags & (4U))) {
        ludp->lud_dn = (ber_strdup_x((""), ((void *)0)));
      } else {
        check_dn = 0;
      }
    if (check_dn && ludp->lud_dn == ((void *)0)) {
      (ber_memfree_x((url), ((void *)0)));
      ldap_free_urldesc(ludp);
      return 1;
    }
  }
  if (p == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    *ludpp = ludp;
    return 0;
  }
  q = strchr(p, '?');
  if (q != ((void *)0)) {
    *q++ = '\x00';
  }
  if (*p != '\x00') {
    ldap_pvt_hex_unescape(p);
    ludp->lud_dn = (ber_strdup_x((p), ((void *)0)));
  } else
    if (!(flags & (4U))) {
      ludp->lud_dn = (ber_strdup_x((""), ((void *)0)));
    } else {
      check_dn = 0;
    }
  if (check_dn && ludp->lud_dn == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    ldap_free_urldesc(ludp);
    return 1;
  }
  if (q == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    *ludpp = ludp;
    return 0;
  }
  p = q;
  q = strchr(p, '?');
  if (q != ((void *)0)) {
    *q++ = '\x00';
  }
  if (*p != '\x00') {
    ldap_pvt_hex_unescape(p);
    ludp->lud_attrs = ldap_str2charray(p, ",");
    if (ludp->lud_attrs == ((void *)0)) {
      (ber_memfree_x((url), ((void *)0)));
      ldap_free_urldesc(ludp);
      return 7;
    }
  }
  if (q == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    *ludpp = ludp;
    return 0;
  }
  p = q;
  q = strchr(p, '?');
  if (q != ((void *)0)) {
    *q++ = '\x00';
  }
  if (*p != '\x00') {
    ldap_pvt_hex_unescape(p);
    ludp->lud_scope = ldap_pvt_str2scope(p);
    if (ludp->lud_scope == -1) {
      (ber_memfree_x((url), ((void *)0)));
      ldap_free_urldesc(ludp);
      return 8;
    }
  }
  if (q == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    *ludpp = ludp;
    return 0;
  }
  p = q;
  q = strchr(p, '?');
  if (q != ((void *)0)) {
    *q++ = '\x00';
  }
  if (*p != '\x00') {
    ldap_pvt_hex_unescape(p);
    if (!*p) {
      (ber_memfree_x((url), ((void *)0)));
      ldap_free_urldesc(ludp);
      return 9;
    }
    ludp->lud_filter = (ber_strdup_x((p), ((void *)0)));
    if (ludp->lud_filter == ((void *)0)) {
      (ber_memfree_x((url), ((void *)0)));
      ldap_free_urldesc(ludp);
      return 1;
    }
  }
  if (q == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    *ludpp = ludp;
    return 0;
  }
  p = q;
  q = strchr(p, '?');
  if (q != ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    ldap_free_urldesc(ludp);
    return 5;
  }
  ludp->lud_exts = ldap_str2charray(p, ",");
  if (ludp->lud_exts == ((void *)0)) {
    (ber_memfree_x((url), ((void *)0)));
    ldap_free_urldesc(ludp);
    return 10;
  }
  for (i = 0; ludp->lud_exts[i] != ((void *)0); i++) {
    ldap_pvt_hex_unescape(ludp->lud_exts[i]);
    if (*ludp->lud_exts[i] == '!') {
      ludp->lud_crit_exts++;
    }
  }
  if (i == 0) {
    (ber_memfree_x((url), ((void *)0)));
    ldap_free_urldesc(ludp);
    return 10;
  }
  *ludpp = ludp;
  (ber_memfree_x((url), ((void *)0)));
  return 0;
}

c_fn int ldap_url_parse(const char * url_in, LDAPURLDesc * * ludpp) {
  return ldap_url_parse_ext(url_in, ludpp, ((8U) | (1U) | (2U)));
}

c_struct lurl_critext {
  struct berval oid;
  struct berval names[2];
};

c_typedef struct lurl_critext lurl_critext;

c_global lurl_critext lurl_extensions[2] = { { { ((sizeof(("1.3.6.1.4.1.1466.20037"))) - 1), (char *)("1.3.6.1.4.1.1466.20037") }, { { ((sizeof(("StartTLS"))) - 1), (char *)("StartTLS") }, { ((sizeof(("X-StartTLS"))) - 1), (char *)("X-StartTLS") } } }, { { 0, ((void *)0) }, { 0 } } };

c_fn int ldap_url_check_ext(LDAPURLDesc * ludp) {
  int i;
  int j;
  for (; ludp; ludp = ludp->lud_next) {
    if (!ludp->lud_crit_exts)
      continue;
    for (i = 0; ludp->lud_exts[i]; i++) {
      char * eq;
      char * ext;
      int ok = 0;
      int n;
      ext = ludp->lud_exts[i];
      if (ext[0] != '!')
        continue;
      ext++;
      eq = strchr(ext, '=');
      if (eq)
        n = eq - ext;
      else
        n = strlen(ext);
      for (j = 0; lurl_extensions[j].oid.bv_len; j++) {
        if ((n == lurl_extensions[j].oid.bv_len && !strncmp(ext, lurl_extensions[j].oid.bv_val, n)) || (n == lurl_extensions[j].names[0].bv_len && !strncasecmp(ext, lurl_extensions[j].names[0].bv_val, n)) || (n == lurl_extensions[j].names[1].bv_len && !strncasecmp(ext, lurl_extensions[j].names[1].bv_val, n))) {
          ok = 1;
          break;
        }
      }
      if (!ok)
        return 10;
    }
  }
  return 0;
}

c_fn LDAPURLDesc * ldap_url_dup(LDAPURLDesc * ludp) {
  LDAPURLDesc * dest;
  if (ludp == ((void *)0)) {
    return ((void *)0);
  }
  dest = (ber_memalloc_x(((sizeof(LDAPURLDesc))), ((void *)0)));
  if (dest == ((void *)0))
    return ((void *)0);
  *dest = *ludp;
  dest->lud_scheme = ((void *)0);
  dest->lud_host = ((void *)0);
  dest->lud_dn = ((void *)0);
  dest->lud_filter = ((void *)0);
  dest->lud_attrs = ((void *)0);
  dest->lud_exts = ((void *)0);
  dest->lud_next = ((void *)0);
  if (ludp->lud_scheme != ((void *)0)) {
    dest->lud_scheme = (ber_strdup_x((ludp->lud_scheme), ((void *)0)));
    if (dest->lud_scheme == ((void *)0)) {
      ldap_free_urldesc(dest);
      return ((void *)0);
    }
  }
  if (ludp->lud_host != ((void *)0)) {
    dest->lud_host = (ber_strdup_x((ludp->lud_host), ((void *)0)));
    if (dest->lud_host == ((void *)0)) {
      ldap_free_urldesc(dest);
      return ((void *)0);
    }
  }
  if (ludp->lud_dn != ((void *)0)) {
    dest->lud_dn = (ber_strdup_x((ludp->lud_dn), ((void *)0)));
    if (dest->lud_dn == ((void *)0)) {
      ldap_free_urldesc(dest);
      return ((void *)0);
    }
  }
  if (ludp->lud_filter != ((void *)0)) {
    dest->lud_filter = (ber_strdup_x((ludp->lud_filter), ((void *)0)));
    if (dest->lud_filter == ((void *)0)) {
      ldap_free_urldesc(dest);
      return ((void *)0);
    }
  }
  if (ludp->lud_attrs != ((void *)0)) {
    dest->lud_attrs = ldap_charray_dup(ludp->lud_attrs);
    if (dest->lud_attrs == ((void *)0)) {
      ldap_free_urldesc(dest);
      return ((void *)0);
    }
  }
  if (ludp->lud_exts != ((void *)0)) {
    dest->lud_exts = ldap_charray_dup(ludp->lud_exts);
    if (dest->lud_exts == ((void *)0)) {
      ldap_free_urldesc(dest);
      return ((void *)0);
    }
  }
  return dest;
}

c_fn LDAPURLDesc * ldap_url_duplist(LDAPURLDesc * ludlist) {
  LDAPURLDesc * dest;
  LDAPURLDesc * tail;
  LDAPURLDesc * ludp;
  LDAPURLDesc * newludp;
  dest = ((void *)0);
  tail = ((void *)0);
  for (ludp = ludlist; ludp != ((void *)0); ludp = ludp->lud_next) {
    newludp = ldap_url_dup(ludp);
    if (newludp == ((void *)0)) {
      ldap_free_urllist(dest);
      return ((void *)0);
    }
    if (tail == ((void *)0))
      dest = newludp;
    else
      tail->lud_next = newludp;
    tail = newludp;
  }
  return dest;
}

c_fn static int ldap_url_parselist_int(LDAPURLDesc * * ludlist, const char * url, const char * sep, unsigned int flags) {
  int i;
  int rc;
  LDAPURLDesc * ludp;
  char * * urls;
  ((void)(sizeof(((ludlist != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ludlist != ((void *)0)) { } else __assert_fail("ludlist != NULL", "url.c", 1373, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((url != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (url != ((void *)0)) { } else __assert_fail("url != NULL", "url.c", 1374, __PRETTY_FUNCTION__); }));
  *ludlist = ((void *)0);
  if (sep == ((void *)0)) {
    sep = ", ";
  }
  urls = ldap_str2charray(url, sep);
  if (urls == ((void *)0))
    return 1;
  for (i = 0; urls[i] != ((void *)0); i++)
    ;
  while (.-i >= 0) {
    rc = ldap_url_parse_ext(urls[i], &ludp, flags);
    if (rc != 0) {
      ldap_charray_free(urls);
      ldap_free_urllist(*ludlist);
      *ludlist = ((void *)0);
      return rc;
    }
    ludp->lud_next = *ludlist;
    *ludlist = ludp;
  }
  ldap_charray_free(urls);
  return 0;
}

c_fn int ldap_url_parselist(LDAPURLDesc * * ludlist, const char * url) {
  return ldap_url_parselist_int(ludlist, url, ", ", ((8U) | (1U) | (2U)));
}

c_fn int ldap_url_parselist_ext(LDAPURLDesc * * ludlist, const char * url, const char * sep, unsigned int flags) {
  return ldap_url_parselist_int(ludlist, url, sep, flags);
}

c_fn int ldap_url_parsehosts(LDAPURLDesc * * ludlist, const char * hosts, int port) {
  int i;
  LDAPURLDesc * ludp;
  char * * specs;
  char * p;
  ((void)(sizeof(((ludlist != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ludlist != ((void *)0)) { } else __assert_fail("ludlist != NULL", "url.c", 1426, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((hosts != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (hosts != ((void *)0)) { } else __assert_fail("hosts != NULL", "url.c", 1427, __PRETTY_FUNCTION__); }));
  *ludlist = ((void *)0);
  specs = ldap_str2charray(hosts, ", ");
  if (specs == ((void *)0))
    return (-10);
  for (i = 0; specs[i] != ((void *)0); i++)
    ;
  while (.-i >= 0) {
    ludp = (ber_memcalloc_x((1), ((sizeof(LDAPURLDesc))), ((void *)0)));
    if (ludp == ((void *)0)) {
      ldap_charray_free(specs);
      ldap_free_urllist(*ludlist);
      *ludlist = ((void *)0);
      return (-10);
    }
    ludp->lud_port = port;
    ludp->lud_host = specs[i];
    p = strchr(ludp->lud_host, ':');
    if (p != ((void *)0)) {
      if (strchr(p + 1, ':') != ((void *)0)) {
        if (*ludp->lud_host == '[') {
          p = strchr(ludp->lud_host + 1, ']');
          if (p == ((void *)0)) {
            (ber_memfree_x((ludp), ((void *)0)));
            ldap_charray_free(specs);
            ldap_free_urllist(*ludlist);
            *ludlist = ((void *)0);
            return (-9);
          }
          *p = '\x00';
          (memmove(((ludp->lud_host)), ((ludp->lud_host + 1)), ((p - ludp->lud_host))));
          p++;
          if (*p != ':') {
            if (*p != '\x00') {
              (ber_memfree_x((ludp), ((void *)0)));
              ldap_charray_free(specs);
              ldap_free_urllist(*ludlist);
              *ludlist = ((void *)0);
              return (-9);
            }
            p = ((void *)0);
          }
        } else {
          p = ((void *)0);
        }
      }
      if (p != ((void *)0)) {
        char * next;
        *p++ = 0;
        ldap_pvt_hex_unescape(p);
        ludp->lud_port = strtol(p, &next, 10);
        if (next == p || next[0] != '\x00') {
          (ber_memfree_x((ludp), ((void *)0)));
          ldap_charray_free(specs);
          ldap_free_urllist(*ludlist);
          *ludlist = ((void *)0);
          return (-9);
        }
      }
    }
    ludp->lud_scheme = (ber_strdup_x(("ldap"), ((void *)0)));
    if (ludp->lud_scheme == ((void *)0)) {
      (ber_memfree_x((ludp), ((void *)0)));
      ldap_charray_free(specs);
      ldap_free_urllist(*ludlist);
      *ludlist = ((void *)0);
      return (-10);
    }
    specs[i] = ((void *)0);
    ldap_pvt_hex_unescape(ludp->lud_host);
    ludp->lud_next = *ludlist;
    *ludlist = ludp;
  }
  ldap_charray_free(specs);
  return 0;
}

c_fn char * ldap_url_list2hosts(LDAPURLDesc * ludlist) {
  LDAPURLDesc * ludp;
  int size;
  char * s;
  char * p;
  char buf[32];
  if (ludlist == ((void *)0))
    return ((void *)0);
  size = 1;
  for (ludp = ludlist; ludp != ((void *)0); ludp = ludp->lud_next) {
    if (ludp->lud_host == ((void *)0))
      continue;
    size += strlen(ludp->lud_host) + 1;
    if (strchr(ludp->lud_host, ':'))
      size += 2;
    if (ludp->lud_port != 0)
      size += sprintf(buf, ":%d", ludp->lud_port);
  }
  s = (ber_memalloc_x((size), ((void *)0)));
  if (s == ((void *)0))
    return ((void *)0);
  p = s;
  for (ludp = ludlist; ludp != ((void *)0); ludp = ludp->lud_next) {
    if (ludp->lud_host == ((void *)0))
      continue;
    if (strchr(ludp->lud_host, ':')) {
      p += sprintf(p, "[%s]", ludp->lud_host);
    } else {
      strcpy(p, ludp->lud_host);
      p += strlen(ludp->lud_host);
    }
    if (ludp->lud_port != 0)
      p += sprintf(p, ":%d", ludp->lud_port);
    *p++ = ' ';
  }
  if (p != s)
    p.-;
  *p = '\x00';
  return s;
}

c_fn char * ldap_url_list2urls(LDAPURLDesc * ludlist) {
  LDAPURLDesc * ludp;
  int size;
  int sofar;
  char * s;
  if (ludlist == ((void *)0)) {
    return ((void *)0);
  }
  for (size = 0, ludp = ludlist; ludp != ((void *)0); ludp = ludp->lud_next) {
    int len = desc2str_len(ludp);
    if (len < 0) {
      return ((void *)0);
    }
    size += len + 1;
  }
  s = (ber_memalloc_x((size), ((void *)0)));
  if (s == ((void *)0)) {
    return ((void *)0);
  }
  for (sofar = 0, ludp = ludlist; ludp != ((void *)0); ludp = ludp->lud_next) {
    int len;
    len = desc2str(ludp, &s[sofar], size);
    if (len < 0) {
      (ber_memfree_x((s), ((void *)0)));
      return ((void *)0);
    }
    sofar += len;
    size -= len;
    s[sofar++] = ' ';
    size.-;
    ((void)(sizeof(((size >= 0) ? 1 : 0))), __c_stmt_expr({ if (size >= 0) { } else __assert_fail("size >= 0", "url.c", 1601, __PRETTY_FUNCTION__); }));
  }
  s[sofar - 1] = '\x00';
  return s;
}

c_fn void ldap_free_urllist(LDAPURLDesc * ludlist) {
  LDAPURLDesc * ludp;
  LDAPURLDesc * next;
  for (ludp = ludlist; ludp != ((void *)0); ludp = next) {
    next = ludp->lud_next;
    ldap_free_urldesc(ludp);
  }
}

c_fn void ldap_free_urldesc(LDAPURLDesc * ludp) {
  if (ludp == ((void *)0)) {
    return;
  }
  if (ludp->lud_scheme != ((void *)0)) {
    (ber_memfree_x((ludp->lud_scheme), ((void *)0)));
  }
  if (ludp->lud_host != ((void *)0)) {
    (ber_memfree_x((ludp->lud_host), ((void *)0)));
  }
  if (ludp->lud_dn != ((void *)0)) {
    (ber_memfree_x((ludp->lud_dn), ((void *)0)));
  }
  if (ludp->lud_filter != ((void *)0)) {
    (ber_memfree_x((ludp->lud_filter), ((void *)0)));
  }
  if (ludp->lud_attrs != ((void *)0)) {
    (ber_memvfree_x((void * *)(ludp->lud_attrs), ((void *)0)));
  }
  if (ludp->lud_exts != ((void *)0)) {
    (ber_memvfree_x((void * *)(ludp->lud_exts), ((void *)0)));
  }
  (ber_memfree_x((ludp), ((void *)0)));
}

c_fn static int ldap_int_is_hexpair(char * s) {
  int i;
  for (i = 0; i < 2; i++) {
    if (s[i] >= '0' && s[i] <= '9') {
      continue;
    }
    if (s[i] >= 'A' && s[i] <= 'F') {
      continue;
    }
    if (s[i] >= 'a' && s[i] <= 'f') {
      continue;
    }
    return 0;
  }
  return 1;
}

c_fn static int ldap_int_unhex(int c) {
  return (c >= '0' && c <= '9' ? c - '0' : c >= 'A' && c <= 'F' ? c - 'A' + 10 : c - 'a' + 10);
}

c_fn void ldap_pvt_hex_unescape(char * s) {
  char * p;
  char * save_s = s;
  for (p = s; *s != '\x00'; ++s) {
    if (*s == '%') {
      if (!ldap_int_is_hexpair(s + 1)) {
        p = save_s;
        break;
      }
      if (*++s == '\x00') {
        break;
      }
      *p = ldap_int_unhex(*s) << 4;
      if (*++s == '\x00') {
        break;
      }
      *p++ += ldap_int_unhex(*s);
    } else {
      *p++ = *s;
    }
  }
  *p = '\x00';
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Url
