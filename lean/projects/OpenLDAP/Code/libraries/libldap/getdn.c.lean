import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Getdn

open C99

c_tu_begin sourceTU "libraries/libldap/getdn.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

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

c_typedef struct berval BerValue;

c_proto extern ber_tag_t ber_scanf(BerElement * ber, const char * fmt, ...);

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern int ber_set_option(void * item, int option, const void * invalue);

c_proto extern void ber_memvfree(void * * vector);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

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

c_proto extern char * ber_strndup_x(const char * arg0, ber_len_t arg1, void * ctx);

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

c_proto extern char * ldap_err2string(int err);

c_proto extern char * ldap_get_dn(LDAP * ld, LDAPMessage * entry);

c_struct ldap_ava {
  struct berval la_attr;
  struct berval la_value;
  unsigned int la_flags;
  void * la_private;
};

c_typedef struct ldap_ava LDAPAVA;

c_typedef LDAPAVA * * LDAPRDN;

c_typedef LDAPRDN * LDAPDN;

c_proto extern void ldap_rdnfree(LDAPRDN rdn);

c_proto extern void ldap_dnfree(LDAPDN dn);

c_proto extern int ldap_bv2dn(struct berval * bv, LDAPDN * dn, unsigned int flags);

c_proto extern int ldap_str2dn(const char * str, LDAPDN * dn, unsigned int flags);

c_proto extern int ldap_dn2bv(LDAPDN dn, struct berval * bv, unsigned int flags);

c_proto extern int ldap_dn2str(LDAPDN dn, char * * str, unsigned int flags);

c_proto extern int ldap_bv2rdn(struct berval * bv, LDAPRDN * rdn, char * * next, unsigned int flags);

c_proto extern int ldap_str2rdn(const char * str, LDAPRDN * rdn, char * * next, unsigned int flags);

c_proto extern int ldap_rdn2bv(LDAPRDN rdn, struct berval * bv, unsigned int flags);

c_proto extern int ldap_rdn2str(LDAPRDN rdn, char * * str, unsigned int flags);

c_proto extern int ldap_dn_normalize(const char * in, unsigned int iflags, char * * out, unsigned int oflags);

c_proto extern char * ldap_dn2ufn(const char * dn);

c_proto extern char * * ldap_explode_dn(const char * dn, int notypes);

c_proto extern char * * ldap_explode_rdn(const char * rdn, int notypes);

c_proto extern char * ldap_dn2dcedn(const char * dn);

c_proto extern char * ldap_dcedn2dn(const char * dce);

c_proto extern char * ldap_dn2ad_canonical(const char * dn);

c_proto extern int ldap_get_dn_ber(LDAP * ld, LDAPMessage * e, BerElement * * berout, struct berval * dn);

c_proto extern void ldap_rdnfree_x(LDAPRDN rdn, void * ctx);

c_proto extern void ldap_dnfree_x(LDAPDN dn, void * ctx);

c_proto extern int ldap_bv2dn_x(struct berval * bv, LDAPDN * dn, unsigned int flags, void * ctx);

c_proto extern int ldap_dn2bv_x(LDAPDN dn, struct berval * bv, unsigned int flags, void * ctx);

c_proto extern int ldap_bv2rdn_x(struct berval * arg0, LDAPRDN * arg1, char * * arg2, unsigned int flags, void * ctx);

c_proto extern int ldap_rdn2bv_x(LDAPRDN rdn, struct berval * bv, unsigned int flags, void * ctx);

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_typedef_fn int LDAP_TLS_CONNECT_CB(struct ldap *, void *, void *, void *);

c_global extern const char ldap_utf8_lentab[128];

c_global extern const char ldap_utf8_mintab[32];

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

c_proto extern BerElement * ldap_alloc_ber_with_options(LDAP * ld);

c_proto extern char * ldap_int_parse_numericoid(const char * * sp, int * code, const int flags);

c_proto extern int ldif_is_not_printable(const char * val, ber_len_t vlen);

c_proto static int str2strval(const char * str, ber_len_t stoplen, struct berval * val, const char * * next, unsigned int flags, int * retFlags, void * ctx);

c_proto static int DCE2strval(const char * str, struct berval * val, const char * * next, unsigned int flags, void * ctx);

c_proto static int IA52strval(const char * str, struct berval * val, const char * * next, unsigned int flags, void * ctx);

c_proto static int quotedIA52strval(const char * str, struct berval * val, const char * * next, unsigned int flags, void * ctx);

c_proto static int hexstr2binval(const char * str, struct berval * val, const char * * next, unsigned int flags, void * ctx);

c_proto static int hexstr2bin(const char * str, char * c);

c_proto static int byte2hexpair(const char * val, char * pair);

c_proto static int binval2hexstr(struct berval * val, char * str);

c_proto static int strval2strlen(struct berval * val, unsigned int flags, ber_len_t * len);

c_proto static int strval2str(struct berval * val, char * str, unsigned int flags, ber_len_t * len);

c_proto static int strval2IA5strlen(struct berval * val, unsigned int flags, ber_len_t * len);

c_proto static int strval2IA5str(struct berval * val, char * str, unsigned int flags, ber_len_t * len);

c_proto static int strval2DCEstrlen(struct berval * val, unsigned int flags, ber_len_t * len);

c_proto static int strval2DCEstr(struct berval * val, char * str, unsigned int flags, ber_len_t * len);

c_proto static int strval2ADstrlen(struct berval * val, unsigned int flags, ber_len_t * len);

c_proto static int strval2ADstr(struct berval * val, char * str, unsigned int flags, ber_len_t * len);

c_proto static int dn2domain(LDAPDN dn, struct berval * bv, int pos, int * iRDN);

c_proto static LDAPAVA * ldapava_new(const struct berval * attr, const struct berval * val, unsigned int flags, void * ctx);

c_proto static int rdn2strlen(LDAPRDN rdn, unsigned int flags, ber_len_t * len, int (*s2l)(struct berval *, unsigned int, ber_len_t *));

c_proto static int rdn2str(LDAPRDN rdn, char * str, unsigned int flags, ber_len_t * len, int (*s2s)(struct berval *, char *, unsigned int, ber_len_t *));

c_proto static int rdn2UFNstrlen(LDAPRDN rdn, unsigned int flags, ber_len_t * len);

c_proto static int rdn2UFNstr(LDAPRDN rdn, char * str, unsigned int flags, ber_len_t * len);

c_proto static int rdn2DCEstrlen(LDAPRDN rdn, unsigned int flags, ber_len_t * len);

c_proto static int rdn2DCEstr(LDAPRDN rdn, char * str, unsigned int flag, ber_len_t * len, int first);

c_proto static int rdn2ADstrlen(LDAPRDN rdn, unsigned int flags, ber_len_t * len);

c_proto static int rdn2ADstr(LDAPRDN rdn, char * str, unsigned int flags, ber_len_t * len, int first);

c_fn char * ldap_get_dn(LDAP * ld, LDAPMessage * entry) {
  char * dn;
  BerElement tmp;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_get_dn\x0a");
  } while (0);
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "getdn.c", 95, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID(ld)", "getdn.c", 96, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((entry != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (entry != ((void *)0)) { } else __assert_fail("entry != NULL", "getdn.c", 97, __PRETTY_FUNCTION__); }));
  tmp = *entry->lm_ber;
  if (ber_scanf(&tmp, "{a", &dn) == ((ber_tag_t)-1)) {
    ld->ld_errno = (-4);
    return (((void *)0));
  }
  return (dn);
}

c_fn int ldap_get_dn_ber(LDAP * ld, LDAPMessage * entry, BerElement * * berout, BerValue * dn) {
  BerElement tmp;
  BerElement * ber;
  ber_len_t len = 0;
  int rc = 0;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_get_dn_ber\x0a");
  } while (0);
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "getdn.c", 118, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID(ld)", "getdn.c", 119, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((entry != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (entry != ((void *)0)) { } else __assert_fail("entry != NULL", "getdn.c", 120, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((dn != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (dn != ((void *)0)) { } else __assert_fail("dn != NULL", "getdn.c", 121, __PRETTY_FUNCTION__); }));
  dn->bv_val = ((void *)0);
  dn->bv_len = 0;
  if (berout) {
    *berout = ((void *)0);
    ber = ldap_alloc_ber_with_options(ld);
    if (ber == ((void *)0)) {
      return (-10);
    }
    *berout = ber;
  } else {
    ber = &tmp;
  }
  *ber = *entry->lm_ber;
  if (ber_scanf(ber, "{ml{", dn, &len) == ((ber_tag_t)-1)) {
    rc = ld->ld_errno = (-4);
  }
  if (rc == 0) {
    rc = ber_set_option(ber, 3, &len);
    if (rc != (0)) {
      rc = ld->ld_errno = (-2);
    }
  }
  if (rc != 0 && berout) {
    ber_free(ber, 0);
    *berout = ((void *)0);
  }
  return rc;
}

c_fn char * ldap_dn2ufn(const char * dn) {
  char * out = ((void *)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_dn2ufn\x0a");
  } while (0);
  (void)ldap_dn_normalize(dn, 0U, &out, 64U);
  return (out);
}

c_fn char * * ldap_explode_dn(const char * dn, int notypes) {
  LDAPDN tmpDN;
  char * * values = ((void *)0);
  int iRDN;
  unsigned int flag = notypes ? 64U : 16U;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_explode_dn\x0a");
  } while (0);
  if (ldap_str2dn(dn, &tmpDN, 0U) != 0) {
    return ((void *)0);
  }
  if (tmpDN == ((void *)0)) {
    values = (ber_memalloc_x(((sizeof(char *))), ((void *)0)));
    if (values == ((void *)0))
      return ((void *)0);
    values[0] = ((void *)0);
    return values;
  }
  for (iRDN = 0; tmpDN[iRDN]; iRDN++)
    ;
  values = (ber_memalloc_x(((sizeof(char *)) * (1 + iRDN)), ((void *)0)));
  if (values == ((void *)0)) {
    ldap_dnfree(tmpDN);
    return ((void *)0);
  }
  for (iRDN = 0; tmpDN[iRDN]; iRDN++) {
    if (ldap_rdn2str(tmpDN[iRDN], &values[iRDN], flag)) {
      (ber_memvfree_x((void * *)(values), ((void *)0)));
      ldap_dnfree(tmpDN);
      return ((void *)0);
    }
  }
  ldap_dnfree(tmpDN);
  values[iRDN] = ((void *)0);
  return values;
}

c_fn char * * ldap_explode_rdn(const char * rdn, int notypes) {
  LDAPRDN tmpRDN;
  char * * values = ((void *)0);
  const char * p;
  int iAVA;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_explode_rdn\x0a");
  } while (0);
  if (ldap_str2rdn(rdn, &tmpRDN, (char * *)&p, 0U) != 0 || tmpRDN == ((void *)0)) {
    return (((void *)0));
  }
  for (iAVA = 0; tmpRDN[iAVA]; iAVA++)
    ;
  values = (ber_memcalloc_x((1), ((sizeof(char *)) * (1 + iAVA)), ((void *)0)));
  if (values == ((void *)0)) {
    ldap_rdnfree(tmpRDN);
    return (((void *)0));
  }
  for (iAVA = 0; tmpRDN[iAVA]; iAVA++) {
    ber_len_t l = 0;
    ber_len_t vl;
    ber_len_t al = 0;
    char * str;
    LDAPAVA * ava = tmpRDN[iAVA];
    if (ava->la_flags & 2U) {
      vl = 1 + 2 * ava->la_value.bv_len;
    } else {
      if (strval2strlen(&ava->la_value, ava->la_flags, &vl)) {
        goto error_return;
      }
    }
    if (!notypes) {
      al = ava->la_attr.bv_len;
      l = vl + ava->la_attr.bv_len + 1;
      str = (ber_memalloc_x((l + 1), ((void *)0)));
      if (str == ((void *)0)) {
        goto error_return;
      }
      (memmove(((str)), ((ava->la_attr.bv_val)), ((ava->la_attr.bv_len))));
      str[al++] = '=';
    } else {
      l = vl;
      str = (ber_memalloc_x((l + 1), ((void *)0)));
      if (str == ((void *)0)) {
        goto error_return;
      }
    }
    if (ava->la_flags & 2U) {
      str[al++] = '#';
      if (binval2hexstr(&ava->la_value, &str[al])) {
        goto error_return;
      }
    } else {
      if (strval2str(&ava->la_value, &str[al], ava->la_flags, &vl)) {
        goto error_return;
      }
    }
    str[l] = '\x00';
    values[iAVA] = str;
  }
  values[iAVA] = ((void *)0);
  ldap_rdnfree(tmpRDN);
  return (values);
  error_return:
  ;
  ber_memvfree((void * *)(values));
  ldap_rdnfree(tmpRDN);
  return (((void *)0));
}

c_fn char * ldap_dn2dcedn(const char * dn) {
  char * out = ((void *)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_dn2dcedn\x0a");
  } while (0);
  (void)ldap_dn_normalize(dn, 0U, &out, 48U);
  return (out);
}

c_fn char * ldap_dcedn2dn(const char * dce) {
  char * out = ((void *)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_dcedn2dn\x0a");
  } while (0);
  (void)ldap_dn_normalize(dce, 48U, &out, 16U);
  return (out);
}

c_fn char * ldap_dn2ad_canonical(const char * dn) {
  char * out = ((void *)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_dn2ad_canonical\x0a");
  } while (0);
  (void)ldap_dn_normalize(dn, 0U, &out, 80U);
  return (out);
}

c_fn int ldap_dn_normalize(const char * dnin, unsigned int fin, char * * dnout, unsigned int fout) {
  int rc;
  LDAPDN tmpDN = ((void *)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_dn_normalize\x0a");
  } while (0);
  ((void)(sizeof(((dnout != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (dnout != ((void *)0)) { } else __assert_fail("dnout != NULL", "getdn.c", 371, __PRETTY_FUNCTION__); }));
  *dnout = ((void *)0);
  if (dnin == ((void *)0)) {
    return (0);
  }
  rc = ldap_str2dn(dnin, &tmpDN, fin);
  if (rc != 0) {
    return (rc);
  }
  rc = ldap_dn2str(tmpDN, dnout, fout);
  ldap_dnfree(tmpDN);
  return (rc);
}

c_fn static LDAPAVA * ldapava_new(const struct berval * attr, const struct berval * val, unsigned int flags, void * ctx) {
  LDAPAVA * ava;
  ((void)(sizeof(((attr != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (attr != ((void *)0)) { } else __assert_fail("attr != NULL", "getdn.c", 576, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 577, __PRETTY_FUNCTION__); }));
  ava = (ber_memalloc_x(((sizeof(LDAPAVA)) + attr->bv_len + 1), (ctx)));
  if (ava) {
    ava->la_attr.bv_len = attr->bv_len;
    ava->la_attr.bv_val = (char *)(ava + 1);
    (memmove(((ava->la_attr.bv_val)), ((attr->bv_val)), ((attr->bv_len))));
    ava->la_attr.bv_val[attr->bv_len] = '\x00';
    ava->la_value = *val;
    ava->la_flags = flags | 32U;
    ava->la_private = ((void *)0);
  }
  return (ava);
}

c_fn static void ldapava_free(LDAPAVA * ava, void * ctx) {
  ((void)(sizeof(((ava != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ava != ((void *)0)) { } else __assert_fail("ava != NULL", "getdn.c", 599, __PRETTY_FUNCTION__); }));
  if (ava->la_flags & 32U)
    (ber_memfree_x((ava->la_value.bv_val), (ctx)));
  (ber_memfree_x((ava), (ctx)));
}

c_fn void ldap_rdnfree(LDAPRDN rdn) {
  ldap_rdnfree_x(rdn, ((void *)0));
}

c_fn void ldap_rdnfree_x(LDAPRDN rdn, void * ctx) {
  int iAVA;
  if (rdn == ((void *)0)) {
    return;
  }
  for (iAVA = 0; rdn[iAVA]; iAVA++) {
    ldapava_free(rdn[iAVA], ctx);
  }
  (ber_memfree_x((rdn), (ctx)));
}

c_fn void ldap_dnfree(LDAPDN dn) {
  ldap_dnfree_x(dn, ((void *)0));
}

c_fn void ldap_dnfree_x(LDAPDN dn, void * ctx) {
  int iRDN;
  if (dn == ((void *)0)) {
    return;
  }
  for (iRDN = 0; dn[iRDN]; iRDN++) {
    ldap_rdnfree_x(dn[iRDN], ctx);
  }
  (ber_memfree_x((dn), (ctx)));
}

c_fn int ldap_str2dn(const char * str, LDAPDN * dn, unsigned int flags) {
  struct berval bv;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 686, __PRETTY_FUNCTION__); }));
  bv.bv_len = strlen(str);
  bv.bv_val = (char *)str;
  return ldap_bv2dn_x(&bv, dn, flags, ((void *)0));
}

c_fn int ldap_bv2dn(struct berval * bv, LDAPDN * dn, unsigned int flags) {
  return ldap_bv2dn_x(bv, dn, flags, ((void *)0));
}

c_fn int ldap_bv2dn_x(struct berval * bvin, LDAPDN * dn, unsigned int flags, void * ctx) {
  const char * p;
  int rc = (-4);
  int nrdns = 0;
  LDAPDN newDN = ((void *)0);
  LDAPRDN newRDN = ((void *)0);
  LDAPRDN tmpDN_[32];
  LDAPRDN * tmpDN = tmpDN_;
  int num_slots = 32;
  char * str;
  char * end;
  char * copy = ((void *)0);
  struct berval bvtmp;
  struct berval * bv = &bvtmp;
  ((void)(sizeof(((bvin != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bvin != ((void *)0)) { } else __assert_fail("bvin != NULL", "getdn.c", 713, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((bvin->bv_val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bvin->bv_val != ((void *)0)) { } else __assert_fail("bvin->bv_val != NULL", "getdn.c", 714, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((dn != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (dn != ((void *)0)) { } else __assert_fail("dn != NULL", "getdn.c", 715, __PRETTY_FUNCTION__); }));
  *bv = *bvin;
  str = bv->bv_val;
  end = str + bv->bv_len;
  *dn = ((void *)0);
  switch (((flags) & 240U)) {
  case 0U:
  case 16U:
  case 48U:
    break;
  case 32U:
    if (bv->bv_len > 0 && str[0] == '<') {
      if (bv->bv_len < 2 || end[-1] != '>') {
        return (-4);
      }
      bv->bv_val++;
      bv->bv_len -= 2;
      str++;
      end.-;
    }
  break;
  case 64U:
  case 80U:
    return (-9);
  case 240U:
  default:
    return (-9);
  }
  if (bv->bv_len == 0) {
    return 0;
  }
  if (memchr(bv->bv_val, '\x00', bv->bv_len) != ((void *)0)) {
    return (-4);
  }
  copy = (ber_memalloc_x((bv->bv_len + 1), (ctx)));
  if (copy == ((void *)0)) {
    return (-10);
  }
  (memmove(((copy)), ((bv->bv_val)), ((bv->bv_len))));
  copy[bv->bv_len] = '\x00';
  bv->bv_val = copy;
  str = copy;
  end = copy + bv->bv_len;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (4)))
      ldap_log_printf(((void *)0), (4), "=> ldap_bv2dn(%s,%u)\x0a", str, flags);
  } while (0);
  p = str;
  if (((flags) & 240U) == 48U) {
    if (!((p[0]) == '/')) {
      goto parsing_error;
    }
    p++;
  }
  for (; p < end; p++) {
    int err;
    struct berval tmpbv;
    tmpbv.bv_len = bv->bv_len - (p - str);
    tmpbv.bv_val = (char *)p;
    err = ldap_bv2rdn_x(&tmpbv, &newRDN, (char * *)&p, flags, ctx);
    if (err != 0) {
      goto parsing_error;
    }
    if (p < end && p[0]) {
      switch (((flags) & 240U)) {
      case 16U:
        if (!((p[0]) == ',')) {
          rc = (-4);
          goto parsing_error;
        }
      break;
      case 0U:
      case 32U:
        if (!(((p[0]) == ',') || (p[0]) == ';')) {
          rc = (-4);
          goto parsing_error;
        }
      break;
      case 48U:
        if (!((p[0]) == '/')) {
          rc = (-4);
          goto parsing_error;
        }
      break;
      }
    }
    tmpDN[nrdns++] = newRDN;
    newRDN = ((void *)0);
    if (nrdns == num_slots) {
      LDAPRDN * tmp;
      if (tmpDN == tmpDN_) {
        tmp = (ber_memalloc_x((num_slots * 2 * (sizeof(LDAPRDN *))), (ctx)));
        if (tmp == ((void *)0)) {
          rc = (-10);
          goto parsing_error;
        }
        (memmove(((tmp)), ((tmpDN)), ((num_slots * (sizeof(LDAPRDN *))))));
      } else {
        tmp = (ber_memrealloc_x((tmpDN), (num_slots * 2 * (sizeof(LDAPRDN *))), (ctx)));
        if (tmp == ((void *)0)) {
          rc = (-10);
          goto parsing_error;
        }
      }
      tmpDN = tmp;
      num_slots *= 2;
    }
    if (p >= end || p[0] == '\x00') {
      newDN = (LDAPDN)(ber_memalloc_x(((sizeof(LDAPRDN *)) * (nrdns + 1)), (ctx)));
      if (newDN == ((void *)0)) {
        rc = (-10);
        goto parsing_error;
      } else {
        int i;
        if (((flags) & 240U) == 48U) {
          for (i = 0; i < nrdns; i++)
            newDN[i] = tmpDN[nrdns - 1 - i];
        } else {
          for (i = 0; i < nrdns; i++)
            newDN[i] = tmpDN[i];
        }
        newDN[nrdns] = ((void *)0);
        rc = 0;
      }
      goto return_result;
    }
  }
  parsing_error:
  ;
  if (newRDN) {
    ldap_rdnfree_x(newRDN, ctx);
  }
  for (nrdns.-; nrdns >= 0; nrdns.-) {
    ldap_rdnfree_x(tmpDN[nrdns], ctx);
  }
  return_result:
  ;
  if (tmpDN != tmpDN_) {
    (ber_memfree_x((tmpDN), (ctx)));
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (4)))
      ldap_log_printf(((void *)0), (4), "<= ldap_bv2dn(%s)=%d %s\x0a", str, rc, rc ? ldap_err2string(rc) : "");
  } while (0);
  if (copy != ((void *)0)) {
    (ber_memfree_x((copy), (ctx)));
  }
  *dn = newDN;
  return (rc);
}

c_fn int ldap_str2rdn(const char * str, LDAPRDN * rdn, char * * n_in, unsigned int flags) {
  struct berval bv;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 936, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((str[0] != '\x00') ? 1 : 0))), __c_stmt_expr({ if (str[0] != '\x00') { } else __assert_fail("str[ 0 ] != '\\0'", "getdn.c", 937, __PRETTY_FUNCTION__); }));
  bv.bv_len = strlen(str);
  bv.bv_val = (char *)str;
  return ldap_bv2rdn_x(&bv, rdn, n_in, flags, ((void *)0));
}

c_fn int ldap_bv2rdn(struct berval * bv, LDAPRDN * rdn, char * * n_in, unsigned int flags) {
  return ldap_bv2rdn_x(bv, rdn, n_in, flags, ((void *)0));
}

c_fn int ldap_bv2rdn_x(struct berval * bv, LDAPRDN * rdn, char * * n_in, unsigned int flags, void * ctx) {
  const char * * n = (const char * *)n_in;
  const char * p;
  int navas = 0;
  int state = 0;
  int rc = (-4);
  int attrTypeEncoding = 1U;
  int attrValueEncoding = 1U;
  struct berval attrType = { 0L, ((void *)0) };
  struct berval attrValue = { 0L, ((void *)0) };
  LDAPRDN newRDN = ((void *)0);
  LDAPAVA * tmpRDN_[8];
  LDAPAVA * * tmpRDN = tmpRDN_;
  int num_slots = 8;
  char * str;
  char * orig;
  char * copy = ((void *)0);
  ber_len_t stoplen;
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "getdn.c", 974, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((bv->bv_len != 0) ? 1 : 0))), __c_stmt_expr({ if (bv->bv_len != 0) { } else __assert_fail("bv->bv_len != 0", "getdn.c", 975, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((bv->bv_val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv->bv_val != ((void *)0)) { } else __assert_fail("bv->bv_val != NULL", "getdn.c", 976, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rdn || flags & 512U) ? 1 : 0))), __c_stmt_expr({ if (rdn || flags & 512U) { } else __assert_fail("rdn || flags & LDAP_DN_SKIP", "getdn.c", 977, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((n != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (n != ((void *)0)) { } else __assert_fail("n != NULL", "getdn.c", 978, __PRETTY_FUNCTION__); }));
  orig = bv->bv_val;
  str = orig;
  stoplen = bv->bv_len;
  if (rdn) {
    *rdn = ((void *)0);
  }
  *n = ((void *)0);
  switch (((flags) & 240U)) {
  case 0U:
  case 16U:
  case 32U:
  case 48U:
    break;
  case 64U:
  case 80U:
    return (-9);
  case 240U:
  default:
    return (-9);
  }
  if (bv->bv_len == 0) {
    return 0;
  }
  if (memchr(bv->bv_val, '\x00', bv->bv_len) != ((void *)0)) {
    return (-4);
  }
  copy = (ber_memalloc_x((bv->bv_len + 1), (ctx)));
  if (copy == ((void *)0)) {
    return (-10);
  }
  (memmove(((copy)), ((bv->bv_val)), ((bv->bv_len))));
  copy[bv->bv_len] = '\x00';
  str = copy;
  p = str;
  for (; p[0] || state == 1024; ) {
    switch (state) {
    case 0:
      if (((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d')) {
        if (!((((flags) & 240U) == 32U) || !((flags) & 8192U))) {
          goto parsing_error;
        }
        p++;
      }
    if (((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d')) {
      if (!((((flags) & 240U) == 32U) || !((flags) & (4096U | 8192U)))) {
        goto parsing_error;
      }
      p++;
      while (p[0] && ((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d')) {
        p++;
      }
      if (!p[0]) {
        goto parsing_error;
      }
    }
    if (((p[0]) >= '0' && (p[0]) <= '9')) {
      state = 2;
      break;
    }
    if (!(((p[0]) >= 'a' && (p[0]) <= 'z') || ((p[0]) >= 'A' && (p[0]) <= 'Z'))) {
      goto parsing_error;
    }
    if (((flags) & 240U) == 32U) {
      if (flags & 61440U) {
        if (!strncmp(p, "OID.", 4) || !strncmp(p, "oid.", 4)) {
          p += 4;
          state = 2;
          break;
        }
      } else {
        if (!strncasecmp(p, "oid.", 4)) {
          p += 4;
          state = 2;
          break;
        }
      }
    }
    state = 3;
    break;
    case 2:
      {
        int err = 0;
        attrType.bv_val = ldap_int_parse_numericoid(&p, &err, 128U);
        if (err != 0) {
          goto parsing_error;
        }
        attrType.bv_len = p - attrType.bv_val;
        attrTypeEncoding = 2U;
        state = 256;
        break;
      }
    case 3:
      {
        const char * startPos;
        const char * endPos = ((void *)0);
        ber_len_t len;
        for (startPos = p++; p[0]; p++) {
          if ((((((p[0]) >= 'a' && (p[0]) <= 'z') || ((p[0]) >= 'A' && (p[0]) <= 'Z')) || ((p[0]) >= '0' && (p[0]) <= '9')) || (p[0]) == '-')) {
            continue;
          }
          if ((p[0]) == ';') {
            if (flags & 61440U) {
              goto parsing_error;
            }
            endPos = p;
            for (; ((((((p[0]) >= 'a' && (p[0]) <= 'z') || ((p[0]) >= 'A' && (p[0]) <= 'Z')) || ((p[0]) >= '0' && (p[0]) <= '9')) || (p[0]) == '-') || ((p[0]) == ';')) || ((p[0]) == ';'); p++) {
              ;
            }
            break;
          }
          break;
        }
        len = (endPos ? endPos : p) - startPos;
        if (len == 0) {
          goto parsing_error;
        }
        attrTypeEncoding = 1U;
        state = 256;
        if (flags & 512U) {
          break;
        }
        attrType.bv_val = (char *)startPos;
        attrType.bv_len = len;
        break;
      }
    case 256:
      if (((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d')) {
        if (!((((flags) & 240U) == 32U) || !((flags) & (4096U | 8192U)))) {
          goto parsing_error;
        }
        for (p++; ((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d'); p++) {
        }
      }
    if (!((p[0]) == '=')) {
      goto parsing_error;
    }
    p++;
    if (((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d')) {
      if (!((((flags) & 240U) == 32U) || !((flags) & (4096U | 8192U)))) {
        goto parsing_error;
      }
      for (p++; ((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d'); p++) {
      }
    }
    if ((p[0]) == '#') {
      p++;
      attrValueEncoding = 2U;
      state = 80;
      break;
    }
    if ((flags & 61440U) && (attrTypeEncoding == 2U)) {
      goto parsing_error;
    }
    attrValueEncoding = 1U;
    if ((((flags) & 240U) == 32U) || (((flags) & 240U) == 0U)) {
      if ((p[0]) == '"') {
        p++;
        state = 48;
        break;
      }
      if (((flags) & 240U) == 32U) {
        state = 64;
        break;
      }
    }
    if (!p[0]) {
      state = 1024;
    } else {
      state = 32;
    }
    break;
    case 80:
      if (hexstr2binval(p, &attrValue, &p, flags, ctx)) {
        goto parsing_error;
      }
    state = 1024;
    break;
    case 32:
      switch (((flags) & 240U)) {
      case 0U:
      case 16U:
        if (str2strval(p, stoplen - (p - str), &attrValue, &p, flags, &attrValueEncoding, ctx)) {
          goto parsing_error;
        }
      break;
      case 48U:
        if (DCE2strval(p, &attrValue, &p, flags, ctx)) {
          goto parsing_error;
        }
      break;
      default:
        ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", "getdn.c", 1296, __PRETTY_FUNCTION__); }));
      }
    state = 1024;
    break;
    case 64:
      if (IA52strval(p, &attrValue, &p, flags, ctx)) {
        goto parsing_error;
      }
    state = 1024;
    break;
    case 48:
      if (quotedIA52strval(p, &attrValue, &p, flags, ctx)) {
        goto parsing_error;
      }
    state = 1024;
    break;
    case 1024:
      {
        int rdnsep = 0;
        if (!(flags & 512U)) {
          LDAPAVA * ava;
          ava = ldapava_new(&attrType, &attrValue, attrValueEncoding, ctx);
          if (ava == ((void *)0)) {
            rc = (-10);
            goto parsing_error;
          }
          tmpRDN[navas++] = ava;
          attrValue.bv_val = ((void *)0);
          attrValue.bv_len = 0;
          if (navas == num_slots) {
            LDAPAVA * * tmp;
            if (tmpRDN == tmpRDN_) {
              tmp = (ber_memalloc_x((num_slots * 2 * (sizeof(LDAPAVA *))), (ctx)));
              if (tmp == ((void *)0)) {
                rc = (-10);
                goto parsing_error;
              }
              (memmove(((tmp)), ((tmpRDN)), ((num_slots * (sizeof(LDAPAVA *))))));
            } else {
              tmp = (ber_memrealloc_x((tmpRDN), (num_slots * 2 * (sizeof(LDAPAVA *))), (ctx)));
              if (tmp == ((void *)0)) {
                rc = (-10);
                goto parsing_error;
              }
            }
            tmpRDN = tmp;
            num_slots *= 2;
          }
        }
        switch (((flags) & 240U)) {
        case 0U:
        case 16U:
        case 32U:
          if (!((p[0]) == '+')) {
            rdnsep = 1;
          }
        break;
        case 48U:
          if (!((p[0]) == ',')) {
            rdnsep = 1;
          }
        break;
        }
        if (rdnsep) {
          *n = orig + (p - str);
          if (!(flags & 512U)) {
            newRDN = (LDAPRDN)(ber_memalloc_x(((sizeof(LDAPAVA)) * (navas + 1)), (ctx)));
            if (newRDN == ((void *)0)) {
              rc = (-10);
              goto parsing_error;
            } else {
              (memmove(((newRDN)), ((tmpRDN)), (((sizeof(LDAPAVA *)) * navas))));
              newRDN[navas] = ((void *)0);
            }
          }
          rc = 0;
          goto return_result;
        }
        attrType.bv_val = ((void *)0);
        attrValue.bv_val = ((void *)0);
        p++;
        state = 0;
        break;
      }
    default:
      ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", "getdn.c", 1420, __PRETTY_FUNCTION__); }));
    goto parsing_error;
    }
  }
  *n = orig + (p - str);
  parsing_error:
  ;
  if (attrValue.bv_val) {
    (ber_memfree_x((attrValue.bv_val), (ctx)));
  }
  for (navas.-; navas >= 0; navas.-) {
    ldapava_free(tmpRDN[navas], ctx);
  }
  return_result:
  ;
  if (copy != ((void *)0)) {
    (ber_memfree_x((copy), (ctx)));
  }
  if (tmpRDN != tmpRDN_) {
    (ber_memfree_x((tmpRDN), (ctx)));
  }
  if (rdn) {
    *rdn = newRDN;
  }
  return (rc);
}

c_fn static int str2strval(const char * str, ber_len_t stoplen, struct berval * val, const char * * next, unsigned int flags, int * retFlags, void * ctx) {
  const char * p;
  const char * end;
  const char * startPos;
  const char * endPos = ((void *)0);
  ber_len_t len;
  ber_len_t escapes;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 1465, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 1466, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((next != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (next != ((void *)0)) { } else __assert_fail("next != NULL", "getdn.c", 1467, __PRETTY_FUNCTION__); }));
  *next = ((void *)0);
  end = str + stoplen;
  for (startPos = p = str, escapes = 0; p < end; p++) {
    if ((p[0]) == '\x5c') {
      p++;
      if (p[0] == '\x00') {
        return (1);
      }
      if ((((p[0]) == '\x5c') || ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+') || ((p[0]) == '"') || (p[0]) == '<' || (p[0]) == '>') || ((p[0]) == '=') || ((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d') || ((p[0]) == '#'))) {
        escapes++;
        continue;
      }
      if ((((((p)[0]) >= '0' && ((p)[0]) <= '9') || (((p)[0]) >= 'a' && ((p)[0]) <= 'f') || (((p)[0]) >= 'A' && ((p)[0]) <= 'F')) && ((((p)[1]) >= '0' && ((p)[1]) <= '9') || (((p)[1]) >= 'a' && ((p)[1]) <= 'f') || (((p)[1]) >= 'A' && ((p)[1]) <= 'F')))) {
        char c;
        hexstr2bin(p, &c);
        escapes += 2;
        if (!((c) >= ' ' && (c) <= '~')) {
          *retFlags = 4U;
        }
        p++;
        continue;
      }
      if (61440U & flags) {
        return (1);
      }
      return (1);
    } else
      if (!((p[0]) >= ' ' && (p[0]) <= '~')) {
        if (p[0] == '\x00') {
          return (1);
        }
        *retFlags = 4U;
      } else
        if (((((flags) & 240U) == 0U) && ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+'))) || ((((flags) & 240U) == 16U) && (((p[0]) == ',') || ((p[0]) == '+')))) {
          break;
        } else
          if ((((p[0]) == '\x5c') || ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+') || ((p[0]) == '"') || (p[0]) == '<' || (p[0]) == '>'))) {
            return (1);
          }
  }
  if (p > startPos + 1 && ((p[-1]) == ' ' || (p[-1]) == '\x09' || (p[-1]) == '\x0a' || (p[-1]) == '\x0d') && !((p[-2]) == '\x5c')) {
    if (flags & 61440U) {
      return (1);
    }
    for (endPos = p - 1; endPos > startPos + 1 && ((endPos[-1]) == ' ' || (endPos[-1]) == '\x09' || (endPos[-1]) == '\x0a' || (endPos[-1]) == '\x0d') && !((endPos[-2]) == '\x5c'); endPos.-) {
    }
  }
  *next = p;
  if (flags & 512U) {
    return (0);
  }
  len = (endPos ? endPos : p) - startPos - escapes;
  val->bv_len = len;
  if (escapes == 0) {
    if (*retFlags & 4U) {
      val->bv_val = (ber_memalloc_x((len + 1), (ctx)));
      if (val->bv_val == ((void *)0)) {
        return (1);
      }
      (memmove(((val->bv_val)), ((startPos)), ((len))));
      val->bv_val[len] = '\x00';
    } else {
      val->bv_val = (ber_strndup_x((startPos), (len), (ctx)));
    }
  } else {
    ber_len_t s;
    ber_len_t d;
    val->bv_val = (ber_memalloc_x((len + 1), (ctx)));
    if (val->bv_val == ((void *)0)) {
      return (1);
    }
    for (s = 0, d = 0; d < len; ) {
      if ((startPos[s]) == '\x5c') {
        s++;
        if ((((startPos[s]) == '\x5c') || ((((startPos[s]) == ',') || (startPos[s]) == ';') || ((startPos[s]) == '+') || ((startPos[s]) == '"') || (startPos[s]) == '<' || (startPos[s]) == '>') || ((startPos[s]) == '=') || ((startPos[s]) == ' ' || (startPos[s]) == '\x09' || (startPos[s]) == '\x0a' || (startPos[s]) == '\x0d') || ((startPos[s]) == '#'))) {
          val->bv_val[d++] = startPos[s++];
        } else
          if ((((((&startPos[s])[0]) >= '0' && ((&startPos[s])[0]) <= '9') || (((&startPos[s])[0]) >= 'a' && ((&startPos[s])[0]) <= 'f') || (((&startPos[s])[0]) >= 'A' && ((&startPos[s])[0]) <= 'F')) && ((((&startPos[s])[1]) >= '0' && ((&startPos[s])[1]) <= '9') || (((&startPos[s])[1]) >= 'a' && ((&startPos[s])[1]) <= 'f') || (((&startPos[s])[1]) >= 'A' && ((&startPos[s])[1]) <= 'F')))) {
            char c;
            hexstr2bin(&startPos[s], &c);
            val->bv_val[d++] = c;
            s += 2;
          } else {
            ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", "getdn.c", 1598, __PRETTY_FUNCTION__); }));
          }
      } else {
        val->bv_val[d++] = startPos[s++];
      }
    }
    val->bv_val[d] = '\x00';
    ((void)(sizeof(((d == len) ? 1 : 0))), __c_stmt_expr({ if (d == len) { } else __assert_fail("d == len", "getdn.c", 1607, __PRETTY_FUNCTION__); }));
  }
  return (0);
}

c_fn static int DCE2strval(const char * str, struct berval * val, const char * * next, unsigned int flags, void * ctx) {
  const char * p;
  const char * startPos;
  const char * endPos = ((void *)0);
  ber_len_t len;
  ber_len_t escapes;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 1619, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 1620, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((next != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (next != ((void *)0)) { } else __assert_fail("next != NULL", "getdn.c", 1621, __PRETTY_FUNCTION__); }));
  *next = ((void *)0);
  for (startPos = p = str, escapes = 0; p[0]; p++) {
    if ((p[0]) == '\x5c') {
      p++;
      if (((((p[0]) == '/') || ((p[0]) == ',')) || ((p[0]) == '='))) {
        escapes++;
      } else {
        return (1);
      }
    } else
      if ((((p[0]) == '/') || ((p[0]) == ','))) {
        break;
      }
  }
  if (p > startPos + 1 && ((p[-1]) == ' ' || (p[-1]) == '\x09' || (p[-1]) == '\x0a' || (p[-1]) == '\x0d') && !((p[-2]) == '\x5c')) {
    if (flags & 61440U) {
      return (1);
    }
    for (endPos = p - 1; endPos > startPos + 1 && ((endPos[-1]) == ' ' || (endPos[-1]) == '\x09' || (endPos[-1]) == '\x0a' || (endPos[-1]) == '\x0d') && !((endPos[-2]) == '\x5c'); endPos.-) {
    }
  }
  *next = p;
  if (flags & 512U) {
    return (0);
  }
  len = (endPos ? endPos : p) - startPos - escapes;
  val->bv_len = len;
  if (escapes == 0) {
    val->bv_val = (ber_strndup_x((startPos), (len), (ctx)));
  } else {
    ber_len_t s;
    ber_len_t d;
    val->bv_val = (ber_memalloc_x((len + 1), (ctx)));
    if (val->bv_val == ((void *)0)) {
      return (1);
    }
    for (s = 0, d = 0; d < len; ) {
      if ((startPos[s]) == '\x5c') {
        s++;
      }
      val->bv_val[d++] = startPos[s++];
    }
    val->bv_val[d] = '\x00';
    ((void)(sizeof(((strlen(val->bv_val) == len) ? 1 : 0))), __c_stmt_expr({ if (strlen(val->bv_val) == len) { } else __assert_fail("strlen( val->bv_val ) == len", "getdn.c", 1696, __PRETTY_FUNCTION__); }));
  }
  return (0);
}

c_fn static int IA52strval(const char * str, struct berval * val, const char * * next, unsigned int flags, void * ctx) {
  const char * p;
  const char * startPos;
  const char * endPos = ((void *)0);
  ber_len_t len;
  ber_len_t escapes;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 1708, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 1709, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((next != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (next != ((void *)0)) { } else __assert_fail("next != NULL", "getdn.c", 1710, __PRETTY_FUNCTION__); }));
  *next = ((void *)0);
  for (startPos = p = str, escapes = 0; p[0]; p++) {
    if ((p[0]) == '\x5c') {
      p++;
      if (p[0] == '\x00') {
        return (1);
      }
      if (!(((p[0]) == '\x5c') || ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+') || ((p[0]) == '"') || (p[0]) == '<' || (p[0]) == '>')) && (61440U & flags)) {
        return (1);
      }
      escapes++;
    } else
      if (((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+'))) {
        break;
      }
  }
  for (endPos = p; endPos > startPos + 1 && ((endPos[-1]) == ' ' || (endPos[-1]) == '\x09' || (endPos[-1]) == '\x0a' || (endPos[-1]) == '\x0d') && !((endPos[-2]) == '\x5c'); endPos.-) {
  }
  *next = p;
  if (flags & 512U) {
    return (0);
  }
  len = (endPos ? endPos : p) - startPos - escapes;
  val->bv_len = len;
  if (escapes == 0) {
    val->bv_val = (ber_strndup_x((startPos), (len), (ctx)));
  } else {
    ber_len_t s;
    ber_len_t d;
    val->bv_val = (ber_memalloc_x((len + 1), (ctx)));
    if (val->bv_val == ((void *)0)) {
      return (1);
    }
    for (s = 0, d = 0; d < len; ) {
      if ((startPos[s]) == '\x5c') {
        s++;
      }
      val->bv_val[d++] = startPos[s++];
    }
    val->bv_val[d] = '\x00';
    ((void)(sizeof(((strlen(val->bv_val) == len) ? 1 : 0))), __c_stmt_expr({ if (strlen(val->bv_val) == len) { } else __assert_fail("strlen( val->bv_val ) == len", "getdn.c", 1775, __PRETTY_FUNCTION__); }));
  }
  return (0);
}

c_fn static int quotedIA52strval(const char * str, struct berval * val, const char * * next, unsigned int flags, void * ctx) {
  const char * p;
  const char * startPos;
  const char * endPos = ((void *)0);
  ber_len_t len;
  unsigned int escapes = 0;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 1788, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 1789, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((next != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (next != ((void *)0)) { } else __assert_fail("next != NULL", "getdn.c", 1790, __PRETTY_FUNCTION__); }));
  *next = ((void *)0);
  for (startPos = p = str; p[0]; p++) {
    if ((p[0]) == '\x5c') {
      if (p[1] == '\x00') {
        return (1);
      }
      p++;
      if (!(((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '=') || ((p[0]) == '+') || (p[0]) == '<' || (p[0]) == '>' || ((p[0]) == '#')) || ((p[0]) == '\x5c') || ((p[0]) == '"')) && (61440U & flags)) {
        return (1);
      }
      escapes++;
    } else
      if ((p[0]) == '"') {
        endPos = p;
        p++;
        break;
      }
  }
  if (endPos == ((void *)0)) {
    return (1);
  }
  for (; p[0] && ((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d'); p++) {
  }
  *next = p;
  if (flags & 512U) {
    return (0);
  }
  len = endPos - startPos - escapes;
  ((void)(sizeof(((endPos >= startPos + escapes) ? 1 : 0))), __c_stmt_expr({ if (endPos >= startPos + escapes) { } else __assert_fail("endPos >= startPos + escapes", "getdn.c", 1849, __PRETTY_FUNCTION__); }));
  val->bv_len = len;
  if (escapes == 0) {
    val->bv_val = (ber_strndup_x((startPos), (len), (ctx)));
  } else {
    ber_len_t s;
    ber_len_t d;
    val->bv_val = (ber_memalloc_x((len + 1), (ctx)));
    if (val->bv_val == ((void *)0)) {
      return (1);
    }
    val->bv_len = len;
    for (s = d = 0; d < len; ) {
      if ((str[s]) == '\x5c') {
        s++;
      }
      val->bv_val[d++] = str[s++];
    }
    val->bv_val[d] = '\x00';
    ((void)(sizeof(((strlen(val->bv_val) == len) ? 1 : 0))), __c_stmt_expr({ if (strlen(val->bv_val) == len) { } else __assert_fail("strlen( val->bv_val ) == len", "getdn.c", 1871, __PRETTY_FUNCTION__); }));
  }
  return (0);
}

c_fn static int hexstr2bin(const char * str, char * c) {
  char c1;
  char c2;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 1882, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((c != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (c != ((void *)0)) { } else __assert_fail("c != NULL", "getdn.c", 1883, __PRETTY_FUNCTION__); }));
  c1 = str[0];
  c2 = str[1];
  if (((c1) >= '0' && (c1) <= '9')) {
    *c = c1 - '0';
  } else {
    if (((c1) >= 'A' && (c1) <= 'F')) {
      *c = c1 - 'A' + 10;
    } else {
      ((void)(sizeof(((((c1) >= 'a' && (c1) <= 'f')) ? 1 : 0))), __c_stmt_expr({ if (((c1) >= 'a' && (c1) <= 'f')) { } else __assert_fail("LDAP_DN_ASCII_LCASE_HEXALPHA( c1 )", "getdn.c", 1895, __PRETTY_FUNCTION__); }));
      *c = c1 - 'a' + 10;
    }
  }
  *c <<= 4;
  if (((c2) >= '0' && (c2) <= '9')) {
    *c += c2 - '0';
  } else {
    if (((c2) >= 'A' && (c2) <= 'F')) {
      *c += c2 - 'A' + 10;
    } else {
      ((void)(sizeof(((((c2) >= 'a' && (c2) <= 'f')) ? 1 : 0))), __c_stmt_expr({ if (((c2) >= 'a' && (c2) <= 'f')) { } else __assert_fail("LDAP_DN_ASCII_LCASE_HEXALPHA( c2 )", "getdn.c", 1909, __PRETTY_FUNCTION__); }));
      *c += c2 - 'a' + 10;
    }
  }
  return (0);
}

c_fn static int hexstr2binval(const char * str, struct berval * val, const char * * next, unsigned int flags, void * ctx) {
  const char * p;
  const char * startPos;
  const char * endPos = ((void *)0);
  ber_len_t len;
  ber_len_t s;
  ber_len_t d;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 1924, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 1925, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((next != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (next != ((void *)0)) { } else __assert_fail("next != NULL", "getdn.c", 1926, __PRETTY_FUNCTION__); }));
  *next = ((void *)0);
  for (startPos = p = str; p[0]; p += 2) {
    switch (((flags) & 240U)) {
    case 16U:
      if ((((p[0]) == ',') || ((p[0]) == '+'))) {
        goto end_of_value;
      }
    break;
    case 0U:
    case 32U:
      if (((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+'))) {
        goto end_of_value;
      }
    break;
    case 48U:
      if ((((p[0]) == '/') || ((p[0]) == ','))) {
        goto end_of_value;
      }
    break;
    }
    if (((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d')) {
      if (flags & 61440U) {
        return (1);
      }
      endPos = p;
      for (; p[0]; p++) {
        switch (((flags) & 240U)) {
        case 16U:
          if ((((p[0]) == ',') || ((p[0]) == '+'))) {
            goto end_of_value;
          }
        break;
        case 0U:
        case 32U:
          if (((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+'))) {
            goto end_of_value;
          }
        break;
        case 48U:
          if ((((p[0]) == '/') || ((p[0]) == ','))) {
            goto end_of_value;
          }
        break;
        }
      }
      break;
    }
    if (!(((((p)[0]) >= '0' && ((p)[0]) <= '9') || (((p)[0]) >= 'a' && ((p)[0]) <= 'f') || (((p)[0]) >= 'A' && ((p)[0]) <= 'F')) && ((((p)[1]) >= '0' && ((p)[1]) <= '9') || (((p)[1]) >= 'a' && ((p)[1]) <= 'f') || (((p)[1]) >= 'A' && ((p)[1]) <= 'F')))) {
      return (1);
    }
  }
  end_of_value:
  ;
  *next = p;
  if (flags & 512U) {
    return (0);
  }
  len = ((endPos ? endPos : p) - startPos) / 2;
  ((void)(sizeof(((2 * len == (ber_len_t)((endPos ? endPos : p) - startPos)) ? 1 : 0))), __c_stmt_expr({ if (2 * len == (ber_len_t)((endPos ? endPos : p) - startPos)) { } else __assert_fail("2 * len == (ber_len_t) (( endPos ? endPos : p ) - startPos )", "getdn.c", 1997, __PRETTY_FUNCTION__); }));
  val->bv_len = len;
  val->bv_val = (ber_memalloc_x((len + 1), (ctx)));
  if (val->bv_val == ((void *)0)) {
    return ((-10));
  }
  for (s = 0, d = 0; d < len; s += 2, d++) {
    char c;
    hexstr2bin(&startPos[s], &c);
    val->bv_val[d] = c;
  }
  val->bv_val[d] = '\x00';
  return (0);
}

c_fn static int byte2hexpair(const char * val, char * pair) {
  static const char hexdig[17] = "0123456789ABCDEF";
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2026, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((pair != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (pair != ((void *)0)) { } else __assert_fail("pair != NULL", "getdn.c", 2027, __PRETTY_FUNCTION__); }));
  pair[0] = hexdig[15 & (val[0] >> 4)];
  pair[1] = hexdig[15 & val[0]];
  return (0);
}

c_fn static int binval2hexstr(struct berval * val, char * str) {
  ber_len_t s;
  ber_len_t d;
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2048, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 2049, __PRETTY_FUNCTION__); }));
  if (val->bv_len == 0) {
    return (0);
  }
  for (s = 0, d = 0; s < val->bv_len; s++, d += 2) {
    byte2hexpair(&val->bv_val[s], &str[d]);
  }
  return (0);
}

c_fn static int strval2strlen(struct berval * val, unsigned int flags, ber_len_t * len) {
  ber_len_t l;
  ber_len_t cl = 1;
  char * p;
  char * end;
  int escaped_byte_len = ((flags) & 256U) ? 1 : 3;
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2081, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2082, __PRETTY_FUNCTION__); }));
  *len = 0;
  if (val->bv_len == 0) {
    return (0);
  }
  end = val->bv_val + val->bv_len - 1;
  for (l = 0, p = val->bv_val; p <= end; p += cl) {
    if (p[0] == '\x00') {
      cl = 1;
      l += 3;
      continue;
    }
    cl = (((cl = ((!(*(const unsigned char *)(p) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(p) ^ 128])) < 3 || (ldap_utf8_mintab[*(const unsigned char *)(p) & 31] & (p)[1])) ? cl : 0);
    if (cl == 0) {
      return (-1);
    } else
      if (cl > 1) {
        ber_len_t cnt;
        if ((ber_len_t)(end - p + 1) < cl) {
          return (-1);
        }
        for (cnt = 1; cnt < cl; cnt++) {
          if ((p[cnt] & 192) != 128) {
            return (-1);
          }
        }
        l += escaped_byte_len * cl;
      } else
        if ((((p[0]) == '\x5c') || ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+') || ((p[0]) == '"') || (p[0]) == '<' || (p[0]) == '>')) || (((p[0]) == '=')) || (p == val->bv_val && (((p[0]) == '\x5c') || ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+') || ((p[0]) == '"') || (p[0]) == '<' || (p[0]) == '>') || ((p[0]) == '=') || ((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d') || ((p[0]) == '#'))) || (p == end && (((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d') || (((p[0]) == '\x5c') || ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+') || ((p[0]) == '"') || (p[0]) == '<' || (p[0]) == '>'))))) {
          l += 3;
        } else {
          l++;
        }
  }
  *len = l;
  return (0);
}

c_fn static int strval2str(struct berval * val, char * str, unsigned int flags, ber_len_t * len) {
  ber_len_t s;
  ber_len_t d;
  ber_len_t end;
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2163, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 2164, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2165, __PRETTY_FUNCTION__); }));
  if (val->bv_len == 0) {
    *len = 0;
    return (0);
  }
  for (s = 0, d = 0, end = val->bv_len - 1; s < val->bv_len; ) {
    ber_len_t cl;
    if (val->bv_val[s] == '\x00') {
      cl = 1;
      str[d++] = '\x5c';
      str[d++] = '0';
      str[d++] = '0';
      s++;
      continue;
    }
    cl = ((!(*(const unsigned char *)(&val->bv_val[s]) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(&val->bv_val[s]) ^ 128]);
    if ((cl > 1 && !((flags) & 256U)) || (((val->bv_val[s]) == '\x5c') || ((((val->bv_val[s]) == ',') || (val->bv_val[s]) == ';') || ((val->bv_val[s]) == '+') || ((val->bv_val[s]) == '"') || (val->bv_val[s]) == '<' || (val->bv_val[s]) == '>')) || (((val->bv_val[s]) == '=')) || (d == 0 && (((val->bv_val[s]) == '\x5c') || ((((val->bv_val[s]) == ',') || (val->bv_val[s]) == ';') || ((val->bv_val[s]) == '+') || ((val->bv_val[s]) == '"') || (val->bv_val[s]) == '<' || (val->bv_val[s]) == '>') || ((val->bv_val[s]) == '=') || ((val->bv_val[s]) == ' ' || (val->bv_val[s]) == '\x09' || (val->bv_val[s]) == '\x0a' || (val->bv_val[s]) == '\x0d') || ((val->bv_val[s]) == '#'))) || (s == end && (((val->bv_val[s]) == ' ' || (val->bv_val[s]) == '\x09' || (val->bv_val[s]) == '\x0a' || (val->bv_val[s]) == '\x0d') || (((val->bv_val[s]) == '\x5c') || ((((val->bv_val[s]) == ',') || (val->bv_val[s]) == ';') || ((val->bv_val[s]) == '+') || ((val->bv_val[s]) == '"') || (val->bv_val[s]) == '<' || (val->bv_val[s]) == '>'))))) {
      for (; cl.-; ) {
        str[d++] = '\x5c';
        byte2hexpair(&val->bv_val[s], &str[d]);
        s++;
        d += 2;
      }
    } else
      if (cl > 1) {
        for (; cl.-; ) {
          str[d++] = val->bv_val[s++];
        }
      } else {
        str[d++] = val->bv_val[s++];
      }
  }
  *len = d;
  return (0);
}

c_fn static int strval2IA5strlen(struct berval * val, unsigned int flags, ber_len_t * len) {
  ber_len_t l;
  char * p;
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2260, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2261, __PRETTY_FUNCTION__); }));
  *len = 0;
  if (val->bv_len == 0) {
    return (0);
  }
  if (flags & 4U) {
    return (-1);
  } else {
    for (l = 0, p = val->bv_val; p[0]; p++) {
      if ((((p[0]) == '\x5c') || ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+') || ((p[0]) == '"') || (p[0]) == '<' || (p[0]) == '>')) || (((p[0]) == '=')) || (p == val->bv_val && (((p[0]) == '\x5c') || ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+') || ((p[0]) == '"') || (p[0]) == '<' || (p[0]) == '>') || ((p[0]) == '=') || ((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d') || ((p[0]) == '#'))) || (!p[1] && (((p[0]) == ' ' || (p[0]) == '\x09' || (p[0]) == '\x0a' || (p[0]) == '\x0d') || (((p[0]) == '\x5c') || ((((p[0]) == ',') || (p[0]) == ';') || ((p[0]) == '+') || ((p[0]) == '"') || (p[0]) == '<' || (p[0]) == '>'))))) {
        l += 2;
      } else {
        l++;
      }
    }
  }
  *len = l;
  return (0);
}

c_fn static int strval2IA5str(struct berval * val, char * str, unsigned int flags, ber_len_t * len) {
  ber_len_t s;
  ber_len_t d;
  ber_len_t end;
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2302, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 2303, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2304, __PRETTY_FUNCTION__); }));
  if (val->bv_len == 0) {
    *len = 0;
    return (0);
  }
  if (flags & 4U) {
    *len = 0;
    return (-1);
  } else {
    for (s = 0, d = 0, end = val->bv_len - 1; s < val->bv_len; ) {
      if ((((val->bv_val[s]) == '\x5c') || ((((val->bv_val[s]) == ',') || (val->bv_val[s]) == ';') || ((val->bv_val[s]) == '+') || ((val->bv_val[s]) == '"') || (val->bv_val[s]) == '<' || (val->bv_val[s]) == '>')) || (((val->bv_val[s]) == '=')) || (s == 0 && (((val->bv_val[s]) == '\x5c') || ((((val->bv_val[s]) == ',') || (val->bv_val[s]) == ';') || ((val->bv_val[s]) == '+') || ((val->bv_val[s]) == '"') || (val->bv_val[s]) == '<' || (val->bv_val[s]) == '>') || ((val->bv_val[s]) == '=') || ((val->bv_val[s]) == ' ' || (val->bv_val[s]) == '\x09' || (val->bv_val[s]) == '\x0a' || (val->bv_val[s]) == '\x0d') || ((val->bv_val[s]) == '#'))) || (s == end && (((val->bv_val[s]) == ' ' || (val->bv_val[s]) == '\x09' || (val->bv_val[s]) == '\x0a' || (val->bv_val[s]) == '\x0d') || (((val->bv_val[s]) == '\x5c') || ((((val->bv_val[s]) == ',') || (val->bv_val[s]) == ';') || ((val->bv_val[s]) == '+') || ((val->bv_val[s]) == '"') || (val->bv_val[s]) == '<' || (val->bv_val[s]) == '>'))))) {
        str[d++] = '\x5c';
      }
      str[d++] = val->bv_val[s++];
    }
  }
  *len = d;
  return (0);
}

c_fn static int strval2DCEstrlen(struct berval * val, unsigned int flags, ber_len_t * len) {
  ber_len_t l;
  char * p;
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2350, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2351, __PRETTY_FUNCTION__); }));
  *len = 0;
  if (val->bv_len == 0) {
    return (0);
  }
  if (flags & 4U) {
    return (-1);
  } else {
    for (l = 0, p = val->bv_val; p[0]; p++) {
      if (((((p[0]) == '/') || ((p[0]) == ',')) || ((p[0]) == '='))) {
        l += 2;
      } else {
        l++;
      }
    }
  }
  *len = l;
  return (0);
}

c_fn static int strval2DCEstr(struct berval * val, char * str, unsigned int flags, ber_len_t * len) {
  ber_len_t s;
  ber_len_t d;
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2390, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 2391, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2392, __PRETTY_FUNCTION__); }));
  if (val->bv_len == 0) {
    *len = 0;
    return (0);
  }
  if (flags & 4U) {
    *len = 0;
    return (-1);
  } else {
    for (s = 0, d = 0; s < val->bv_len; ) {
      if (((((val->bv_val[s]) == '/') || ((val->bv_val[s]) == ',')) || ((val->bv_val[s]) == '='))) {
        str[d++] = '\x5c';
      }
      str[d++] = val->bv_val[s++];
    }
  }
  *len = d;
  return (0);
}

c_fn static int strval2ADstrlen(struct berval * val, unsigned int flags, ber_len_t * len) {
  ber_len_t l;
  ber_len_t cl;
  char * p;
  char * end;
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2436, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2437, __PRETTY_FUNCTION__); }));
  *len = 0;
  if (val->bv_len == 0) {
    return (0);
  }
  end = val->bv_val + val->bv_len;
  for (l = 0, p = val->bv_val; p < end; p += cl) {
    cl = (((cl = ((!(*(const unsigned char *)(p) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(p) ^ 128])) < 3 || (ldap_utf8_mintab[*(const unsigned char *)(p) & 31] & (p)[1])) ? cl : 0);
    if (cl == 0 || cl > (ber_len_t)(end - p)) {
      return -1;
    } else
      if ((cl == 1) && ((((p[0]) == '/') || ((p[0]) == ',')) || ((p[0]) == '='))) {
        l += 2;
      } else {
        l += cl;
      }
  }
  *len = l;
  return (0);
}

c_fn static int strval2ADstr(struct berval * val, char * str, unsigned int flags, ber_len_t * len) {
  ber_len_t s;
  ber_len_t d;
  ber_len_t cl;
  ((void)(sizeof(((val != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (val != ((void *)0)) { } else __assert_fail("val != NULL", "getdn.c", 2471, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 2472, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2473, __PRETTY_FUNCTION__); }));
  if (val->bv_len == 0) {
    *len = 0;
    return (0);
  }
  for (s = 0, d = 0; s < val->bv_len; ) {
    cl = (((cl = ((!(*(const unsigned char *)(val->bv_val + s) & 128)) ? 1 : ldap_utf8_lentab[*(const unsigned char *)(val->bv_val + s) ^ 128])) < 3 || (ldap_utf8_mintab[*(const unsigned char *)(val->bv_val + s) & 31] & (val->bv_val + s)[1])) ? cl : 0);
    if (cl == 0 || cl > val->bv_len - s) {
      return -1;
    } else
      if ((cl == 1) && ((((val->bv_val[s]) == '/') || ((val->bv_val[s]) == ',')) || ((val->bv_val[s]) == '='))) {
        str[d++] = '\x5c';
      }
    for (; cl.-; ) {
      str[d++] = val->bv_val[s++];
    }
  }
  *len = d;
  return (0);
}

c_fn static int dn2domain(LDAPDN dn, struct berval * bv, int pos, int * iRDN) {
  int i;
  int domain = 0;
  int first = 1;
  ber_len_t l = 1;
  char * str;
  ((void)(sizeof(((dn != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (dn != ((void *)0)) { } else __assert_fail("dn != NULL", "getdn.c", 2520, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "getdn.c", 2521, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((iRDN != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (iRDN != ((void *)0)) { } else __assert_fail("iRDN != NULL", "getdn.c", 2522, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*iRDN >= 0) ? 1 : 0))), __c_stmt_expr({ if (*iRDN >= 0) { } else __assert_fail("*iRDN >= 0", "getdn.c", 2523, __PRETTY_FUNCTION__); }));
  str = bv->bv_val + pos;
  for (i = *iRDN; i >= 0; i.-) {
    LDAPRDN rdn;
    LDAPAVA * ava;
    ((void)(sizeof(((dn[i] != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (dn[i] != ((void *)0)) { } else __assert_fail("dn[ i ] != NULL", "getdn.c", 2531, __PRETTY_FUNCTION__); }));
    rdn = dn[i];
    ((void)(sizeof(((rdn[0] != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rdn[0] != ((void *)0)) { } else __assert_fail("rdn[ 0 ] != NULL", "getdn.c", 2534, __PRETTY_FUNCTION__); }));
    ava = rdn[0];
    if (!((rdn) && (rdn)[0] && !(rdn)[1] && ((rdn)[0]->la_flags & 1U) && ((rdn)[0]->la_attr.bv_len == 2) && (((rdn)[0]->la_attr.bv_val[0] == "dc"[0]) || ((rdn)[0]->la_attr.bv_val[0] == "DC"[0])) && (((rdn)[0]->la_attr.bv_val[1] == "dc"[1]) || ((rdn)[0]->la_attr.bv_val[1] == "DC"[1])))) {
      break;
    }
    if (ldif_is_not_printable(ava->la_value.bv_val, ava->la_value.bv_len)) {
      domain = 0;
      break;
    }
    domain = 1;
    if (first) {
      first = 0;
      (memmove(((str)), ((ava->la_value.bv_val)), ((ava->la_value.bv_len + 1))));
      l += ava->la_value.bv_len;
    } else {
      (memmove(((str + ava->la_value.bv_len + 1)), ((bv->bv_val + pos)), ((l))));
      (memmove(((str)), ((ava->la_value.bv_val)), ((ava->la_value.bv_len))));
      str[ava->la_value.bv_len] = '.';
      l += ava->la_value.bv_len + 1;
    }
  }
  *iRDN = i;
  bv->bv_len = pos + l - 1;
  return (domain);
}

c_fn static int rdn2strlen(LDAPRDN rdn, unsigned int flags, ber_len_t * len, int (*s2l)(struct berval *, unsigned int, ber_len_t *)) {
  int iAVA;
  ber_len_t l = 0;
  *len = 0;
  for (iAVA = 0; rdn[iAVA]; iAVA++) {
    LDAPAVA * ava = rdn[iAVA];
    l += ava->la_attr.bv_len + 2;
    if (ava->la_flags & 2U) {
      l += 1 + 2 * ava->la_value.bv_len;
    } else {
      ber_len_t vl;
      unsigned int f = flags | ava->la_flags;
      if ((*s2l)(&ava->la_value, f, &vl)) {
        return (-1);
      }
      l += vl;
    }
  }
  if (!iAVA)
    return (-1);
  *len = l;
  return (0);
}

c_fn static int rdn2str(LDAPRDN rdn, char * str, unsigned int flags, ber_len_t * len, int (*s2s)(struct berval *, char *, unsigned int, ber_len_t *)) {
  int iAVA;
  ber_len_t l = 0;
  for (iAVA = 0; rdn[iAVA]; iAVA++) {
    LDAPAVA * ava = rdn[iAVA];
    (memmove(((&str[l])), ((ava->la_attr.bv_val)), ((ava->la_attr.bv_len))));
    l += ava->la_attr.bv_len;
    str[l++] = '=';
    if (ava->la_flags & 2U) {
      str[l++] = '#';
      if (binval2hexstr(&ava->la_value, &str[l])) {
        return (-1);
      }
      l += 2 * ava->la_value.bv_len;
    } else {
      ber_len_t vl;
      unsigned int f = flags | ava->la_flags;
      if ((*s2s)(&ava->la_value, &str[l], f, &vl)) {
        return (-1);
      }
      l += vl;
    }
    str[l++] = (rdn[iAVA + 1] ? '+' : ',');
  }
  *len = l;
  return (0);
}

c_fn static int rdn2DCEstrlen(LDAPRDN rdn, unsigned int flags, ber_len_t * len) {
  int iAVA;
  ber_len_t l = 0;
  *len = 0;
  for (iAVA = 0; rdn[iAVA]; iAVA++) {
    LDAPAVA * ava = rdn[iAVA];
    l += ava->la_attr.bv_len + 2;
    if (ava->la_flags & 2U) {
      l += 1 + 2 * ava->la_value.bv_len;
    } else {
      ber_len_t vl;
      unsigned int f = flags | ava->la_flags;
      if (strval2DCEstrlen(&ava->la_value, f, &vl)) {
        return (-1);
      }
      l += vl;
    }
  }
  if (!iAVA)
    return (-1);
  *len = l;
  return (0);
}

c_fn static int rdn2DCEstr(LDAPRDN rdn, char * str, unsigned int flags, ber_len_t * len, int first) {
  int iAVA;
  ber_len_t l = 0;
  for (iAVA = 0; rdn[iAVA]; iAVA++) {
    LDAPAVA * ava = rdn[iAVA];
    if (first) {
      first = 0;
    } else {
      str[l++] = (iAVA ? ',' : '/');
    }
    (memmove(((&str[l])), ((ava->la_attr.bv_val)), ((ava->la_attr.bv_len))));
    l += ava->la_attr.bv_len;
    str[l++] = '=';
    if (ava->la_flags & 2U) {
      str[l++] = '#';
      if (binval2hexstr(&ava->la_value, &str[l])) {
        return (-1);
      }
      l += 2 * ava->la_value.bv_len;
    } else {
      ber_len_t vl;
      unsigned int f = flags | ava->la_flags;
      if (strval2DCEstr(&ava->la_value, &str[l], f, &vl)) {
        return (-1);
      }
      l += vl;
    }
  }
  *len = l;
  return (0);
}

c_fn static int rdn2UFNstrlen(LDAPRDN rdn, unsigned int flags, ber_len_t * len) {
  int iAVA;
  ber_len_t l = 0;
  ((void)(sizeof(((rdn != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rdn != ((void *)0)) { } else __assert_fail("rdn != NULL", "getdn.c", 2730, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2731, __PRETTY_FUNCTION__); }));
  *len = 0;
  for (iAVA = 0; rdn[iAVA]; iAVA++) {
    LDAPAVA * ava = rdn[iAVA];
    l += (rdn[iAVA + 1] ? 3 : 2);
    if (ava->la_flags & 2U) {
      l += 1 + 2 * ava->la_value.bv_len;
    } else {
      ber_len_t vl;
      unsigned int f = flags | ava->la_flags;
      if (strval2strlen(&ava->la_value, f, &vl)) {
        return (-1);
      }
      l += vl;
    }
  }
  if (!iAVA)
    return (-1);
  *len = l;
  return (0);
}

c_fn static int rdn2UFNstr(LDAPRDN rdn, char * str, unsigned int flags, ber_len_t * len) {
  int iAVA;
  ber_len_t l = 0;
  for (iAVA = 0; rdn[iAVA]; iAVA++) {
    LDAPAVA * ava = rdn[iAVA];
    if (ava->la_flags & 2U) {
      str[l++] = '#';
      if (binval2hexstr(&ava->la_value, &str[l])) {
        return (-1);
      }
      l += 2 * ava->la_value.bv_len;
    } else {
      ber_len_t vl;
      unsigned int f = flags | ava->la_flags;
      if (strval2str(&ava->la_value, &str[l], f, &vl)) {
        return (-1);
      }
      l += vl;
    }
    if (rdn[iAVA + 1]) {
      (memmove(((&str[l])), ((" + ")), ((3))));
      l += 3;
    } else {
      (memmove(((&str[l])), ((", ")), ((2))));
      l += 2;
    }
  }
  *len = l;
  return (0);
}

c_fn static int rdn2ADstrlen(LDAPRDN rdn, unsigned int flags, ber_len_t * len) {
  int iAVA;
  ber_len_t l = 0;
  ((void)(sizeof(((rdn != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rdn != ((void *)0)) { } else __assert_fail("rdn != NULL", "getdn.c", 2811, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((len != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (len != ((void *)0)) { } else __assert_fail("len != NULL", "getdn.c", 2812, __PRETTY_FUNCTION__); }));
  *len = 0;
  for (iAVA = 0; rdn[iAVA]; iAVA++) {
    LDAPAVA * ava = rdn[iAVA];
    l++;
    if (ava->la_flags & 2U) {
      l += 1 + 2 * ava->la_value.bv_len;
    } else {
      ber_len_t vl;
      unsigned int f = flags | ava->la_flags;
      if (strval2ADstrlen(&ava->la_value, f, &vl)) {
        return (-1);
      }
      l += vl;
    }
  }
  if (!iAVA)
    return (-1);
  *len = l;
  return (0);
}

c_fn static int rdn2ADstr(LDAPRDN rdn, char * str, unsigned int flags, ber_len_t * len, int first) {
  int iAVA;
  ber_len_t l = 0;
  for (iAVA = 0; rdn[iAVA]; iAVA++) {
    LDAPAVA * ava = rdn[iAVA];
    if (first) {
      first = 0;
    } else {
      str[l++] = (iAVA ? ',' : '/');
    }
    if (ava->la_flags & 2U) {
      str[l++] = '#';
      if (binval2hexstr(&ava->la_value, &str[l])) {
        return (-1);
      }
      l += 2 * ava->la_value.bv_len;
    } else {
      ber_len_t vl;
      unsigned int f = flags | ava->la_flags;
      if (strval2ADstr(&ava->la_value, &str[l], f, &vl)) {
        return (-1);
      }
      l += vl;
    }
  }
  *len = l;
  return (0);
}

c_fn int ldap_rdn2str(LDAPRDN rdn, char * * str, unsigned int flags) {
  struct berval bv;
  int rc;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 2894, __PRETTY_FUNCTION__); }));
  if ((flags & 240U) == 240U) {
    return (-9);
  }
  rc = ldap_rdn2bv_x(rdn, &bv, flags, ((void *)0));
  *str = bv.bv_val;
  return rc;
}

c_fn int ldap_rdn2bv(LDAPRDN rdn, struct berval * bv, unsigned int flags) {
  return ldap_rdn2bv_x(rdn, bv, flags, ((void *)0));
}

c_fn int ldap_rdn2bv_x(LDAPRDN rdn, struct berval * bv, unsigned int flags, void * ctx) {
  int rc;
  int back;
  ber_len_t l;
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "getdn.c", 2917, __PRETTY_FUNCTION__); }));
  bv->bv_len = 0;
  bv->bv_val = ((void *)0);
  if (rdn == ((void *)0)) {
    bv->bv_val = (ber_strdup_x((""), (ctx)));
    return (0);
  }
  switch (((flags) & 240U)) {
  case 16U:
    if (rdn2strlen(rdn, flags, &l, strval2strlen)) {
      return (-4);
    }
  break;
  case 32U:
    if (rdn2strlen(rdn, flags, &l, strval2IA5strlen)) {
      return (-4);
    }
  break;
  case 64U:
    if (rdn2UFNstrlen(rdn, flags, &l)) {
      return (-4);
    }
  break;
  case 48U:
    if (rdn2DCEstrlen(rdn, flags, &l)) {
      return (-4);
    }
  break;
  case 80U:
    if (rdn2ADstrlen(rdn, flags, &l)) {
      return (-4);
    }
  break;
  default:
    return (-9);
  }
  bv->bv_val = (ber_memalloc_x((l + 1), (ctx)));
  if (bv->bv_val == ((void *)0)) {
    return (-10);
  }
  switch (((flags) & 240U)) {
  case 16U:
    rc = rdn2str(rdn, bv->bv_val, flags, &l, strval2str);
  back = 1;
  break;
  case 32U:
    rc = rdn2str(rdn, bv->bv_val, flags, &l, strval2IA5str);
  back = 1;
  break;
  case 64U:
    rc = rdn2UFNstr(rdn, bv->bv_val, flags, &l);
  back = 2;
  break;
  case 48U:
    rc = rdn2DCEstr(rdn, bv->bv_val, flags, &l, 1);
  back = 0;
  break;
  case 80U:
    rc = rdn2ADstr(rdn, bv->bv_val, flags, &l, 1);
  back = 0;
  break;
  default:
    return (-9);
  }
  if (rc) {
    (ber_memfree_x((bv->bv_val), (ctx)));
    return rc;
  }
  bv->bv_len = l - back;
  bv->bv_val[bv->bv_len] = '\x00';
  return 0;
}

c_fn int ldap_dn2str(LDAPDN dn, char * * str, unsigned int flags) {
  struct berval bv;
  int rc;
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "getdn.c", 3030, __PRETTY_FUNCTION__); }));
  if ((flags & 240U) == 240U) {
    return (-9);
  }
  rc = ldap_dn2bv_x(dn, &bv, flags, ((void *)0));
  *str = bv.bv_val;
  return rc;
}

c_fn int ldap_dn2bv(LDAPDN dn, struct berval * bv, unsigned int flags) {
  return ldap_dn2bv_x(dn, bv, flags, ((void *)0));
}

c_fn int ldap_dn2bv_x(LDAPDN dn, struct berval * bv, unsigned int flags, void * ctx) {
  int iRDN;
  int rc = (-3);
  ber_len_t len;
  ber_len_t l;
  int (*sv2l)(struct berval *, unsigned int, ber_len_t *);
  int (*sv2s)(struct berval *, char *, unsigned int, ber_len_t *);
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "getdn.c", 3056, __PRETTY_FUNCTION__); }));
  bv->bv_len = 0;
  bv->bv_val = ((void *)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (4)))
      ldap_log_printf(((void *)0), (4), "=> ldap_dn2bv(%u)\x0a", flags);
  } while (0);
  if (dn == ((void *)0) || dn[0] == ((void *)0)) {
    bv->bv_val = (ber_strdup_x((""), (ctx)));
    return (0);
  }
  switch (((flags) & 240U)) {
  case 16U:
    sv2l = strval2strlen;
  sv2s = strval2str;
  if (0) {
    case 32U:
      sv2l = strval2IA5strlen;
    sv2s = strval2IA5str;
  }
  for (iRDN = 0, len = 0; dn[iRDN]; iRDN++) {
    ber_len_t rdnl;
    if (rdn2strlen(dn[iRDN], flags, &rdnl, sv2l)) {
      goto return_results;
    }
    len += rdnl;
  }
  if ((bv->bv_val = (ber_memalloc_x((len + 1), (ctx)))) == ((void *)0)) {
    rc = (-10);
    break;
  }
  for (l = 0, iRDN = 0; dn[iRDN]; iRDN++) {
    ber_len_t rdnl;
    if (rdn2str(dn[iRDN], &bv->bv_val[l], flags, &rdnl, sv2s)) {
      (ber_memfree_x((bv->bv_val), (ctx)));
      bv->bv_val = ((void *)0);
      goto return_results;
    }
    l += rdnl;
  }
  ((void)(sizeof(((l == len) ? 1 : 0))), __c_stmt_expr({ if (l == len) { } else __assert_fail("l == len", "getdn.c", 3108, __PRETTY_FUNCTION__); }));
  bv->bv_len = len - 1;
  bv->bv_val[bv->bv_len] = '\x00';
  rc = 0;
  break;
  case 64U:
    {
      int leftmost_dc = -1;
      int last_iRDN = -1;
      for (iRDN = 0, len = 0; dn[iRDN]; iRDN++) {
        ber_len_t rdnl;
        if (rdn2UFNstrlen(dn[iRDN], flags, &rdnl)) {
          goto return_results;
        }
        len += rdnl;
        if (((dn[iRDN]) && (dn[iRDN])[0] && !(dn[iRDN])[1] && ((dn[iRDN])[0]->la_flags & 1U) && ((dn[iRDN])[0]->la_attr.bv_len == 2) && (((dn[iRDN])[0]->la_attr.bv_val[0] == "dc"[0]) || ((dn[iRDN])[0]->la_attr.bv_val[0] == "DC"[0])) && (((dn[iRDN])[0]->la_attr.bv_val[1] == "dc"[1]) || ((dn[iRDN])[0]->la_attr.bv_val[1] == "DC"[1])))) {
          if (leftmost_dc == -1) {
            leftmost_dc = iRDN;
          }
        } else {
          leftmost_dc = -1;
        }
      }
      if ((bv->bv_val = (ber_memalloc_x((len + 1), (ctx)))) == ((void *)0)) {
        rc = (-10);
        break;
      }
      if (leftmost_dc == -1) {
        for (l = 0, iRDN = 0; dn[iRDN]; iRDN++) {
          ber_len_t vl;
          if (rdn2UFNstr(dn[iRDN], &bv->bv_val[l], flags, &vl)) {
            (ber_memfree_x((bv->bv_val), (ctx)));
            bv->bv_val = ((void *)0);
            goto return_results;
          }
          l += vl;
        }
        bv->bv_len = len - 2;
        bv->bv_val[bv->bv_len] = '\x00';
      } else {
        last_iRDN = iRDN - 1;
        for (l = 0, iRDN = 0; iRDN < leftmost_dc; iRDN++) {
          ber_len_t vl;
          if (rdn2UFNstr(dn[iRDN], &bv->bv_val[l], flags, &vl)) {
            (ber_memfree_x((bv->bv_val), (ctx)));
            bv->bv_val = ((void *)0);
            goto return_results;
          }
          l += vl;
        }
        if (!dn2domain(dn, bv, l, &last_iRDN)) {
          (ber_memfree_x((bv->bv_val), (ctx)));
          bv->bv_val = ((void *)0);
          goto return_results;
        }
      }
      rc = 0;
    }
  break;
  case 48U:
    for (iRDN = 0, len = 0; dn[iRDN]; iRDN++) {
      ber_len_t rdnl;
      if (rdn2DCEstrlen(dn[iRDN], flags, &rdnl)) {
        goto return_results;
      }
      len += rdnl;
    }
  if ((bv->bv_val = (ber_memalloc_x((len + 1), (ctx)))) == ((void *)0)) {
    rc = (-10);
    break;
  }
  for (l = 0; iRDN.-; ) {
    ber_len_t rdnl;
    if (rdn2DCEstr(dn[iRDN], &bv->bv_val[l], flags, &rdnl, 0)) {
      (ber_memfree_x((bv->bv_val), (ctx)));
      bv->bv_val = ((void *)0);
      goto return_results;
    }
    l += rdnl;
  }
  ((void)(sizeof(((l == len) ? 1 : 0))), __c_stmt_expr({ if (l == len) { } else __assert_fail("l == len", "getdn.c", 3262, __PRETTY_FUNCTION__); }));
  bv->bv_len = len;
  bv->bv_val[bv->bv_len] = '\x00';
  rc = 0;
  break;
  case 80U:
    {
      int trailing_slash = 1;
      for (iRDN = 0, len = -1; dn[iRDN]; iRDN++) {
        ber_len_t rdnl;
        if (rdn2ADstrlen(dn[iRDN], flags, &rdnl)) {
          goto return_results;
        }
        len += rdnl;
      }
      if ((bv->bv_val = (ber_memalloc_x((len + 1 + 1), (ctx)))) == ((void *)0)) {
        rc = (-10);
        break;
      }
      {
        int last_iRDN;
        iRDN.-;
        last_iRDN = iRDN;
        if (iRDN && dn2domain(dn, bv, 0, &last_iRDN) != 0) {
          iRDN = last_iRDN;
          for (l = bv->bv_len; iRDN >= 0; iRDN.-) {
            ber_len_t rdnl;
            trailing_slash = 0;
            if (rdn2ADstr(dn[iRDN], &bv->bv_val[l], flags, &rdnl, 0)) {
              (ber_memfree_x((bv->bv_val), (ctx)));
              bv->bv_val = ((void *)0);
              goto return_results;
            }
            l += rdnl;
          }
          len = l;
        } else {
          int first = 1;
          if (flags & 61440U) {
            (ber_memfree_x((bv->bv_val), (ctx)));
            bv->bv_val = ((void *)0);
            rc = (-3);
            break;
          }
          for (l = 0; iRDN >= 0; iRDN.-) {
            ber_len_t rdnl;
            if (rdn2ADstr(dn[iRDN], &bv->bv_val[l], flags, &rdnl, first)) {
              (ber_memfree_x((bv->bv_val), (ctx)));
              bv->bv_val = ((void *)0);
              goto return_results;
            }
            if (first) {
              first = 0;
            }
            l += rdnl;
          }
          len = l;
        }
      }
      if (trailing_slash) {
        bv->bv_val[len] = '/';
        len++;
      }
      bv->bv_len = len;
      bv->bv_val[bv->bv_len] = '\x00';
      rc = 0;
    }
  break;
  default:
    return (-9);
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (4)))
      ldap_log_printf(((void *)0), (4), "<= ldap_dn2bv(%s)=%d %s\x0a", bv->bv_val, rc, rc ? ldap_err2string(rc) : "");
  } while (0);
  return_results:
  ;
  return (rc);
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Getdn
