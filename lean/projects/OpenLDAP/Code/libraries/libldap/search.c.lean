import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Search

open C99

c_tu_begin sourceTU "libraries/libldap/search.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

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

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern struct berval * ber_dupbv(struct berval * dst, struct berval * src);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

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

c_proto extern int ldap_pvt_thread_mutex_lock(ldap_pvt_thread_mutex_t * mutex);

c_proto extern int ldap_pvt_thread_mutex_unlock(ldap_pvt_thread_mutex_t * mutex);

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

c_proto extern int ldap_abandon(LDAP * ld, int msgid);

c_proto extern int ldap_result2error(LDAP * ld, LDAPMessage * r, int freeit);

c_proto extern int ldap_result(LDAP * ld, int msgid, int all, struct timeval * timeout, LDAPMessage * * result);

c_proto extern int ldap_bv2escaped_filter_value(struct berval * in, struct berval * out);

c_proto extern int ldap_search_ext(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPControl * * serverctrls, LDAPControl * * clientctrls, struct timeval * timeout, int sizelimit, int * msgidp);

c_proto extern int ldap_search_ext_s(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPControl * * serverctrls, LDAPControl * * clientctrls, struct timeval * timeout, int sizelimit, LDAPMessage * * res);

c_proto extern int ldap_search(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly);

c_proto extern int ldap_search_s(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPMessage * * res);

c_proto extern int ldap_search_st(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, struct timeval * timeout, LDAPMessage * * res);

c_proto extern int ldap_pvt_put_filter(BerElement * ber, const char * str);

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_proto extern ber_len_t ldap_bv2escaped_filter_value_len(struct berval * in);

c_proto extern int ldap_bv2escaped_filter_value_x(struct berval * in, struct berval * out, int inplace, void * ctx);

c_proto extern int ldap_pvt_search(struct ldap * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, struct ldapcontrol * * sctrls, struct ldapcontrol * * cctrls, struct timeval * timeout, int sizelimit, int deref, int * msgidp);

c_proto extern int ldap_pvt_search_s(struct ldap * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, struct ldapcontrol * * sctrls, struct ldapcontrol * * cctrls, struct timeval * timeout, int sizelimit, int deref, struct ldapmsg * * res);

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

c_proto extern int ldap_int_put_controls(LDAP * ld, LDAPControl *const * ctrls, BerElement * ber);

c_proto extern int ldap_int_client_controls(LDAP * ld, LDAPControl * * ctrlp);

c_proto extern ber_int_t ldap_send_initial_request(LDAP * ld, ber_tag_t msgtype, const char * dn, BerElement * ber, ber_int_t msgid);

c_proto extern BerElement * ldap_alloc_ber_with_options(LDAP * ld);

c_proto extern BerElement * ldap_build_search_req(LDAP * ld, const char * base, ber_int_t scope, const char * filter, char * * attrs, ber_int_t attrsonly, LDAPControl * * sctrls, LDAPControl * * cctrls, ber_int_t timelimit, ber_int_t sizelimit, ber_int_t deref, ber_int_t * msgidp);

c_fn int ldap_search_ext(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPControl * * sctrls, LDAPControl * * cctrls, struct timeval * timeout, int sizelimit, int * msgidp) {
  return ldap_pvt_search(ld, base, scope, filter, attrs, attrsonly, sctrls, cctrls, timeout, sizelimit, -1, msgidp);
}

c_fn int ldap_pvt_search(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPControl * * sctrls, LDAPControl * * cctrls, struct timeval * timeout, int sizelimit, int deref, int * msgidp) {
  int rc;
  BerElement * ber;
  int timelimit;
  ber_int_t id;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_search_ext\x0a");
  } while (0);
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "search.c", 95, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "search.c", 96, __PRETTY_FUNCTION__); }));
  rc = ldap_int_client_controls(ld, cctrls);
  if (rc != 0)
    return rc;
  if (timeout != ((void *)0)) {
    if (timeout->tv_sec == 0 && timeout->tv_usec == 0) {
      return (-9);
    }
    timelimit = timeout->tv_sec != 0 ? timeout->tv_sec : 1;
  } else {
    timelimit = -1;
  }
  ber = ldap_build_search_req(ld, base, scope, filter, attrs, attrsonly, sctrls, cctrls, timelimit, sizelimit, deref, &id);
  if (ber == ((void *)0)) {
    return ld->ld_errno;
  }
  *msgidp = ldap_send_initial_request(ld, ((ber_tag_t)99U), base, ber, id);
  if (*msgidp < 0)
    return ld->ld_errno;
  return 0;
}

c_fn int ldap_search_ext_s(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPControl * * sctrls, LDAPControl * * cctrls, struct timeval * timeout, int sizelimit, LDAPMessage * * res) {
  return ldap_pvt_search_s(ld, base, scope, filter, attrs, attrsonly, sctrls, cctrls, timeout, sizelimit, -1, res);
}

c_fn int ldap_pvt_search_s(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPControl * * sctrls, LDAPControl * * cctrls, struct timeval * timeout, int sizelimit, int deref, LDAPMessage * * res) {
  int rc;
  int msgid;
  *res = ((void *)0);
  rc = ldap_pvt_search(ld, base, scope, filter, attrs, attrsonly, sctrls, cctrls, timeout, sizelimit, deref, &msgid);
  if (rc != 0) {
    return (rc);
  }
  rc = ldap_result(ld, msgid, 1, timeout, res);
  if (rc <= 0) {
    if (ld->ld_errno == (-5)) {
      (void)ldap_abandon(ld, msgid);
      ld->ld_errno = (-5);
    }
    return (ld->ld_errno);
  }
  if (rc == ((ber_tag_t)115U) || rc == ((ber_tag_t)121U)) {
    return (ld->ld_errno);
  }
  return (ldap_result2error(ld, *res, 0));
}

c_fn int ldap_search(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly) {
  BerElement * ber;
  ber_int_t id;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_search\x0a");
  } while (0);
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "search.c", 232, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "search.c", 233, __PRETTY_FUNCTION__); }));
  ber = ldap_build_search_req(ld, base, scope, filter, attrs, attrsonly, ((void *)0), ((void *)0), -1, -1, -1, &id);
  if (ber == ((void *)0)) {
    return (-1);
  }
  return (ldap_send_initial_request(ld, ((ber_tag_t)99U), base, ber, id));
}

c_fn BerElement * ldap_build_search_req(LDAP * ld, const char * base, ber_int_t scope, const char * filter, char * * attrs, ber_int_t attrsonly, LDAPControl * * sctrls, LDAPControl * * cctrls, ber_int_t timelimit, ber_int_t sizelimit, ber_int_t deref, ber_int_t * idp) {
  BerElement * ber;
  int err;
  if ((ber = ldap_alloc_ber_with_options(ld)) == ((void *)0)) {
    return (((void *)0));
  }
  if (base == ((void *)0)) {
    base = ld->ldc->ldc_options.ldo_defbase;
    if (base == ((void *)0)) {
      base = "";
    }
  }
  do {
    ldap_pvt_thread_mutex_lock(&(ld)->ldc->ldc_msgid_mutex);
    (*idp) = ++(ld)->ldc->ldc_msgid;
    ldap_pvt_thread_mutex_unlock(&(ld)->ldc->ldc_msgid_mutex);
  } while (0);
  {
    err = ber_printf(ber, "{it{seeiib", *idp, ((ber_tag_t)99U), base, (ber_int_t)scope, (deref < 0) ? ld->ldc->ldc_options.ldo_deref : deref, (sizelimit < 0) ? ld->ldc->ldc_options.ldo_sizelimit : sizelimit, (timelimit < 0) ? ld->ldc->ldc_options.ldo_timelimit : timelimit, attrsonly);
  }
  if (err == -1) {
    ld->ld_errno = (-3);
    ber_free(ber, 1);
    return (((void *)0));
  }
  if (filter == ((void *)0)) {
    filter = "(objectclass=*)";
  }
  err = ldap_pvt_put_filter(ber, filter);
  if (err == -1) {
    ld->ld_errno = (-7);
    ber_free(ber, 1);
    return (((void *)0));
  }
  if ((((&ldap_int_global_options))->ldo_debug) & 4) {
    char buf[8192];
    char * ptr = " *";
    if (attrs != ((void *)0)) {
      int i;
      int len;
      int rest = (sizeof((buf)));
      for (i = 0; attrs[i] != ((void *)0) && rest > 0; i++) {
        ptr = &buf[(sizeof((buf))) - rest];
        len = snprintf(ptr, rest, " %s", attrs[i]);
        rest -= (len >= 0 ? len : (int)(sizeof((buf))));
      }
      if (rest <= 0) {
        (memmove(((&buf[(sizeof((buf))) - ((sizeof(("...(truncated)"))) - 1) - 1])), (("...(truncated)")), ((((sizeof(("...(truncated)"))) - 1) + 1))));
      }
      ptr = buf;
    }
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (4)))
        ldap_log_printf(((void *)0), (4), "ldap_build_search_req ATTRS:%s\x0a", ptr);
    } while (0);
  }
  if (ber_printf(ber, "{v}N}", attrs) == -1) {
    ld->ld_errno = (-3);
    ber_free(ber, 1);
    return (((void *)0));
  }
  if (ldap_int_put_controls(ld, sctrls, ber) != 0) {
    ber_free(ber, 1);
    return (((void *)0));
  }
  if (ber_printf(ber, "N}") == -1) {
    ld->ld_errno = (-3);
    ber_free(ber, 1);
    return (((void *)0));
  }
  return (ber);
}

c_fn int ldap_search_st(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, struct timeval * timeout, LDAPMessage * * res) {
  int msgid;
  *res = ((void *)0);
  if ((msgid = ldap_search(ld, base, scope, filter, attrs, attrsonly)) == -1)
    return (ld->ld_errno);
  if (ldap_result(ld, msgid, 1, timeout, res) == -1 || !*res)
    return (ld->ld_errno);
  if (ld->ld_errno == (-5)) {
    (void)ldap_abandon(ld, msgid);
    ld->ld_errno = (-5);
    return (ld->ld_errno);
  }
  return (ldap_result2error(ld, *res, 0));
}

c_fn int ldap_search_s(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPMessage * * res) {
  int msgid;
  *res = ((void *)0);
  if ((msgid = ldap_search(ld, base, scope, filter, attrs, attrsonly)) == -1)
    return (ld->ld_errno);
  if (ldap_result(ld, msgid, 1, (struct timeval *)((void *)0), res) == -1 || !*res)
    return (ld->ld_errno);
  return (ldap_result2error(ld, *res, 0));
}

c_global static char escape[128] = {
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1
};

c_fn ber_len_t ldap_bv2escaped_filter_value_len(struct berval * in) {
  ber_len_t i;
  ber_len_t l;
  ((void)(sizeof(((in != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (in != ((void *)0)) { } else __assert_fail("in != NULL", "search.c", 476, __PRETTY_FUNCTION__); }));
  if (in->bv_len == 0) {
    return 0;
  }
  for (l = 0, i = 0; i < in->bv_len; l++, i++) {
    char c = in->bv_val[i];
    if (((c) & 128 || escape[(unsigned int)(c)])) {
      l += 2;
    }
  }
  return l;
}

c_fn int ldap_bv2escaped_filter_value(struct berval * in, struct berval * out) {
  return ldap_bv2escaped_filter_value_x(in, out, 0, ((void *)0));
}

c_fn int ldap_bv2escaped_filter_value_x(struct berval * in, struct berval * out, int inplace, void * ctx) {
  ber_len_t i;
  ber_len_t l;
  ((void)(sizeof(((in != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (in != ((void *)0)) { } else __assert_fail("in != NULL", "search.c", 503, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((out != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (out != ((void *)0)) { } else __assert_fail("out != NULL", "search.c", 504, __PRETTY_FUNCTION__); }));
  do {
    (out)->bv_len = 0;
    (out)->bv_val = ((void *)0);
  } while (0);
  if (in->bv_len == 0) {
    return 0;
  }
  l = ldap_bv2escaped_filter_value_len(in);
  if (l == in->bv_len) {
    if (inplace) {
      *out = *in;
    } else {
      ber_dupbv(out, in);
    }
    return 0;
  }
  out->bv_val = (ber_memalloc_x((l + 1), (ctx)));
  if (out->bv_val == ((void *)0)) {
    return -1;
  }
  for (i = 0; i < in->bv_len; i++) {
    char c = in->bv_val[i];
    if (((c) & 128 || escape[(unsigned int)(c)])) {
      ((void)(sizeof(((out->bv_len < l - 2) ? 1 : 0))), __c_stmt_expr({ if (out->bv_len < l - 2) { } else __assert_fail("out->bv_len < l - 2", "search.c", 530, __PRETTY_FUNCTION__); }));
      out->bv_val[out->bv_len++] = '\x5c';
      out->bv_val[out->bv_len++] = "0123456789ABCDEF"[15 & (c >> 4)];
      out->bv_val[out->bv_len++] = "0123456789ABCDEF"[15 & c];
    } else {
      ((void)(sizeof(((out->bv_len < l) ? 1 : 0))), __c_stmt_expr({ if (out->bv_len < l) { } else __assert_fail("out->bv_len < l", "search.c", 536, __PRETTY_FUNCTION__); }));
      out->bv_val[out->bv_len++] = c;
    }
  }
  out->bv_val[out->bv_len] = '\x00';
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Search
