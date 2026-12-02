import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Sasl

open C99

c_tu_begin sourceTU "libraries/libldap/sasl.c"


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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_proto extern ber_tag_t ber_peek_tag(BerElement * ber, ber_len_t * len);

c_proto extern ber_tag_t ber_scanf(BerElement * ber, const char * fmt, ...);

c_proto extern int ber_printf(BerElement * ber, const char * fmt, ...);

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern BerElement * ber_dup(BerElement * ber);

c_proto extern int ber_sockbuf_add_io(Sockbuf * sb, Sockbuf_IO * sbio, int layer, void * arg);

c_proto extern int ber_sockbuf_remove_io(Sockbuf * sb, Sockbuf_IO * sbio, int layer);

c_proto extern int ber_sockbuf_ctrl(Sockbuf * sb, int opt, void * arg);

c_global extern Sockbuf_IO ber_sockbuf_io_debug;

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern void ber_bvfree(struct berval * bv);

c_struct sockbuf_buf {
  ber_len_t buf_size;
  ber_len_t buf_ptr;
  ber_len_t buf_end;
  char * buf_base;
};

c_typedef struct sockbuf_buf Sockbuf_Buf;

c_proto extern int ber_pvt_log_printf(int errlvl, int loglvl, const char * fmt, ...);

c_proto extern ber_slen_t ber_pvt_sb_do_write(Sockbuf_IO_Desc * sbiod, Sockbuf_Buf * buf_out);

c_proto extern void ber_pvt_sb_buf_init(Sockbuf_Buf * buf);

c_proto extern void ber_pvt_sb_buf_destroy(Sockbuf_Buf * buf);

c_proto extern int ber_pvt_sb_grow_buffer(Sockbuf_Buf * buf, ber_len_t minsize);

c_proto extern ber_len_t ber_pvt_sb_copy_out(Sockbuf_Buf * sbb, char * buf, ber_len_t len);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_proto extern void ber_memvfree_x(void * * vector, void * ctx);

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

c_proto extern int ldap_sasl_bind(LDAP * ld, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * serverctrls, LDAPControl * * clientctrls, int * msgidp);

c_typedef_fn int LDAP_SASL_INTERACT_PROC(LDAP *, unsigned int, void *, void *);

c_proto extern int ldap_sasl_interactive_bind(LDAP * ld, const char * dn, const char * saslMechanism, LDAPControl * * serverControls, LDAPControl * * clientControls, unsigned int flags, LDAP_SASL_INTERACT_PROC * proc, void * defaults, LDAPMessage * result, const char * * rmech, int * msgid);

c_proto extern int ldap_sasl_interactive_bind_s(LDAP * ld, const char * dn, const char * saslMechanism, LDAPControl * * serverControls, LDAPControl * * clientControls, unsigned int flags, LDAP_SASL_INTERACT_PROC * proc, void * defaults);

c_proto extern int ldap_sasl_bind_s(LDAP * ld, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * serverctrls, LDAPControl * * clientctrls, struct berval * * servercredp);

c_proto extern int ldap_parse_sasl_bind_result(LDAP * ld, LDAPMessage * res, struct berval * * servercredp, int freeit);

c_proto extern int ldap_result2error(LDAP * ld, LDAPMessage * r, int freeit);

c_proto extern LDAPMessage * ldap_first_entry(LDAP * ld, LDAPMessage * chain);

c_proto extern char * * ldap_get_values(LDAP * ld, LDAPMessage * entry, const char * target);

c_proto extern int ldap_result(LDAP * ld, int msgid, int all, struct timeval * timeout, LDAPMessage * * result);

c_proto extern int ldap_msgfree(LDAPMessage * lm);

c_proto extern int ldap_search_s(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPMessage * * res);

c_proto extern char * ldap_charray2str(char * * array, const char * sep);

c_fwd struct sb_sasl_generic_data;

c_struct sb_sasl_generic_ops {
  void (*init)(struct sb_sasl_generic_data *, ber_len_t *, ber_len_t *, ber_len_t *);
  ber_int_t (*encode)(struct sb_sasl_generic_data *, unsigned char *, ber_len_t, Sockbuf_Buf *);
  ber_int_t (*decode)(struct sb_sasl_generic_data *, const Sockbuf_Buf *, Sockbuf_Buf *);
  void (*reset_buf)(struct sb_sasl_generic_data *, Sockbuf_Buf *);
  void (*fini)(struct sb_sasl_generic_data *);
};

c_struct sb_sasl_generic_install {
  const struct sb_sasl_generic_ops * ops;
  void * ops_private;
};

c_struct sb_sasl_generic_data {
  const struct sb_sasl_generic_ops * ops;
  void * ops_private;
  Sockbuf_IO_Desc * sbiod;
  ber_len_t min_send;
  ber_len_t max_send;
  ber_len_t max_recv;
  Sockbuf_Buf sec_buf_in;
  Sockbuf_Buf buf_in;
  Sockbuf_Buf buf_out;
  unsigned int flags;
};

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_proto extern int ldap_pvt_sasl_generic_install(Sockbuf * sb, struct sb_sasl_generic_install * install_arg);

c_proto extern void ldap_pvt_sasl_generic_remove(Sockbuf * sb);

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

c_proto extern int ldap_int_sasl_bind(LDAP * ld, const char * arg1, const char * arg2, LDAPControl * * arg3, LDAPControl * * arg4, unsigned int flags, LDAP_SASL_INTERACT_PROC * interact, void * defaults, LDAPMessage * result, const char * * rmech, int * msgid);

c_proto extern BerElement * ldap_build_bind_req(LDAP * ld, const char * dn, const char * mech, struct berval * cred, LDAPControl * * sctrls, LDAPControl * * cctrls, ber_int_t * msgidp);

c_fn BerElement * ldap_build_bind_req(LDAP * ld, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * sctrls, LDAPControl * * cctrls, ber_int_t * msgidp) {
  BerElement * ber;
  int rc;
  if (mechanism == ((char *)0)) {
    if (dn == ((void *)0) && cred != ((void *)0) && cred->bv_len) {
      dn = ld->ldc->ldc_options.ldo_defbinddn;
    }
  } else
    if (ld->ldc->ldc_options.ldo_version < 3) {
      ld->ld_errno = (-12);
      return (((void *)0));
    }
  if (dn == ((void *)0)) {
    dn = "";
  }
  if ((ber = ldap_alloc_ber_with_options(ld)) == ((void *)0)) {
    return (((void *)0));
  }
  do {
    ldap_pvt_thread_mutex_lock(&(ld)->ldc->ldc_msgid_mutex);
    (*msgidp) = ++(ld)->ldc->ldc_msgid;
    ldap_pvt_thread_mutex_unlock(&(ld)->ldc->ldc_msgid_mutex);
  } while (0);
  if (mechanism == ((char *)0)) {
    rc = ber_printf(ber, "{it{istON}", *msgidp, ((ber_tag_t)96U), ld->ldc->ldc_options.ldo_version, dn, ((ber_tag_t)128U), cred);
  } else
    if (cred == ((void *)0) || cred->bv_val == ((void *)0)) {
      rc = ber_printf(ber, "{it{ist{sN}N}", *msgidp, ((ber_tag_t)96U), ld->ldc->ldc_options.ldo_version, dn, ((ber_tag_t)163U), mechanism);
    } else {
      rc = ber_printf(ber, "{it{ist{sON}N}", *msgidp, ((ber_tag_t)96U), ld->ldc->ldc_options.ldo_version, dn, ((ber_tag_t)163U), mechanism, cred);
    }
  if (rc == -1) {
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

c_fn int ldap_sasl_bind(LDAP * ld, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * sctrls, LDAPControl * * cctrls, int * msgidp) {
  BerElement * ber;
  int rc;
  ber_int_t id;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_sasl_bind\x0a");
  } while (0);
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "sasl.c", 151, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "sasl.c", 152, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((msgidp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (msgidp != ((void *)0)) { } else __assert_fail("msgidp != NULL", "sasl.c", 153, __PRETTY_FUNCTION__); }));
  rc = ldap_int_client_controls(ld, cctrls);
  if (rc != 0)
    return rc;
  ber = ldap_build_bind_req(ld, dn, mechanism, cred, sctrls, cctrls, &id);
  if (!ber)
    return ld->ld_errno;
  *msgidp = ldap_send_initial_request(ld, ((ber_tag_t)96U), dn, ber, id);
  if (*msgidp < 0)
    return ld->ld_errno;
  return 0;
}

c_fn int ldap_sasl_bind_s(LDAP * ld, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * sctrls, LDAPControl * * cctrls, struct berval * * servercredp) {
  int rc;
  int msgid;
  LDAPMessage * result;
  struct berval * scredp = ((void *)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_sasl_bind_s\x0a");
  } while (0);
  if (servercredp != ((void *)0)) {
    if (ld->ldc->ldc_options.ldo_version < 3) {
      ld->ld_errno = (-12);
      return ld->ld_errno;
    }
    *servercredp = ((void *)0);
  }
  rc = ldap_sasl_bind(ld, dn, mechanism, cred, sctrls, cctrls, &msgid);
  if (rc != 0) {
    return (rc);
  }
  if (ldap_result(ld, msgid, 1, ((void *)0), &result) == -1 || !result) {
    return (ld->ld_errno);
  }
  scredp = ((void *)0);
  if (servercredp != ((void *)0)) {
    rc = ldap_parse_sasl_bind_result(ld, result, &scredp, 0);
  }
  if (rc != 0) {
    ldap_msgfree(result);
    return (rc);
  }
  rc = ldap_result2error(ld, result, 1);
  if (rc == 0 || rc == 14) {
    if (servercredp != ((void *)0)) {
      *servercredp = scredp;
      scredp = ((void *)0);
    }
  }
  if (scredp != ((void *)0)) {
    ber_bvfree(scredp);
  }
  return rc;
}

c_fn int ldap_parse_sasl_bind_result(LDAP * ld, LDAPMessage * res, struct berval * * servercredp, int freeit) {
  ber_int_t errcode;
  struct berval * scred;
  ber_tag_t tag;
  BerElement * ber;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_parse_sasl_bind_result\x0a");
  } while (0);
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "sasl.c", 271, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "sasl.c", 272, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((res != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (res != ((void *)0)) { } else __assert_fail("res != NULL", "sasl.c", 273, __PRETTY_FUNCTION__); }));
  if (servercredp != ((void *)0)) {
    if (ld->ldc->ldc_options.ldo_version < 2) {
      return (-12);
    }
    *servercredp = ((void *)0);
  }
  if (res->lm_msgtype != ((ber_tag_t)97U)) {
    ld->ld_errno = (-9);
    return ld->ld_errno;
  }
  scred = ((void *)0);
  if (ld->ld_error) {
    (ber_memfree_x((ld->ld_error), ((void *)0)));
    ld->ld_error = ((void *)0);
  }
  if (ld->ld_matched) {
    (ber_memfree_x((ld->ld_matched), ((void *)0)));
    ld->ld_matched = ((void *)0);
  }
  ber = ber_dup(res->lm_ber);
  if (ber == ((void *)0)) {
    ld->ld_errno = (-10);
    return ld->ld_errno;
  }
  if (ld->ldc->ldc_options.ldo_version < 2) {
    tag = ber_scanf(ber, "{iA}", &errcode, &ld->ld_error);
    if (tag == ((ber_tag_t)-1)) {
      ber_free(ber, 0);
      ld->ld_errno = (-4);
      return ld->ld_errno;
    }
  } else {
    ber_len_t len;
    tag = ber_scanf(ber, "{eAA", &errcode, &ld->ld_matched, &ld->ld_error);
    if (tag == ((ber_tag_t)-1)) {
      ber_free(ber, 0);
      ld->ld_errno = (-4);
      return ld->ld_errno;
    }
    tag = ber_peek_tag(ber, &len);
    if (tag == ((ber_tag_t)163U)) {
      if (ber_scanf(ber, "x") == ((ber_tag_t)-1)) {
        ber_free(ber, 0);
        ld->ld_errno = (-4);
        return ld->ld_errno;
      }
      tag = ber_peek_tag(ber, &len);
    }
    if (tag == ((ber_tag_t)135U)) {
      if (ber_scanf(ber, "O", &scred) == ((ber_tag_t)-1)) {
        ber_free(ber, 0);
        ld->ld_errno = (-4);
        return ld->ld_errno;
      }
    }
  }
  ber_free(ber, 0);
  if (servercredp != ((void *)0)) {
    *servercredp = scred;
  } else
    if (scred != ((void *)0)) {
      ber_bvfree(scred);
    }
  ld->ld_errno = errcode;
  if (freeit) {
    ldap_msgfree(res);
  }
  return (0);
}

c_fn int ldap_pvt_sasl_getmechs(LDAP * ld, char * * pmechlist) {
  LDAPMessage * res;
  LDAPMessage * e;
  char * attrs[2] = { "supportedSASLMechanisms", ((void *)0) };
  char * * values;
  char * mechlist;
  int rc;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_pvt_sasl_getmech\x0a");
  } while (0);
  rc = ldap_search_s(ld, "", ((ber_int_t)0), ((void *)0), attrs, 0, &res);
  if (rc != 0) {
    return ld->ld_errno;
  }
  e = ldap_first_entry(ld, res);
  if (e == ((void *)0)) {
    ldap_msgfree(res);
    if (ld->ld_errno == 0) {
      ld->ld_errno = 32;
    }
    return ld->ld_errno;
  }
  values = ldap_get_values(ld, e, "supportedSASLMechanisms");
  if (values == ((void *)0)) {
    ldap_msgfree(res);
    ld->ld_errno = 16;
    return ld->ld_errno;
  }
  mechlist = ldap_charray2str(values, " ");
  if (mechlist == ((void *)0)) {
    (ber_memvfree_x((void * *)(values), ((void *)0)));
    ldap_msgfree(res);
    ld->ld_errno = (-10);
    return ld->ld_errno;
  }
  (ber_memvfree_x((void * *)(values), ((void *)0)));
  ldap_msgfree(res);
  *pmechlist = mechlist;
  return 0;
}

c_fn int ldap_sasl_interactive_bind(LDAP * ld, const char * dn, const char * mechs, LDAPControl * * serverControls, LDAPControl * * clientControls, unsigned int flags, LDAP_SASL_INTERACT_PROC * interact, void * defaults, LDAPMessage * result, const char * * rmech, int * msgid) {
  char * smechs = ((void *)0);
  int rc;
  if (!result) {
    if (mechs == ((void *)0) || *mechs == '\x00') {
      rc = ldap_pvt_sasl_getmechs(ld, &smechs);
      if (rc != 0) {
        goto done;
      }
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_sasl_interactive_bind: server supports: %s\x0a", smechs);
      } while (0);
      mechs = smechs;
    } else {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_sasl_interactive_bind: user selected: %s\x0a", mechs);
      } while (0);
    }
  }
  rc = ldap_int_sasl_bind(ld, dn, mechs, serverControls, clientControls, flags, interact, defaults, result, rmech, msgid);
  done:
  if (smechs)
    (ber_memfree_x((smechs), ((void *)0)));
  return rc;
}

c_fn int ldap_sasl_interactive_bind_s(LDAP * ld, const char * dn, const char * mechs, LDAPControl * * serverControls, LDAPControl * * clientControls, unsigned int flags, LDAP_SASL_INTERACT_PROC * interact, void * defaults) {
  const char * rmech = ((void *)0);
  LDAPMessage * result = ((void *)0);
  int rc;
  int msgid;
  do {
    rc = ldap_sasl_interactive_bind(ld, dn, mechs, serverControls, clientControls, flags, interact, defaults, result, &rmech, &msgid);
    ldap_msgfree(result);
    if (rc != 14)
      break;
    if (ldap_result(ld, msgid, 1, ((void *)0), &result) == -1 || !result) {
      return (ld->ld_errno);
    }
  } while (rc == 14);
  return rc;
}

c_proto static int sb_sasl_generic_remove(Sockbuf_IO_Desc * sbiod);

c_fn static int sb_sasl_generic_setup(Sockbuf_IO_Desc * sbiod, void * arg) {
  struct sb_sasl_generic_data * p;
  struct sb_sasl_generic_install * i;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sasl.c", 563, __PRETTY_FUNCTION__); }));
  i = (struct sb_sasl_generic_install *)arg;
  p = ber_memalloc(((sizeof((*p)))));
  if (p == ((void *)0))
    return -1;
  p->ops = i->ops;
  p->ops_private = i->ops_private;
  p->sbiod = sbiod;
  p->flags = 0;
  ber_pvt_sb_buf_init(&p->sec_buf_in);
  ber_pvt_sb_buf_init(&p->buf_in);
  ber_pvt_sb_buf_init(&p->buf_out);
  sbiod->sbiod_pvt = p;
  p->ops->init(p, &p->min_send, &p->max_send, &p->max_recv);
  if (ber_pvt_sb_grow_buffer(&p->sec_buf_in, p->min_send) < 0) {
    sb_sasl_generic_remove(sbiod);
    ((void)((*__errno_location()) = (12)));
    return -1;
  }
  return 0;
}

c_fn static int sb_sasl_generic_remove(Sockbuf_IO_Desc * sbiod) {
  struct sb_sasl_generic_data * p;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sasl.c", 596, __PRETTY_FUNCTION__); }));
  p = (struct sb_sasl_generic_data *)sbiod->sbiod_pvt;
  p->ops->fini(p);
  ber_pvt_sb_buf_destroy(&p->sec_buf_in);
  ber_pvt_sb_buf_destroy(&p->buf_in);
  ber_pvt_sb_buf_destroy(&p->buf_out);
  ber_memfree((p));
  sbiod->sbiod_pvt = ((void *)0);
  return 0;
}

c_fn static ber_len_t sb_sasl_generic_pkt_length(struct sb_sasl_generic_data * p, const unsigned char * buf, int debuglevel) {
  ber_len_t size;
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "sasl.c", 618, __PRETTY_FUNCTION__); }));
  size = buf[0] << 24 | buf[1] << 16 | buf[2] << 8 | buf[3];
  if (size > p->max_recv) {
    ber_pvt_log_printf((-1), debuglevel, "sb_sasl_generic_pkt_length: received illegal packet length of %lu bytes\x0a", (unsigned long)size);
    size = 16;
  }
  return size + 4;
}

c_fn static void sb_sasl_generic_drop_packet(struct sb_sasl_generic_data * p, int debuglevel) {
  ber_slen_t len;
  len = p->sec_buf_in.buf_ptr - p->sec_buf_in.buf_end;
  if (len > 0)
    (memmove(((p->sec_buf_in.buf_base)), ((p->sec_buf_in.buf_base + p->sec_buf_in.buf_end)), ((len))));
  if (len >= 4) {
    p->sec_buf_in.buf_end = sb_sasl_generic_pkt_length(p, (unsigned char *)p->sec_buf_in.buf_base, debuglevel);
  } else {
    p->sec_buf_in.buf_end = 0;
  }
  p->sec_buf_in.buf_ptr = len;
}

c_fn static ber_slen_t sb_sasl_generic_read(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  struct sb_sasl_generic_data * p;
  ber_slen_t ret;
  ber_slen_t bufptr;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sasl.c", 666, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sasl.c", 667, __PRETTY_FUNCTION__); }));
  p = (struct sb_sasl_generic_data *)sbiod->sbiod_pvt;
  ret = ber_pvt_sb_copy_out(&p->buf_in, buf, len);
  bufptr = ret;
  len -= ret;
  if (len == 0)
    return bufptr;
  p->ops->reset_buf(p, &p->buf_in);
  while (p->sec_buf_in.buf_ptr < 4) {
    ret = ((sbiod)->sbiod_next->sbiod_io->sbi_read((sbiod)->sbiod_next, p->sec_buf_in.buf_base + p->sec_buf_in.buf_ptr, 4 - p->sec_buf_in.buf_ptr));
    if ((ret < 0) && ((*__errno_location()) == 4))
      continue;
    if (ret <= 0)
      return bufptr ? bufptr : ret;
    p->sec_buf_in.buf_ptr += ret;
  }
  ret = sb_sasl_generic_pkt_length(p, (unsigned char *)p->sec_buf_in.buf_base, sbiod->sbiod_sb->sb_opts.lbo_debug);
  if ((p->sec_buf_in.buf_size < (ber_len_t)ret) && ber_pvt_sb_grow_buffer(&p->sec_buf_in, ret) < 0) {
    ((void)((*__errno_location()) = (12)));
    return -1;
  }
  p->sec_buf_in.buf_end = ret;
  while (p->sec_buf_in.buf_ptr < p->sec_buf_in.buf_end) {
    ret = p->sec_buf_in.buf_end - p->sec_buf_in.buf_ptr;
    ret = ((sbiod)->sbiod_next->sbiod_io->sbi_read((sbiod)->sbiod_next, p->sec_buf_in.buf_base + p->sec_buf_in.buf_ptr, ret));
    if ((ret < 0) && ((*__errno_location()) == 4))
      continue;
    if (ret <= 0)
      return bufptr ? bufptr : ret;
    p->sec_buf_in.buf_ptr += ret;
  }
  ret = p->ops->decode(p, &p->sec_buf_in, &p->buf_in);
  sb_sasl_generic_drop_packet(p, sbiod->sbiod_sb->sb_opts.lbo_debug);
  if (ret != 0) {
    ber_pvt_log_printf((-1), sbiod->sbiod_sb->sb_opts.lbo_debug, "sb_sasl_generic_read: failed to decode packet\x0a");
    ((void)((*__errno_location()) = (5)));
    return -1;
  }
  bufptr += ber_pvt_sb_copy_out(&p->buf_in, (char *)buf + bufptr, len);
  return bufptr;
}

c_fn static ber_slen_t sb_sasl_generic_write(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  struct sb_sasl_generic_data * p;
  int ret;
  ber_len_t len2;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "sasl.c", 751, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "sasl.c", 752, __PRETTY_FUNCTION__); }));
  p = (struct sb_sasl_generic_data *)sbiod->sbiod_pvt;
  if (p->buf_out.buf_ptr != p->buf_out.buf_end) {
    ret = ber_pvt_sb_do_write(sbiod, &p->buf_out);
    if (ret < 0)
      return ret;
    if (p->buf_out.buf_ptr != p->buf_out.buf_end) {
      ((void)((*__errno_location()) = (11)));
      return -1;
    }
  }
  len2 = p->max_send - 100;
  len2 = len > len2 ? len2 : len;
  if (p->flags & 1) {
    p->flags ^= 1;
    return len2;
  }
  p->ops->reset_buf(p, &p->buf_out);
  ret = p->ops->encode(p, buf, len2, &p->buf_out);
  if (ret != 0) {
    ber_pvt_log_printf((-1), sbiod->sbiod_sb->sb_opts.lbo_debug, "sb_sasl_generic_write: failed to encode packet\x0a");
    ((void)((*__errno_location()) = (5)));
    return -1;
  }
  ret = ber_pvt_sb_do_write(sbiod, &p->buf_out);
  if (ret < 0) {
    int err = (*__errno_location());
    if (err == 11 || err == 11 || err == 4)
      p->flags |= 1;
    return ret;
  } else
    if (p->buf_out.buf_ptr != p->buf_out.buf_end) {
      p->flags |= 1;
      ((void)((*__errno_location()) = (11)));
      len2 = -1;
    }
  return len2;
}

c_fn static int sb_sasl_generic_ctrl(Sockbuf_IO_Desc * sbiod, int opt, void * arg) {
  struct sb_sasl_generic_data * p;
  p = (struct sb_sasl_generic_data *)sbiod->sbiod_pvt;
  if (opt == 8) {
    if (p->buf_in.buf_ptr != p->buf_in.buf_end)
      return 1;
  }
  return ((sbiod)->sbiod_next ? ((sbiod)->sbiod_next->sbiod_io->sbi_ctrl((sbiod)->sbiod_next, opt, arg)) : 0);
}

c_global Sockbuf_IO ldap_pvt_sockbuf_io_sasl_generic = { sb_sasl_generic_setup, sb_sasl_generic_remove, sb_sasl_generic_ctrl, sb_sasl_generic_read, sb_sasl_generic_write, ((void *)0) };

c_fn int ldap_pvt_sasl_generic_install(Sockbuf * sb, struct sb_sasl_generic_install * install_arg) {
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_pvt_sasl_generic_install\x0a");
  } while (0);
  if (!ber_sockbuf_ctrl(sb, 3, &ldap_pvt_sockbuf_io_sasl_generic)) {
    ber_sockbuf_add_io(sb, &ber_sockbuf_io_debug, 30, (void *)"sasl_generic_");
    ber_sockbuf_add_io(sb, &ldap_pvt_sockbuf_io_sasl_generic, 30, install_arg);
  }
  return 0;
}

c_fn void ldap_pvt_sasl_generic_remove(Sockbuf * sb) {
  ber_sockbuf_remove_io(sb, &ldap_pvt_sockbuf_io_sasl_generic, 30);
  ber_sockbuf_remove_io(sb, &ber_sockbuf_io_debug, 30);
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Sasl
