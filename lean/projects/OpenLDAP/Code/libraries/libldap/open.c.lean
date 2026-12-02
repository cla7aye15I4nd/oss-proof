import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Open

open C99

c_tu_begin sourceTU "libraries/libldap/open.c"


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

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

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

c_proto extern Sockbuf * ber_sockbuf_alloc(void);

c_proto extern int ber_sockbuf_add_io(Sockbuf * sb, Sockbuf_IO * sbio, int layer, void * arg);

c_proto extern int ber_sockbuf_ctrl(Sockbuf * sb, int opt, void * arg);

c_global extern Sockbuf_IO ber_sockbuf_io_tcp;

c_global extern Sockbuf_IO ber_sockbuf_io_fd;

c_global extern Sockbuf_IO ber_sockbuf_io_debug;

c_proto extern struct berval * ber_dupbv(struct berval * dst, struct berval * src);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx);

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

c_proto extern int ber_int_sb_close(Sockbuf * sb);

c_proto extern int ber_int_sb_destroy(Sockbuf * sb);

c_fwd struct tavlnode;

c_typedef struct tavlnode TAvlnode;

c_struct tavlnode {
  void * avl_data;
  struct tavlnode * avl_link[2];
  char avl_bits[2];
  signed char avl_bf;
};

c_typedef int (*AVL_CMP)(const void *, const void *);

c_typedef int (*AVL_DUP)(void *, void *);

c_proto extern int ldap_avl_dup_error(void * arg0, void * arg1);

c_proto extern int ldap_tavl_insert(TAvlnode * * arg0, void * arg1, AVL_CMP arg2, AVL_DUP arg3);

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_proto extern int ldap_pvt_thread_mutex_init(ldap_pvt_thread_mutex_t * mutex);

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

c_fwd struct ldap_conncb;

c_typedef_fn int ldap_conn_add_f(LDAP *, Sockbuf *, LDAPURLDesc *, struct sockaddr *, struct ldap_conncb *);

c_typedef_fn void ldap_conn_del_f(LDAP *, Sockbuf *, struct ldap_conncb *);

c_struct ldap_conncb {
  ldap_conn_add_f * lc_add;
  ldap_conn_del_f * lc_del;
  void * lc_arg;
};

c_typedef struct ldap_conncb ldap_conncb;

c_proto extern int ldap_set_option(LDAP * ld, int option, const void * invalue);

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

c_proto extern LDAP * ldap_init(const char * host, int port);

c_proto extern LDAP * ldap_open(const char * host, int port);

c_proto extern int ldap_create(LDAP * * ldp);

c_proto extern int ldap_initialize(LDAP * * ldp, const char * url);

c_proto extern LDAP * ldap_dup(LDAP * old);

c_proto extern int ldap_connect(LDAP * ld);

c_proto extern int ldap_unbind_ext(LDAP * ld, LDAPControl * * serverctrls, LDAPControl * * clientctrls);

c_proto extern int ldap_init_fd(ber_socket_t fd, int proto, const char * url, LDAP * * ldp);

c_proto extern int ldap_pvt_url_scheme2proto(const char * arg0);

c_proto extern int ldap_url_check_ext(struct ldap_url_desc * ludlist);

c_proto extern void ldap_free_urllist(struct ldap_url_desc * ludlist);

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_proto extern int ldap_open_internal_connection(struct ldap * * ldp, ber_socket_t * fdp);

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

c_typedef struct ldapreq LDAPRequest;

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

c_struct ldapreqinfo {
  ber_len_t ri_msgid;
  int ri_request;
  char * ri_url;
};

c_typedef struct ldapreqinfo LDAPreqinfo;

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

c_proto extern void ldap_int_initialize(struct ldapoptions * arg0, int * arg1);

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_proto extern int ldap_open_defconn(LDAP * ld);

c_proto extern int ldap_int_open_connection(LDAP * ld, LDAPConn * conn, LDAPURLDesc * srvlist, int async);

c_proto extern int ldap_int_check_async_open(LDAP * ld, ber_socket_t sd);

c_proto extern int ldap_connect_to_host(LDAP * ld, Sockbuf * sb, int proto, LDAPURLDesc * srv, int async);

c_proto extern int ldap_int_poll(LDAP * ld, ber_socket_t s, struct timeval * tvp, int wr);

c_proto extern void * ldap_new_select_info(void);

c_proto extern void ldap_free_select_info(void * sip);

c_proto extern void ldap_mark_select_read(LDAP * ld, Sockbuf * sb);

c_proto extern int ldap_connect_to_path(LDAP * ld, Sockbuf * sb, LDAPURLDesc * srv, int async);

c_proto extern LDAPConn * ldap_new_connection(LDAP * ld, LDAPURLDesc * * srvlist, int use_ldsb, int connect, LDAPreqinfo * bind, int m_req, int m_res, struct timeval * lend);

c_proto extern int ldap_req_cmp(const void * l, const void * r);

c_proto extern int ldap_ld_free(LDAP * ld, int close, LDAPControl * * sctrls, LDAPControl * * cctrls);

c_proto extern LDAPURLDesc * ldap_url_dup(LDAPURLDesc * ludp);

c_proto extern LDAPURLDesc * ldap_url_duplist(LDAPURLDesc * ludlist);

c_proto extern int ldap_int_tls_start(LDAP * ld, LDAPConn * conn, LDAPURLDesc * srv);

c_fn int ldap_open_defconn(LDAP * ld) {
  ld->ldc->ldc_defconn = ldap_new_connection(ld, &ld->ldc->ldc_options.ldo_defludp, 1, 1, ((void *)0), 0, 0, ((void *)0));
  if (ld->ldc->ldc_defconn == ((void *)0)) {
    if (!ld->ld_errno)
      ld->ld_errno = (-1);
    return -1;
  }
  ++ld->ldc->ldc_defconn->lconn_refcnt;
  return 0;
}

c_fn int ldap_connect(LDAP * ld) {
  ber_socket_t sd = (-1);
  int rc = 0;
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
  if (ber_sockbuf_ctrl(ld->ldc->ldc_sb, 1, &sd) == -1) {
    rc = ldap_open_defconn(ld);
  }
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
  return rc;
}

c_fn LDAP * ldap_open(const char * host, int port) {
  int rc;
  LDAP * ld;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_open(%s, %d)\x0a", host, port);
  } while (0);
  ld = ldap_init(host, port);
  if (ld == ((void *)0)) {
    return (((void *)0));
  }
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
  rc = ldap_open_defconn(ld);
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
  if (rc < 0) {
    ldap_ld_free(ld, 0, ((void *)0), ((void *)0));
    ld = ((void *)0);
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_open: %s\x0a", ld != ((void *)0) ? "succeeded" : "failed");
  } while (0);
  return ld;
}

c_fn int ldap_create(LDAP * * ldp) {
  LDAP * ld;
  struct ldapoptions * gopts;
  *ldp = ((void *)0);
  if ((gopts = (&ldap_int_global_options)) == ((void *)0)) {
    return (-10);
  }
  if (gopts->ldo_valid != 1) {
    ldap_int_initialize(gopts, ((void *)0));
    if (gopts->ldo_valid != 1)
      return (-2);
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_create\x0a");
  } while (0);
  if ((ld = (LDAP *)(ber_memcalloc_x((1), ((sizeof(LDAP))), ((void *)0)))) == ((void *)0)) {
    return ((-10));
  }
  if ((ld->ldc = (struct ldap_common *)(ber_memcalloc_x((1), ((sizeof(struct ldap_common))), ((void *)0)))) == ((void *)0)) {
    (ber_memfree_x(((char *)ld), ((void *)0)));
    return ((-10));
  }
  ldap_pvt_thread_mutex_lock(&gopts->ldo_mutex);
  (memmove(((&ld->ldc->ldc_options)), ((gopts)), (((sizeof((ld->ldc->ldc_options)))))));
  ldap_pvt_thread_mutex_init(&(ld->ldc->ldc_options.ldo_mutex));
  if (ld->ldc->ldc_options.ldo_tls_pin_hashalg) {
    int len = strlen(gopts->ldo_tls_pin_hashalg);
    ld->ldc->ldc_options.ldo_tls_pin_hashalg = (ber_memalloc_x((len + 1 + gopts->ldo_tls_pin.bv_len), ((void *)0)));
    if (!ld->ldc->ldc_options.ldo_tls_pin_hashalg)
      goto nomem;
    ld->ldc->ldc_options.ldo_tls_pin.bv_val = ld->ldc->ldc_options.ldo_tls_pin_hashalg + len + 1;
    (memmove(((ld->ldc->ldc_options.ldo_tls_pin_hashalg)), ((gopts->ldo_tls_pin_hashalg)), ((len + 1 + gopts->ldo_tls_pin.bv_len))));
  } else
    if (!((&ld->ldc->ldc_options.ldo_tls_pin)->bv_len == 0)) {
      ber_dupbv(&ld->ldc->ldc_options.ldo_tls_pin, &gopts->ldo_tls_pin);
    }
  ldap_pvt_thread_mutex_unlock(&gopts->ldo_mutex);
  ld->ldc->ldc_options.ldo_valid = 2;
  ld->ldc->ldc_options.ldo_sctrls = ((void *)0);
  ld->ldc->ldc_options.ldo_cctrls = ((void *)0);
  ld->ldc->ldc_options.ldo_defludp = ((void *)0);
  ld->ldc->ldc_options.ldo_conn_cbs = ((void *)0);
  ld->ldc->ldc_options.ldo_defbase = gopts->ldo_defbase ? (ber_strdup_x((gopts->ldo_defbase), ((void *)0))) : ((void *)0);
  memset(&ld->ldc->ldc_options.ldo_tls_info, 0, (sizeof((ld->ldc->ldc_options.ldo_tls_info))));
  ld->ldc->ldc_options.ldo_tls_ctx = ((void *)0);
  if (gopts->ldo_defludp) {
    ld->ldc->ldc_options.ldo_defludp = ldap_url_duplist(gopts->ldo_defludp);
    if (ld->ldc->ldc_options.ldo_defludp == ((void *)0))
      goto nomem;
  }
  if ((ld->ldc->ldc_selectinfo = ldap_new_select_info()) == ((void *)0))
    goto nomem;
  ld->ldc->ldc_options.ldo_local_ip_addrs.local_ip_addrs = ((void *)0);
  if (gopts->ldo_local_ip_addrs.local_ip_addrs) {
    ld->ldc->ldc_options.ldo_local_ip_addrs.local_ip_addrs = (ber_strdup_x((gopts->ldo_local_ip_addrs.local_ip_addrs), ((void *)0)));
    if (ld->ldc->ldc_options.ldo_local_ip_addrs.local_ip_addrs == ((void *)0))
      goto nomem;
  }
  ld->ldc->ldc_lberoptions = 1;
  ld->ldc->ldc_sb = ber_sockbuf_alloc();
  if (ld->ldc->ldc_sb == ((void *)0))
    goto nomem;
  ldap_pvt_thread_mutex_init(&ld->ldc->ldc_msgid_mutex);
  ldap_pvt_thread_mutex_init(&ld->ldc->ldc_conn_mutex);
  ldap_pvt_thread_mutex_init(&ld->ldc->ldc_req_mutex);
  ldap_pvt_thread_mutex_init(&ld->ldc->ldc_res_mutex);
  ldap_pvt_thread_mutex_init(&ld->ldc->ldc_abandon_mutex);
  ldap_pvt_thread_mutex_init(&ld->ldc->ldc_mutex);
  ld->ldc->ldc_refcnt = 1;
  *ldp = ld;
  return 0;
  nomem:
  ldap_free_select_info(ld->ldc->ldc_selectinfo);
  ldap_free_urllist(ld->ldc->ldc_options.ldo_defludp);
  if (ld->ldc->ldc_options.ldo_tls_pin_hashalg) {
    (ber_memfree_x((ld->ldc->ldc_options.ldo_tls_pin_hashalg), ((void *)0)));
  } else {
    (ber_memfree_x((ld->ldc->ldc_options.ldo_tls_pin.bv_val), ((void *)0)));
  }
  (ber_memfree_x(((char *)ld), ((void *)0)));
  return (-10);
}

c_fn LDAP * ldap_init(const char * defhost, int defport) {
  LDAP * ld;
  int rc;
  rc = ldap_create(&ld);
  if (rc != 0)
    return ((void *)0);
  if (defport != 0)
    ld->ldc->ldc_options.ldo_defport = defport;
  if (defhost != ((void *)0)) {
    rc = ldap_set_option(ld, 48, defhost);
    if (rc != 0) {
      ldap_ld_free(ld, 1, ((void *)0), ((void *)0));
      return ((void *)0);
    }
  }
  return (ld);
}

c_fn int ldap_initialize(LDAP * * ldp, const char * url) {
  int rc;
  LDAP * ld;
  *ldp = ((void *)0);
  rc = ldap_create(&ld);
  if (rc != 0)
    return rc;
  if (url != ((void *)0)) {
    rc = ldap_set_option(ld, 20486, url);
    if (rc != 0) {
      ldap_ld_free(ld, 1, ((void *)0), ((void *)0));
      return rc;
    }
    if (ldap_url_check_ext(ld->ldc->ldc_options.ldo_defludp)) {
      rc = (-12);
      ld->ld_errno = rc;
      ldap_ld_free(ld, 1, ((void *)0), ((void *)0));
      return rc;
    }
  }
  *ldp = ld;
  return 0;
}

c_fn int ldap_init_fd(ber_socket_t fd, int proto, const char * url, LDAP * * ldp) {
  int rc;
  LDAP * ld;
  LDAPConn * conn;
  *ldp = ((void *)0);
  rc = ldap_create(&ld);
  if (rc != 0)
    return (rc);
  if (url != ((void *)0)) {
    rc = ldap_set_option(ld, 20486, url);
    if (rc != 0) {
      ldap_ld_free(ld, 1, ((void *)0), ((void *)0));
      return rc;
    }
    if (ldap_url_check_ext(ld->ldc->ldc_options.ldo_defludp)) {
      rc = (-12);
      ld->ld_errno = rc;
      ldap_ld_free(ld, 1, ((void *)0), ((void *)0));
      return rc;
    }
  }
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
  conn = ldap_new_connection(ld, ((void *)0), 1, 0, ((void *)0), 0, 0, ((void *)0));
  if (conn == ((void *)0)) {
    ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
    ldap_unbind_ext(ld, ((void *)0), ((void *)0));
    return ((-10));
  }
  if (url)
    conn->lconn_server = ldap_url_dup(ld->ldc->ldc_options.ldo_defludp);
  ber_sockbuf_ctrl(conn->lconn_sb, 2, &fd);
  ld->ldc->ldc_defconn = conn;
  ++ld->ldc->ldc_defconn->lconn_refcnt;
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
  switch (proto) {
  case 1:
    ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_debug, 10, (void *)"tcp_");
  ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_tcp, 10, ((void *)0));
  break;
  case 3:
    ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_debug, 10, (void *)"ipc_");
  ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_fd, 10, ((void *)0));
  break;
  case 4:
    break;
  default:
    ldap_unbind_ext(ld, ((void *)0), ((void *)0));
  return (-9);
  }
  ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_debug, 2147483647, (void *)"ldap_");
  ldap_mark_select_read(ld, conn->lconn_sb);
  *ldp = ld;
  return 0;
}

c_fn int ldap_int_open_connection(LDAP * ld, LDAPConn * conn, LDAPURLDesc * srv, int async) {
  int rc = -1;
  int proto;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_int_open_connection\x0a");
  } while (0);
  switch (proto = ldap_pvt_url_scheme2proto(srv->lud_scheme)) {
  case 1:
    rc = ldap_connect_to_host(ld, conn->lconn_sb, proto, srv, async);
  if (rc == -1)
    return rc;
  ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_debug, 10, (void *)"tcp_");
  ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_tcp, 10, ((void *)0));
  break;
  case 3:
    rc = ldap_connect_to_path(ld, conn->lconn_sb, srv, async);
  if (rc == -1)
    return rc;
  ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_debug, 10, (void *)"ipc_");
  ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_fd, 10, ((void *)0));
  break;
  default:
    return -1;
  break;
  }
  conn->lconn_created = time(((void *)0));
  ber_sockbuf_add_io(conn->lconn_sb, &ber_sockbuf_io_debug, 2147483647, (void *)"ldap_");
  if (async && rc == -2) {
    return -2;
  }
  if ((rc == 0 || rc == -2) && (ld->ldc->ldc_options.ldo_tls_mode == 1 || strcmp(srv->lud_scheme, "ldaps") == 0)) {
    ++conn->lconn_refcnt;
    rc = ldap_int_tls_start(ld, conn, srv);
    .-conn->lconn_refcnt;
    if (rc != 0) {
      {
        struct ldapoptions * lo;
        ldaplist * ll;
        ldap_conncb * cb;
        lo = &ld->ldc->ldc_options;
        ldap_pvt_thread_mutex_lock(&lo->ldo_mutex);
        if (lo->ldo_conn_cbs) {
          for (ll = lo->ldo_conn_cbs; ll; ll = ll->ll_next) {
            cb = ll->ll_data;
            cb->lc_del(ld, conn->lconn_sb, cb);
          }
        }
        ldap_pvt_thread_mutex_unlock(&lo->ldo_mutex);
        lo = (&ldap_int_global_options);
        ldap_pvt_thread_mutex_lock(&lo->ldo_mutex);
        if (lo->ldo_conn_cbs) {
          for (ll = lo->ldo_conn_cbs; ll; ll = ll->ll_next) {
            cb = ll->ll_data;
            cb->lc_del(ld, conn->lconn_sb, cb);
          }
        }
        ldap_pvt_thread_mutex_unlock(&lo->ldo_mutex);
      }
      ber_int_sb_close(conn->lconn_sb);
      ber_int_sb_destroy(conn->lconn_sb);
      return -1;
    }
  }
  return (0);
}

c_fn int ldap_open_internal_connection(LDAP * * ldp, ber_socket_t * fdp) {
  int rc;
  LDAPConn * c;
  LDAPRequest * lr;
  LDAP * ld;
  rc = ldap_create(&ld);
  if (rc != 0) {
    *ldp = ((void *)0);
    return (rc);
  }
  lr = (LDAPRequest *)(ber_memcalloc_x((1), ((sizeof(LDAPRequest))), ((void *)0)));
  if (lr == ((void *)0)) {
    ldap_unbind_ext(ld, ((void *)0), ((void *)0));
    *ldp = ((void *)0);
    return ((-10));
  }
  memset(lr, 0, (sizeof(LDAPRequest)));
  lr->lr_msgid = 0;
  lr->lr_status = 1;
  lr->lr_res_errno = 0;
  rc = ldap_tavl_insert(&ld->ldc->ldc_requests, lr, ldap_req_cmp, ldap_avl_dup_error);
  ((void)(sizeof(((rc == 0) ? 1 : 0))), __c_stmt_expr({ if (rc == 0) { } else __assert_fail("rc == LDAP_SUCCESS", "open.c", 602, __PRETTY_FUNCTION__); }));
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
  c = ldap_new_connection(ld, ((void *)0), 1, 0, ((void *)0), 0, 0, ((void *)0));
  if (c == ((void *)0)) {
    ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
    ldap_unbind_ext(ld, ((void *)0), ((void *)0));
    *ldp = ((void *)0);
    return ((-10));
  }
  ber_sockbuf_ctrl(c->lconn_sb, 2, fdp);
  ber_sockbuf_add_io(c->lconn_sb, &ber_sockbuf_io_debug, 10, (void *)"int_");
  ber_sockbuf_add_io(c->lconn_sb, &ber_sockbuf_io_tcp, 10, ((void *)0));
  ld->ldc->ldc_defconn = c;
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
  ldap_mark_select_read(ld, c->lconn_sb);
  rc = 3;
  ldap_set_option(ld, 17, &rc);
  *ldp = ld;
  ++ld->ldc->ldc_defconn->lconn_refcnt;
  return (0);
}

c_fn LDAP * ldap_dup(LDAP * old) {
  LDAP * ld;
  if (old == ((void *)0)) {
    return (((void *)0));
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_dup\x0a");
  } while (0);
  if ((ld = (LDAP *)(ber_memcalloc_x((1), ((sizeof(LDAP))), ((void *)0)))) == ((void *)0)) {
    return (((void *)0));
  }
  ldap_pvt_thread_mutex_lock(&old->ldc->ldc_mutex);
  ld->ldc = old->ldc;
  old->ldc->ldc_refcnt++;
  ldap_pvt_thread_mutex_unlock(&old->ldc->ldc_mutex);
  return (ld);
}

c_fn int ldap_int_check_async_open(LDAP * ld, ber_socket_t sd) {
  struct timeval tv = { 0, 0 };
  int rc;
  rc = ldap_int_poll(ld, sd, &tv, 1);
  switch (rc) {
  case 0:
    ld->ldc->ldc_defconn->lconn_status = 3;
  break;
  default:
    ld->ld_errno = (-11);
  return -1;
  case -2:
    ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_options.ldo_mutex);
  if (time(((void *)0)) - ld->ldc->ldc_defconn->lconn_created <= ld->ldc->ldc_options.ldo_tm_net.tv_sec) {
    ld->ld_errno = (-18);
  } else {
    ld->ld_errno = (-5);
    rc = -1;
  }
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_options.ldo_mutex);
  return rc;
  }
  if (ld->ldc->ldc_options.ldo_tls_mode == 1 || !strcmp(ld->ldc->ldc_defconn->lconn_server->lud_scheme, "ldaps")) {
    ++ld->ldc->ldc_defconn->lconn_refcnt;
    rc = ldap_int_tls_start(ld, ld->ldc->ldc_defconn, ld->ldc->ldc_defconn->lconn_server);
    .-ld->ldc->ldc_defconn->lconn_refcnt;
  }
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Open
