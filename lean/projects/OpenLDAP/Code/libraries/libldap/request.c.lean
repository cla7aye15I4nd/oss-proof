import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Request

open C99

c_tu_begin sourceTU "libraries/libldap/request.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef unsigned int __socklen_t;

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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __socklen_t socklen_t;

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "struct __attribute__((may_alias)) sockaddr_storage;"
c_struct sockaddr_storage {
  sa_family_t ss_family;
  char __ss_padding[118];
  unsigned long __ss_align;
};

c_pp "extern int getsockname(int, struct sockaddr *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getsockname(int __fd, struct sockaddr * __addr, socklen_t * __len);

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern char * strcat(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcat(char * __dest, const char * __src);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_union Sockaddr {
  struct sockaddr sa_addr;
  struct sockaddr_in sa_in_addr;
  struct sockaddr_storage sa_storage;
  struct sockaddr_in6 sa_in6_addr;
  struct sockaddr_un sa_un_addr;
};

c_typedef union Sockaddr Sockaddr;

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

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

c_proto extern ber_tag_t ber_skip_tag(BerElement * ber, ber_len_t * len);

c_proto extern ber_tag_t ber_scanf(BerElement * ber, const char * fmt, ...);

c_proto extern int ber_printf(BerElement * ber, const char * fmt, ...);

c_proto extern ber_slen_t ber_write(BerElement * ber, const char * buf, ber_len_t len, int zero);

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern int ber_flush2(Sockbuf * sb, BerElement * ber, int freeit);

c_proto extern BerElement * ber_alloc_t(int beroptions);

c_proto extern void ber_reset(BerElement * ber, int was_writing);

c_proto extern Sockbuf * ber_sockbuf_alloc(void);

c_proto extern void ber_sockbuf_free(Sockbuf * sb);

c_proto extern int ber_sockbuf_ctrl(Sockbuf * sb, int opt, void * arg);

c_proto extern struct berval * ber_str2bv(const char * arg0, ber_len_t len, int duplicate, struct berval * bv);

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

c_proto extern int ber_log_dump(int errlvl, int loglvl, BerElement * ber, int inout);

c_proto extern int ber_int_sb_close(Sockbuf * sb);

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

c_typedef void (*AVL_FREE)(void *);

c_proto extern int ldap_avl_dup_error(void * arg0, void * arg1);

c_proto extern int ldap_tavl_free(TAvlnode * root, AVL_FREE dfree);

c_proto extern int ldap_tavl_insert(TAvlnode * * arg0, void * arg1, AVL_CMP arg2, AVL_DUP arg3);

c_proto extern void * ldap_tavl_delete(TAvlnode * * arg0, void * arg1, AVL_CMP arg2);

c_proto extern void * ldap_tavl_find(TAvlnode * arg0, const void * arg1, AVL_CMP arg2);

c_proto extern TAvlnode * ldap_tavl_end(TAvlnode * arg0, int direction);

c_proto extern TAvlnode * ldap_tavl_next(TAvlnode * arg0, int direction);

c_typedef pthread_mutex_t ldap_int_thread_mutex_t;

c_typedef ldap_int_thread_mutex_t ldap_pvt_thread_mutex_t;

c_proto extern int ldap_pvt_thread_yield(void);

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

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

c_proto extern int ldap_sasl_bind(LDAP * ld, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * serverctrls, LDAPControl * * clientctrls, int * msgidp);

c_proto extern int ldap_parse_result(LDAP * ld, LDAPMessage * res, int * errcodep, char * * matcheddnp, char * * diagmsgp, char * * * referralsp, LDAPControl * * * serverctrls, int freeit);

c_proto extern char * ldap_err2string(int err);

c_proto extern int ldap_start_tls_s(LDAP * ld, LDAPControl * * serverctrls, LDAPControl * * clientctrls);

c_proto extern int ldap_result(LDAP * ld, int msgid, int all, struct timeval * timeout, LDAPMessage * * result);

c_proto extern int ldap_msgtype(LDAPMessage * lm);

c_proto extern void ldap_free_urldesc(LDAPURLDesc * ludp);

c_proto extern int ldap_pvt_url_scheme_port(const char * arg0, int arg1);

c_proto extern int ldap_url_parse_ext(const char * url, struct ldap_url_desc * * ludpp, unsigned int flags);

c_proto extern int ldap_url_check_ext(struct ldap_url_desc * ludlist);

c_proto extern void ldap_free_urllist(struct ldap_url_desc * ludlist);

c_proto extern char * ldap_pvt_ctime(const time_t * tp, char * buf);

c_proto extern void ldap_pvt_sockaddrstr(union Sockaddr * sa, struct berval * arg1);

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

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_proto extern int ldap_open_defconn(LDAP * ld);

c_proto extern int ldap_int_open_connection(LDAP * ld, LDAPConn * conn, LDAPURLDesc * srvlist, int async);

c_proto extern int ldap_int_check_async_open(LDAP * ld, ber_socket_t sd);

c_proto extern int ldap_int_poll(LDAP * ld, ber_socket_t s, struct timeval * tvp, int wr);

c_proto extern void ldap_mark_select_write(LDAP * ld, Sockbuf * sb);

c_proto extern void ldap_mark_select_read(LDAP * ld, Sockbuf * sb);

c_proto extern void ldap_mark_select_clear(LDAP * ld, Sockbuf * sb);

c_proto extern void ldap_clear_select_write(LDAP * ld, Sockbuf * sb);

c_proto extern ber_int_t ldap_send_initial_request(LDAP * ld, ber_tag_t msgtype, const char * dn, BerElement * ber, ber_int_t msgid);

c_proto extern BerElement * ldap_alloc_ber_with_options(LDAP * ld);

c_proto extern void ldap_set_ber_options(LDAP * ld, BerElement * ber);

c_proto extern int ldap_send_server_request(LDAP * ld, BerElement * ber, ber_int_t msgid, LDAPRequest * parentreq, LDAPURLDesc * * srvlist, LDAPConn * lc, LDAPreqinfo * bind, int noconn, int m_res, struct timeval * lend);

c_proto extern LDAPConn * ldap_new_connection(LDAP * ld, LDAPURLDesc * * srvlist, int use_ldsb, int connect, LDAPreqinfo * bind, int m_req, int m_res, struct timeval * lend);

c_proto extern LDAPRequest * ldap_find_request_by_msgid(LDAP * ld, ber_int_t msgid);

c_proto extern void ldap_return_request(LDAP * ld, LDAPRequest * lr, int freeit);

c_proto extern int ldap_req_cmp(const void * l, const void * r);

c_proto extern void ldap_do_free_request(void * arg);

c_proto extern void ldap_free_request(LDAP * ld, LDAPRequest * lr);

c_proto extern void ldap_free_connection(LDAP * ld, LDAPConn * lc, int force, int unbind);

c_proto extern void ldap_dump_connection(LDAP * ld, LDAPConn * lconns, int all);

c_proto extern void ldap_dump_requests_and_responses(LDAP * ld);

c_proto extern int ldap_chase_referrals(LDAP * ld, LDAPRequest * lr, char * * errstrp, int sref, struct timeval * lend, int * hadrefp);

c_proto extern int ldap_chase_v3referrals(LDAP * ld, LDAPRequest * lr, char * * refs, int sref, struct timeval * lend, char * * referralsp, int * hadrefp);

c_proto extern int ldap_append_referral(LDAP * ld, char * * referralsp, char * s);

c_proto extern int ldap_int_flush_request(LDAP * ld, LDAPRequest * lr);

c_proto extern int ldap_send_unbind(LDAP * ld, Sockbuf * sb, LDAPControl * * sctrls, LDAPControl * * cctrls);

c_proto extern LDAPURLDesc * ldap_url_dup(LDAPURLDesc * ludp);

c_proto extern int ldap_int_sasl_close(LDAP * ld, LDAPConn * conn);

c_proto static LDAPConn * find_connection(LDAP * ld, LDAPURLDesc * srv, int any);

c_proto static void use_connection(LDAP * ld, LDAPConn * lc);

c_proto static void ldap_free_request_int(LDAP * ld, LDAPRequest * lr);

c_proto static BerElement * re_encode_request(LDAP * ld, BerElement * origber, ber_int_t msgid, int sref, LDAPURLDesc * srv, int * type);

c_fn BerElement * ldap_alloc_ber_with_options(LDAP * ld) {
  BerElement * ber;
  ber = ber_alloc_t(ld->ldc->ldc_lberoptions);
  if (ber == ((void *)0)) {
    ld->ld_errno = (-10);
  }
  return (ber);
}

c_fn void ldap_set_ber_options(LDAP * ld, BerElement * ber) {
  ber->ber_opts.lbo_options = ld->ldc->ldc_lberoptions;
}

c_fn ber_int_t ldap_send_initial_request(LDAP * ld, ber_tag_t msgtype, const char * dn, BerElement * ber, ber_int_t msgid) {
  int rc = 1;
  ber_socket_t sd = (-1);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_send_initial_request\x0a");
  } while (0);
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
  if (ber_sockbuf_ctrl(ld->ldc->ldc_sb, 1, &sd) == -1) {
    rc = ldap_open_defconn(ld);
    if (rc == 0) {
      ber_sockbuf_ctrl(ld->ldc->ldc_defconn->lconn_sb, 1, &sd);
    }
  }
  if (ld->ldc->ldc_defconn && ld->ldc->ldc_defconn->lconn_status == 2)
    rc = ldap_int_check_async_open(ld, sd);
  if (rc < 0) {
    ber_free(ber, 1);
    ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
    return (-1);
  } else
    if (rc == 0) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_open_defconn: successful\x0a");
      } while (0);
    }
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
  rc = ldap_send_server_request(ld, ber, msgid, ((void *)0), ((void *)0), ((void *)0), ((void *)0), 0, 0, ((void *)0));
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
  return (rc);
}

c_fn int ldap_int_flush_request(LDAP * ld, LDAPRequest * lr) {
  LDAPConn * lc = lr->lr_conn;
  ((void)0);
  if (ber_flush2(lc->lconn_sb, lr->lr_ber, (0)) != 0) {
    if (((*__errno_location()) == 11) || ((*__errno_location()) == 107)) {
      lr->lr_status = 4;
      ldap_mark_select_write(ld, lc->lconn_sb);
      ld->ld_errno = 51;
      return -2;
    } else {
      ld->ld_errno = (-1);
      ldap_free_request(ld, lr);
      ldap_free_connection(ld, lc, 0, 0);
      return (-1);
    }
  } else {
    if (lr->lr_parent == ((void *)0)) {
      lr->lr_ber->ber_end = lr->lr_ber->ber_ptr;
      lr->lr_ber->ber_ptr = lr->lr_ber->ber_buf;
    }
    lr->lr_status = 1;
    ldap_mark_select_read(ld, lc->lconn_sb);
    ldap_clear_select_write(ld, lc->lconn_sb);
  }
  return 0;
}

c_fn int ldap_send_server_request(LDAP * ld, BerElement * ber, ber_int_t msgid, LDAPRequest * parentreq, LDAPURLDesc * * srvlist, LDAPConn * lc, LDAPreqinfo * bind, int m_noconn, int m_res, struct timeval * lend) {
  LDAPRequest * lr;
  int incparent;
  int rc;
  ((void)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_send_server_request\x0a");
  } while (0);
  incparent = 0;
  ld->ld_errno = 0;
  {
    if (m_noconn)
      ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
  }
  ;
  if (lc == ((void *)0)) {
    if (srvlist == ((void *)0)) {
      lc = ld->ldc->ldc_defconn;
    } else {
      lc = find_connection(ld, *srvlist, 1);
      if (lc == ((void *)0)) {
        if ((bind != ((void *)0)) && (parentreq != ((void *)0))) {
          incparent = 1;
          ++parentreq->lr_outrefcnt;
        }
        lc = ldap_new_connection(ld, srvlist, 0, 1, bind, 1, m_res, lend);
      }
    }
  }
  if (lc != ((void *)0) && lc->lconn_status == 2) {
    ber_socket_t sd = (-1);
    struct timeval tv = { 0, 0 };
    ber_sockbuf_ctrl(lc->lconn_sb, 1, &sd);
    switch (ldap_int_poll(ld, sd, &tv, 1)) {
    case 0:
      lc->lconn_status = 3;
    break;
    case -2:
      ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_options.ldo_mutex);
    if (time(((void *)0)) - lc->lconn_created <= ld->ldc->ldc_options.ldo_tm_net.tv_sec) {
      ld->ld_errno = (-18);
    }
    ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_options.ldo_mutex);
    default:
      break;
    }
  }
  if (lc == ((void *)0) || lc->lconn_status != 3) {
    if (ld->ld_errno == 0) {
      ld->ld_errno = (-1);
    }
    ber_free(ber, 1);
    if (incparent) {
      .-parentreq->lr_outrefcnt;
    }
    {
      if (m_noconn)
        ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
    }
    ;
    return (-1);
  }
  use_connection(ld, lc);
  rc = 0;
  if (ld->ldc->ldc_requests != ((void *)0)) {
    TAvlnode * node = ldap_tavl_end(ld->ldc->ldc_requests, 1);
    LDAPRequest * lr;
    ((void)(sizeof(((node != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (node != ((void *)0)) { } else __assert_fail("node != NULL", "request.c", 337, __PRETTY_FUNCTION__); }));
    lr = node->avl_data;
    if (lr->lr_status == 4 && ldap_int_flush_request(ld, lr) < 0) {
      rc = -1;
    }
  }
  if (rc) {
    ber_free(ber, 1);
    {
      if (m_noconn)
        ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
    }
    ;
    return rc;
  }
  lr = (LDAPRequest *)(ber_memcalloc_x((1), ((sizeof(LDAPRequest))), ((void *)0)));
  if (lr == ((void *)0)) {
    ld->ld_errno = (-10);
    ldap_free_connection(ld, lc, 0, 0);
    ber_free(ber, 1);
    if (incparent) {
      .-parentreq->lr_outrefcnt;
    }
    {
      if (m_noconn)
        ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
    }
    ;
    return (-1);
  }
  lr->lr_msgid = msgid;
  lr->lr_status = 1;
  lr->lr_res_errno = 0;
  lr->lr_ber = ber;
  lr->lr_conn = lc;
  if (parentreq != ((void *)0)) {
    if (!incparent) {
      ++parentreq->lr_outrefcnt;
    }
    lr->lr_origid = parentreq->lr_origid;
    lr->lr_parentcnt = ++parentreq->lr_parentcnt;
    lr->lr_parent = parentreq;
    lr->lr_refnext = parentreq->lr_child;
    parentreq->lr_child = lr;
  } else {
    lr->lr_origid = lr->lr_msgid;
  }
  {
    BerElement tmpber = *ber;
    ber_int_t bint;
    ber_tag_t tag;
    ber_tag_t rtag;
    ber_reset(&tmpber, 1);
    rtag = ber_scanf(&tmpber, "{it", &bint, &tag);
    switch (tag) {
    case ((ber_tag_t)96U):
      rtag = ber_scanf(&tmpber, "{i", &bint);
    break;
    case ((ber_tag_t)74U):
      break;
    default:
      rtag = ber_scanf(&tmpber, "{");
    case ((ber_tag_t)80U):
      break;
    }
    if (tag != ((ber_tag_t)80U)) {
      ber_skip_tag(&tmpber, &lr->lr_dn.bv_len);
      lr->lr_dn.bv_val = tmpber.ber_ptr;
    }
  }
  rc = ldap_tavl_insert(&ld->ldc->ldc_requests, lr, ldap_req_cmp, ldap_avl_dup_error);
  ((void)(sizeof(((rc == 0) ? 1 : 0))), __c_stmt_expr({ if (rc == 0) { } else __assert_fail("rc == LDAP_SUCCESS", "request.c", 410, __PRETTY_FUNCTION__); }));
  ld->ld_errno = 0;
  if (ldap_int_flush_request(ld, lr) == -1) {
    msgid = -1;
  }
  {
    if (m_noconn)
      ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
  }
  ;
  return (msgid);
}

c_fn static int find_tls_ext(LDAPURLDesc * srv) {
  int i;
  int crit;
  char * ext;
  if (!srv->lud_exts)
    return 0;
  for (i = 0; srv->lud_exts[i]; i++) {
    crit = 0;
    ext = srv->lud_exts[i];
    if (ext[0] == '!') {
      ext++;
      crit = 1;
    }
    if (!strcasecmp(ext, "StartTLS") || !strcasecmp(ext, "X-StartTLS") || !strcmp(ext, "1.3.6.1.4.1.1466.20037")) {
      return crit + 1;
    }
  }
  return 0;
}

c_fn LDAPConn * ldap_new_connection(LDAP * ld, LDAPURLDesc * * srvlist, int use_ldsb, int connect, LDAPreqinfo * bind, int m_req, int m_res, struct timeval * lend) {
  LDAPConn * lc;
  int async = 0;
  ((void)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_new_connection %d %d %d\x0a", use_ldsb, connect, (bind != ((void *)0)));
  } while (0);
  lc = (LDAPConn *)(ber_memcalloc_x((1), ((sizeof(LDAPConn))), ((void *)0)));
  if (lc == ((void *)0)) {
    ld->ld_errno = (-10);
    return (((void *)0));
  }
  if (use_ldsb) {
    ((void)(sizeof(((ld->ldc->ldc_sb != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld->ldc->ldc_sb != ((void *)0)) { } else __assert_fail("ld->ld_sb != NULL", "request.c", 472, __PRETTY_FUNCTION__); }));
    lc->lconn_sb = ld->ldc->ldc_sb;
  } else {
    lc->lconn_sb = ber_sockbuf_alloc();
    if (lc->lconn_sb == ((void *)0)) {
      (ber_memfree_x(((char *)lc), ((void *)0)));
      ld->ld_errno = (-10);
      return (((void *)0));
    }
  }
  if (connect) {
    LDAPURLDesc * * srvp;
    LDAPURLDesc * srv = ((void *)0);
    async = ((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (4)) ? -1 : 0);
    for (srvp = srvlist; *srvp != ((void *)0); srvp = &(*srvp)->lud_next) {
      int rc;
      rc = ldap_int_open_connection(ld, lc, *srvp, async);
      if (rc != -1) {
        srv = *srvp;
        if (rc == 0)
          async = 0;
        if (ld->ldc->ldc_options.ldo_urllist_proc && (!async || rc != -2)) {
          ld->ldc->ldc_options.ldo_urllist_proc(ld, srvlist, srvp, ld->ldc->ldc_options.ldo_urllist_params);
        }
        break;
      }
    }
    if (srv == ((void *)0)) {
      if (!use_ldsb) {
        ber_sockbuf_free(lc->lconn_sb);
      }
      (ber_memfree_x(((char *)lc), ((void *)0)));
      if (!ld->ld_errno)
        ld->ld_errno = (-1);
      return (((void *)0));
    }
    lc->lconn_server = ldap_url_dup(srv);
    if (!lc->lconn_server) {
      if (!use_ldsb)
        ber_sockbuf_free(lc->lconn_sb);
      (ber_memfree_x(((char *)lc), ((void *)0)));
      ld->ld_errno = (-10);
      return (((void *)0));
    }
  }
  lc->lconn_status = async ? 2 : 3;
  lc->lconn_next = ld->ldc->ldc_conns;
  ld->ldc->ldc_conns = lc;
  if (connect) {
    if (lc->lconn_server->lud_exts) {
      int rc;
      int ext;
      int crit = 0;
      ext = find_tls_ext(lc->lconn_server);
      if (ext) {
        LDAPConn * savedefconn;
        savedefconn = ld->ldc->ldc_defconn;
        ++lc->lconn_refcnt;
        ld->ldc->ldc_defconn = lc;
        {
          if (m_req)
            ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
        }
        ;
        ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
        {
          if (m_res)
            ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_res_mutex);
        }
        ;
        rc = ldap_start_tls_s(ld, ((void *)0), ((void *)0));
        {
          if (m_res)
            ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_res_mutex);
        }
        ;
        ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
        {
          if (m_req)
            ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
        }
        ;
        ld->ldc->ldc_defconn = savedefconn;
        .-lc->lconn_refcnt;
        if (ext == 2) {
          crit++;
          if (rc != 0) {
            ldap_free_connection(ld, lc, 1, 0);
            return ((void *)0);
          }
        }
      }
      if (crit != lc->lconn_server->lud_crit_exts) {
        ldap_free_connection(ld, lc, 1, 0);
        ld->ld_errno = (-12);
        return ((void *)0);
      }
    }
  }
  if (bind != ((void *)0)) {
    int err = 0;
    LDAPConn * savedefconn;
    lc->lconn_rebind_inprogress = 1;
    if (ld->ldc->ldc_options.ldo_rebind_proc != ((void *)0)) {
      LDAPURLDesc * srvfunc;
      srvfunc = ldap_url_dup(*srvlist);
      if (srvfunc == ((void *)0)) {
        ld->ld_errno = (-10);
        err = -1;
      } else {
        savedefconn = ld->ldc->ldc_defconn;
        ++lc->lconn_refcnt;
        ld->ldc->ldc_defconn = lc;
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "Call application rebind_proc\x0a");
        } while (0);
        {
          if (m_req)
            ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
        }
        ;
        ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
        {
          if (m_res)
            ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_res_mutex);
        }
        ;
        err = (*ld->ldc->ldc_options.ldo_rebind_proc)(ld, bind->ri_url, bind->ri_request, bind->ri_msgid, ld->ldc->ldc_options.ldo_rebind_params);
        {
          if (m_res)
            ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_res_mutex);
        }
        ;
        ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
        {
          if (m_req)
            ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
        }
        ;
        ld->ldc->ldc_defconn = savedefconn;
        .-lc->lconn_refcnt;
        if (err != 0) {
          err = -1;
          ldap_free_connection(ld, lc, 1, 0);
          lc = ((void *)0);
        }
        ldap_free_urldesc(srvfunc);
      }
    } else {
      int msgid;
      int rc;
      struct berval passwd = { 0L, ((void *)0) };
      savedefconn = ld->ldc->ldc_defconn;
      ++lc->lconn_refcnt;
      ld->ldc->ldc_defconn = lc;
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "anonymous rebind via ldap_sasl_bind(\"\")\x0a");
      } while (0);
      {
        if (m_req)
          ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
      }
      ;
      ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
      {
        if (m_res)
          ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_res_mutex);
      }
      ;
      rc = ldap_sasl_bind(ld, "", ((char *)0), &passwd, ((void *)0), ((void *)0), &msgid);
      if (rc != 0) {
        err = -1;
      } else {
        for (err = 1; err > 0; ) {
          struct timeval tv = { 0, 100000 };
          LDAPMessage * res = ((void *)0);
          if (lend) {
            gettimeofday(&tv, ((void *)0));
            tv.tv_sec = lend->tv_sec - tv.tv_sec;
            tv.tv_usec = lend->tv_usec - tv.tv_usec;
            if (tv.tv_usec < 0) {
              tv.tv_usec += 1000000;
              tv.tv_sec.-;
            }
            if (tv.tv_sec < 0)
              tv.tv_sec = 0;
          }
          switch (ldap_result(ld, msgid, 1, &tv, &res)) {
          case -1:
            err = -1;
          break;
          case 0:
            ldap_pvt_thread_yield();
          break;
          case ((ber_tag_t)97U):
            rc = ldap_parse_result(ld, res, &err, ((void *)0), ((void *)0), ((void *)0), ((void *)0), 1);
          if (rc != 0) {
            err = -1;
          } else
            if (err != 0) {
              err = -1;
            }
          break;
          default:
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & (1)))
                ldap_log_printf(((void *)0), (1), "ldap_new_connection %p: unexpected response %d from BIND request id=%d\x0a", (void *)ld, ldap_msgtype(res), msgid);
            } while (0);
          err = -1;
          break;
          }
        }
      }
      {
        if (m_res)
          ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_res_mutex);
      }
      ;
      ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
      {
        if (m_req)
          ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
      }
      ;
      ld->ldc->ldc_defconn = savedefconn;
      .-lc->lconn_refcnt;
      if (err != 0) {
        ldap_free_connection(ld, lc, 1, 0);
        lc = ((void *)0);
      }
    }
    if (lc != ((void *)0))
      lc->lconn_rebind_inprogress = 0;
  }
  return (lc);
}

c_fn static LDAPConn * find_connection(LDAP * ld, LDAPURLDesc * srv, int any) {
  LDAPConn * lc;
  LDAPURLDesc * lcu;
  LDAPURLDesc * lsu;
  int lcu_port;
  int lsu_port;
  int found = 0;
  ((void)0);
  for (lc = ld->ldc->ldc_conns; lc != ((void *)0); lc = lc->lconn_next) {
    lcu = lc->lconn_server;
    lcu_port = ldap_pvt_url_scheme_port(lcu->lud_scheme, lcu->lud_port);
    for (lsu = srv; lsu != ((void *)0); lsu = lsu->lud_next) {
      lsu_port = ldap_pvt_url_scheme_port(lsu->lud_scheme, lsu->lud_port);
      if (lsu_port == lcu_port && strcmp(lcu->lud_scheme, lsu->lud_scheme) == 0 && lcu->lud_host != ((void *)0) && lsu->lud_host != ((void *)0) && strcasecmp(lsu->lud_host, lcu->lud_host) == 0) {
        found = 1;
        break;
      }
      if (!any)
        break;
    }
    if (found)
      break;
  }
  return lc;
}

c_fn static void use_connection(LDAP * ld, LDAPConn * lc) {
  ((void)0);
  ++lc->lconn_refcnt;
  lc->lconn_lastused = time(((void *)0));
}

c_fn void ldap_free_connection(LDAP * ld, LDAPConn * lc, int force, int unbind) {
  LDAPConn * tmplc;
  LDAPConn * prevlc;
  ((void)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_free_connection %d %d\x0a", force, unbind);
  } while (0);
  if (force || .-lc->lconn_refcnt <= 0) {
    for (prevlc = ((void *)0), tmplc = ld->ldc->ldc_conns; tmplc != ((void *)0); tmplc = tmplc->lconn_next) {
      if (tmplc == lc) {
        if (prevlc == ((void *)0)) {
          ld->ldc->ldc_conns = tmplc->lconn_next;
        } else {
          prevlc->lconn_next = tmplc->lconn_next;
        }
        if (ld->ldc->ldc_defconn == lc) {
          ld->ldc->ldc_defconn = ((void *)0);
        }
        break;
      }
      prevlc = tmplc;
    }
    {
      struct ldapoptions * lo;
      ldaplist * ll;
      ldap_conncb * cb;
      lo = &ld->ldc->ldc_options;
      ldap_pvt_thread_mutex_lock(&lo->ldo_mutex);
      if (lo->ldo_conn_cbs) {
        for (ll = lo->ldo_conn_cbs; ll; ll = ll->ll_next) {
          cb = ll->ll_data;
          cb->lc_del(ld, lc->lconn_sb, cb);
        }
      }
      ldap_pvt_thread_mutex_unlock(&lo->ldo_mutex);
      lo = (&ldap_int_global_options);
      ldap_pvt_thread_mutex_lock(&lo->ldo_mutex);
      if (lo->ldo_conn_cbs) {
        for (ll = lo->ldo_conn_cbs; ll; ll = ll->ll_next) {
          cb = ll->ll_data;
          cb->lc_del(ld, lc->lconn_sb, cb);
        }
      }
      ldap_pvt_thread_mutex_unlock(&lo->ldo_mutex);
    }
    if (lc->lconn_status == 3) {
      ldap_mark_select_clear(ld, lc->lconn_sb);
      if (unbind) {
        ldap_send_unbind(ld, lc->lconn_sb, ((void *)0), ((void *)0));
      }
    }
    if (lc->lconn_ber != ((void *)0)) {
      ber_free(lc->lconn_ber, 1);
    }
    ldap_int_sasl_close(ld, lc);
    ldap_free_urllist(lc->lconn_server);
    if (force) {
      ldap_tavl_free(ld->ldc->ldc_requests, ldap_do_free_request);
      ld->ldc->ldc_requests = ((void *)0);
    }
    if (lc->lconn_sb != ld->ldc->ldc_sb) {
      ber_sockbuf_free(lc->lconn_sb);
    } else {
      ber_int_sb_close(lc->lconn_sb);
    }
    if (lc->lconn_rebind_queue != ((void *)0)) {
      int i;
      for (i = 0; lc->lconn_rebind_queue[i].lr_origreq != ((void *)0); i++) {
        (ber_memvfree_x((void * *)(lc->lconn_rebind_queue[i].lr_refarray), ((void *)0)));
      }
      (ber_memfree_x((lc->lconn_rebind_queue), ((void *)0)));
    }
    (ber_memfree_x((lc), ((void *)0)));
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_free_connection: actually freed\x0a");
    } while (0);
  } else {
    lc->lconn_lastused = time(((void *)0));
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_free_connection: refcnt %d\x0a", lc->lconn_refcnt);
    } while (0);
  }
}

c_fn void ldap_dump_connection(LDAP * ld, LDAPConn * lconns, int all) {
  LDAPConn * lc;
  char timebuf[32];
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "** ld %p Connection%s:\x0a", (void *)ld, all ? "s" : "");
  } while (0);
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
  for (lc = lconns; lc != ((void *)0); lc = lc->lconn_next) {
    if (lc->lconn_server != ((void *)0)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "* host: %s  port: %d%s\x0a", (lc->lconn_server->lud_host == ((void *)0)) ? "(null)" : lc->lconn_server->lud_host, lc->lconn_server->lud_port, (lc->lconn_sb == ld->ldc->ldc_sb) ? "  (default)" : "");
      } while (0);
    }
    if (lc->lconn_sb != ((void *)0)) {
      char from[4102];
      struct berval frombv = { ((sizeof((from))) - 1), (char *)(from) };
      ber_socket_t sb;
      if (ber_sockbuf_ctrl(lc->lconn_sb, 1, &sb) == 1) {
        Sockaddr sin;
        socklen_t len = (sizeof((sin)));
        if (getsockname(sb, (struct sockaddr *)&sin, &len) == 0) {
          ldap_pvt_sockaddrstr(&sin, &frombv);
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & (1)))
              ldap_log_printf(((void *)0), (1), "* from: %s\x0a", (from == ((void *)0)) ? "(null)" : from);
          } while (0);
        }
      }
    }
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "  refcnt: %d  status: %s\x0a", lc->lconn_refcnt, (lc->lconn_status == 1) ? "NeedSocket" : (lc->lconn_status == 2) ? "Connecting" : "Connected");
    } while (0);
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "  last used: %s%s\x0a", ldap_pvt_ctime(&lc->lconn_lastused, timebuf), lc->lconn_rebind_inprogress ? "  rebind in progress" : "");
    } while (0);
    if (lc->lconn_rebind_inprogress) {
      if (lc->lconn_rebind_queue != ((void *)0)) {
        int i;
        for (i = 0; lc->lconn_rebind_queue[i].lr_origreq != ((void *)0); i++) {
          int j;
          for (j = 0; lc->lconn_rebind_queue[i].lr_refarray[j] != 0; j++) {
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & (1)))
                ldap_log_printf(((void *)0), (1), "    queue %d entry %d - %s\x0a", i, j, lc->lconn_rebind_queue[i].lr_refarray[j]);
            } while (0);
          }
        }
      } else {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "    queue is empty\x0a");
        } while (0);
      }
    }
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "\x0a");
    } while (0);
    if (!all) {
      break;
    }
  }
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
}

c_fn void ldap_dump_requests_and_responses(LDAP * ld) {
  LDAPMessage * lm;
  LDAPMessage * l;
  TAvlnode * node;
  int i;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "** ld %p Outstanding Requests:\x0a", (void *)ld);
  } while (0);
  node = ldap_tavl_end(ld->ldc->ldc_requests, 0);
  if (node == ((void *)0)) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "   Empty\x0a");
    } while (0);
  }
  for (i = 0; node != ((void *)0); i++, node = ldap_tavl_next(node, 1)) {
    LDAPRequest * lr = node->avl_data;
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), " * msgid %d,  origid %d, status %s\x0a", lr->lr_msgid, lr->lr_origid, (lr->lr_status == 1) ? "InProgress" : (lr->lr_status == 2) ? "ChasingRefs" : (lr->lr_status == 3) ? "NotConnected" : (lr->lr_status == 4) ? "Writing" : (lr->lr_status == 0) ? "RequestCompleted" : "InvalidStatus");
    } while (0);
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "   outstanding referrals %d, parent count %d\x0a", lr->lr_outrefcnt, lr->lr_parentcnt);
    } while (0);
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "  ld %p request count %d (abandoned %lu)\x0a", (void *)ld, i, ld->ldc->ldc_nabandoned);
  } while (0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "** ld %p Response Queue:\x0a", (void *)ld);
  } while (0);
  if ((lm = ld->ldc->ldc_responses) == ((void *)0)) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "   Empty\x0a");
    } while (0);
  }
  for (i = 0; lm != ((void *)0); lm = lm->lm_next, i++) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), " * msgid %d,  type %lu\x0a", lm->lm_msgid, (unsigned long)lm->lm_msgtype);
    } while (0);
    if (lm->lm_chain != ((void *)0)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "   chained responses:\x0a");
      } while (0);
      for (l = lm->lm_chain; l != ((void *)0); l = l->lm_chain) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "  * msgid %d,  type %lu\x0a", l->lm_msgid, (unsigned long)l->lm_msgtype);
        } while (0);
      }
    }
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "  ld %p response count %d\x0a", (void *)ld, i);
  } while (0);
}

c_fn void ldap_do_free_request(void * arg) {
  LDAPRequest * lr = arg;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_do_free_request: asked to free lr %p msgid %d refcnt %d\x0a", (void *)lr, lr->lr_msgid, lr->lr_refcnt);
  } while (0);
  if (lr->lr_refcnt > 0) {
    ((void)(sizeof(((lr->lr_refcnt == 1) ? 1 : 0))), __c_stmt_expr({ if (lr->lr_refcnt == 1) { } else __assert_fail("lr->lr_refcnt == 1", "request.c", 994, __PRETTY_FUNCTION__); }));
    lr->lr_refcnt = -lr->lr_refcnt;
    return;
  }
  if (lr->lr_ber != ((void *)0)) {
    ber_free(lr->lr_ber, 1);
    lr->lr_ber = ((void *)0);
  }
  if (lr->lr_res_error != ((void *)0)) {
    (ber_memfree_x((lr->lr_res_error), ((void *)0)));
    lr->lr_res_error = ((void *)0);
  }
  if (lr->lr_res_matched != ((void *)0)) {
    (ber_memfree_x((lr->lr_res_matched), ((void *)0)));
    lr->lr_res_matched = ((void *)0);
  }
  (ber_memfree_x((lr), ((void *)0)));
}

c_fn int ldap_req_cmp(const void * l, const void * r) {
  const LDAPRequest * left = l;
  const LDAPRequest * right = r;
  return left->lr_msgid - right->lr_msgid;
}

c_fn static void ldap_free_request_int(LDAP * ld, LDAPRequest * lr) {
  LDAPRequest * removed;
  ((void)0);
  removed = ldap_tavl_delete(&ld->ldc->ldc_requests, lr, ldap_req_cmp);
  ((void)(sizeof(((!removed || removed == lr) ? 1 : 0))), __c_stmt_expr({ if (!removed || removed == lr) { } else __assert_fail("!removed || removed == lr", "request.c", 1032, __PRETTY_FUNCTION__); }));
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_free_request_int: lr %p msgid %d%s removed\x0a", (void *)lr, lr->lr_msgid, removed ? "" : " not");
  } while (0);
  ldap_do_free_request(lr);
}

c_fn void ldap_free_request(LDAP * ld, LDAPRequest * lr) {
  ((void)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_free_request (origid %d, msgid %d)\x0a", lr->lr_origid, lr->lr_msgid);
  } while (0);
  while (lr->lr_child) {
    ldap_free_request(ld, lr->lr_child);
  }
  if (lr->lr_parent != ((void *)0)) {
    LDAPRequest * * lrp;
    .-lr->lr_parent->lr_outrefcnt;
    for (lrp = &lr->lr_parent->lr_child; *lrp && *lrp != lr; lrp = &(*lrp)->lr_refnext)
      ;
    if (*lrp == lr) {
      *lrp = lr->lr_refnext;
    }
  }
  ldap_free_request_int(ld, lr);
}

c_fn static int ldap_int_nextref(LDAP * ld, char * * * refsp, int * cntp, void * params) {
  ((void)(sizeof(((refsp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (refsp != ((void *)0)) { } else __assert_fail("refsp != NULL", "request.c", 1081, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((*refsp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (*refsp != ((void *)0)) { } else __assert_fail("*refsp != NULL", "request.c", 1082, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((cntp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (cntp != ((void *)0)) { } else __assert_fail("cntp != NULL", "request.c", 1083, __PRETTY_FUNCTION__); }));
  if (*cntp < -1) {
    *cntp = -1;
    return -1;
  }
  (*cntp)++;
  if ((*refsp)[*cntp] == ((void *)0)) {
    *cntp = -1;
  }
  return 0;
}

c_fn int ldap_chase_v3referrals(LDAP * ld, LDAPRequest * lr, char * * refs, int sref, struct timeval * lend, char * * errstrp, int * hadrefp) {
  char * unfollowed;
  int unfollowedcnt = 0;
  LDAPRequest * origreq;
  LDAPURLDesc * srv = ((void *)0);
  BerElement * ber;
  char * * refarray = ((void *)0);
  LDAPConn * lc;
  int rc;
  int count;
  int i;
  int j;
  int id;
  LDAPreqinfo rinfo;
  LDAP_NEXTREF_PROC * nextref_proc = ld->ldc->ldc_options.ldo_nextref_proc ? ld->ldc->ldc_options.ldo_nextref_proc : ldap_int_nextref;
  ((void)0);
  ((void)0);
  ((void)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_chase_v3referrals\x0a");
  } while (0);
  ld->ld_errno = 0;
  *hadrefp = 0;
  unfollowed = ((void *)0);
  rc = count = 0;
  if ((refs == ((void *)0)) || ((refs)[0] == ((void *)0))) {
    rc = 0;
    goto done;
  }
  if (lr->lr_parentcnt >= ld->ldc->ldc_options.ldo_refhoplimit) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "more than %d referral hops (dropping)\x0a", ld->ldc->ldc_options.ldo_refhoplimit);
    } while (0);
    ld->ld_errno = (-17);
    rc = -1;
    goto done;
  }
  for (origreq = lr; origreq->lr_parent != ((void *)0); origreq = origreq->lr_parent) {
    ;
  }
  refarray = refs;
  refs = ((void *)0);
  i = -1;
  for (nextref_proc(ld, &refarray, &i, ld->ldc->ldc_options.ldo_nextref_params); i != -1; nextref_proc(ld, &refarray, &i, ld->ldc->ldc_options.ldo_nextref_params)) {
    rc = ldap_url_parse_ext(refarray[i], &srv, (4U));
    if (rc != 0) {
      ld->ld_errno = (-9);
      rc = -1;
      goto done;
    }
    if (srv->lud_crit_exts && (rc = ldap_url_check_ext(srv))) {
      ld->ld_errno = (-12);
      rc = -1;
      goto done;
    }
    if ((lc = find_connection(ld, srv, 1)) != ((void *)0)) {
      LDAPRequest * lp;
      int looped = 0;
      ber_len_t len = srv->lud_dn ? strlen(srv->lud_dn) : 0;
      for (lp = origreq; lp; ) {
        if (lp->lr_conn == lc && len == lp->lr_dn.bv_len && len && strncmp(srv->lud_dn, lp->lr_dn.bv_val, len) == 0) {
          looped = 1;
          break;
        }
        if (lp == origreq) {
          lp = lp->lr_child;
        } else {
          lp = lp->lr_refnext;
        }
      }
      if (looped) {
        ldap_free_urllist(srv);
        srv = ((void *)0);
        ld->ld_errno = (-16);
        rc = -1;
        continue;
      }
      if (lc->lconn_rebind_inprogress) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_chase_v3referrals: queue referral \"%s\"\x0a", refarray[i]);
        } while (0);
        if (lc->lconn_rebind_queue == ((void *)0)) {
          lc->lconn_rebind_queue = (LDAPRefreq *)(ber_memalloc_x(((sizeof(LDAPRefreq)) * 2), ((void *)0)));
          if (lc->lconn_rebind_queue == ((void *)0)) {
            ld->ld_errno = (-10);
            rc = -1;
            goto done;
          }
          lc->lconn_rebind_queue[0].lr_origreq = origreq;
          lc->lconn_rebind_queue[0].lr_lr = lr;
          lc->lconn_rebind_queue[0].lr_refarray = refarray;
          lc->lconn_rebind_queue[1].lr_origreq = ((void *)0);
          lc->lconn_rebind_queue[1].lr_lr = ((void *)0);
          lc->lconn_rebind_queue[1].lr_refarray = ((void *)0);
          refarray = ((void *)0);
        } else {
          LDAPRefreq * ptr;
          for (j = 0; lc->lconn_rebind_queue[j].lr_origreq != ((void *)0); j++) {
            ;
          }
          ptr = (LDAPRefreq *)(ber_memrealloc_x((lc->lconn_rebind_queue), ((sizeof(LDAPRefreq)) * (j + 2)), ((void *)0)));
          if (ptr == ((void *)0)) {
            ld->ld_errno = (-10);
            rc = -1;
            goto done;
          }
          lc->lconn_rebind_queue = ptr;
          lc->lconn_rebind_queue[j].lr_origreq = origreq;
          lc->lconn_rebind_queue[j].lr_lr = lr;
          lc->lconn_rebind_queue[j].lr_refarray = refarray;
          lc->lconn_rebind_queue[j + 1].lr_origreq = ((void *)0);
          lc->lconn_rebind_queue[j + 1].lr_lr = ((void *)0);
          lc->lconn_rebind_queue[j + 1].lr_refarray = ((void *)0);
          refarray = ((void *)0);
        }
        rc = 0;
        *hadrefp = 1;
        count = 1;
        goto done;
      }
    }
    if (sref && srv->lud_dn == ((void *)0)) {
      srv->lud_dn = (ber_strdup_x((""), ((void *)0)));
    }
    do {
      ldap_pvt_thread_mutex_lock(&(ld)->ldc->ldc_msgid_mutex);
      (id) = ++(ld)->ldc->ldc_msgid;
      ldap_pvt_thread_mutex_unlock(&(ld)->ldc->ldc_msgid_mutex);
    } while (0);
    ber = re_encode_request(ld, origreq->lr_ber, id, sref, srv, &rinfo.ri_request);
    if (ber == ((void *)0)) {
      ld->ld_errno = (-3);
      rc = -1;
      goto done;
    }
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_chase_v3referral: msgid %d, url \"%s\"\x0a", lr->lr_msgid, refarray[i]);
    } while (0);
    rinfo.ri_msgid = origreq->lr_origid;
    rinfo.ri_url = refarray[i];
    rc = ldap_send_server_request(ld, ber, id, origreq, &srv, ((void *)0), &rinfo, 0, 1, lend);
    if (rc < 0) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "Unable to chase referral \"%s\" (%d: %s)\x0a", refarray[i], ld->ld_errno, ldap_err2string(ld->ld_errno));
      } while (0);
      unfollowedcnt += ldap_append_referral(ld, &unfollowed, refarray[i]);
      ldap_free_urllist(srv);
      srv = ((void *)0);
      ld->ld_errno = 10;
    } else {
      rc = 0;
      ++count;
      *hadrefp = 1;
      if (lc == ((void *)0)) {
        lc = find_connection(ld, srv, 1);
        if (lc == ((void *)0)) {
          ld->ld_errno = 1;
          rc = -1;
          ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
          goto done;
        }
      }
      if (lc->lconn_rebind_queue != ((void *)0)) {
        (ber_memvfree_x((void * *)(refarray), ((void *)0)));
        refarray = ((void *)0);
        ldap_free_urllist(srv);
        srv = ((void *)0);
        for (j = 0; lc->lconn_rebind_queue[j].lr_origreq != ((void *)0); j++)
          ;
        refarray = lc->lconn_rebind_queue[j - 1].lr_refarray;
        origreq = lc->lconn_rebind_queue[j - 1].lr_origreq;
        lr = lc->lconn_rebind_queue[j - 1].lr_lr;
        lc->lconn_rebind_queue[j - 1].lr_origreq = ((void *)0);
        lc->lconn_rebind_queue[j - 1].lr_lr = ((void *)0);
        lc->lconn_rebind_queue[j - 1].lr_refarray = ((void *)0);
        if (j == 1) {
          (ber_memfree_x((lc->lconn_rebind_queue), ((void *)0)));
          lc->lconn_rebind_queue = ((void *)0);
        }
        i = -1;
        continue;
      }
      break;
    }
  }
  done:
  (ber_memvfree_x((void * *)(refarray), ((void *)0)));
  ldap_free_urllist(srv);
  (ber_memfree_x((*errstrp), ((void *)0)));
  if (rc == 0) {
    *errstrp = ((void *)0);
    (ber_memfree_x((unfollowed), ((void *)0)));
    return count;
  } else {
    *errstrp = unfollowed;
    return rc;
  }
}

c_fn int ldap_chase_referrals(LDAP * ld, LDAPRequest * lr, char * * errstrp, int sref, struct timeval * lend, int * hadrefp) {
  int rc;
  int count;
  int id;
  unsigned int len;
  char * p;
  char * ref;
  char * unfollowed;
  LDAPRequest * origreq;
  LDAPURLDesc * srv;
  BerElement * ber;
  LDAPreqinfo rinfo;
  LDAPConn * lc;
  ((void)0);
  ((void)0);
  ((void)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_chase_referrals\x0a");
  } while (0);
  ld->ld_errno = 0;
  *hadrefp = 0;
  if (*errstrp == ((void *)0)) {
    return (0);
  }
  len = strlen(*errstrp);
  for (p = *errstrp; len >= ((sizeof(("Referral:\x0a"))) - 1); ++p, .-len) {
    if (strncasecmp(p, "Referral:\x0a", ((sizeof(("Referral:\x0a"))) - 1)) == 0) {
      *p = '\x00';
      p += ((sizeof(("Referral:\x0a"))) - 1);
      break;
    }
  }
  if (len < ((sizeof(("Referral:\x0a"))) - 1)) {
    return (0);
  }
  if (lr->lr_parentcnt >= ld->ldc->ldc_options.ldo_refhoplimit) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "more than %d referral hops (dropping)\x0a", ld->ldc->ldc_options.ldo_refhoplimit);
    } while (0);
    return (0);
  }
  for (origreq = lr; origreq->lr_parent != ((void *)0); origreq = origreq->lr_parent) {
    ;
  }
  unfollowed = ((void *)0);
  rc = count = 0;
  for (ref = p; rc == 0 && ref != ((void *)0); ref = p) {
    p = strchr(ref, '\x0a');
    if (p != ((void *)0)) {
      *p++ = '\x00';
    }
    rc = ldap_url_parse_ext(ref, &srv, (4U));
    if (rc != 0) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ignoring %s referral <%s>\x0a", ref, rc == 3 ? "unknown" : "incorrect");
      } while (0);
      rc = ldap_append_referral(ld, &unfollowed, ref);
      *hadrefp = 1;
      continue;
    }
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "chasing LDAP referral: <%s>\x0a", ref);
    } while (0);
    *hadrefp = 1;
    if ((lc = find_connection(ld, srv, 1)) != ((void *)0)) {
      LDAPRequest * lp;
      int looped = 0;
      ber_len_t len = srv->lud_dn ? strlen(srv->lud_dn) : 0;
      for (lp = lr; lp; lp = lp->lr_parent) {
        if (lp->lr_conn == lc && len == lp->lr_dn.bv_len) {
          if (len && strncmp(srv->lud_dn, lp->lr_dn.bv_val, len))
            continue;
          looped = 1;
          break;
        }
      }
      if (looped) {
        ldap_free_urllist(srv);
        ld->ld_errno = (-16);
        rc = -1;
        continue;
      }
    }
    do {
      ldap_pvt_thread_mutex_lock(&(ld)->ldc->ldc_msgid_mutex);
      (id) = ++(ld)->ldc->ldc_msgid;
      ldap_pvt_thread_mutex_unlock(&(ld)->ldc->ldc_msgid_mutex);
    } while (0);
    ber = re_encode_request(ld, origreq->lr_ber, id, sref, srv, &rinfo.ri_request);
    if (ber == ((void *)0)) {
      ldap_free_urllist(srv);
      return -1;
    }
    rinfo.ri_url = (ber_strdup_x((ref), ((void *)0)));
    rinfo.ri_msgid = origreq->lr_origid;
    rc = ldap_send_server_request(ld, ber, id, lr, &srv, ((void *)0), &rinfo, 0, 1, lend);
    (ber_memfree_x((rinfo.ri_url), ((void *)0)));
    if (rc >= 0) {
      ++count;
    } else {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "Unable to chase referral \"%s\" (%d: %s)\x0a", ref, ld->ld_errno, ldap_err2string(ld->ld_errno));
      } while (0);
      rc = ldap_append_referral(ld, &unfollowed, ref);
    }
    ldap_free_urllist(srv);
  }
  (ber_memfree_x((*errstrp), ((void *)0)));
  *errstrp = unfollowed;
  return ((rc == 0) ? count : rc);
}

c_fn int ldap_append_referral(LDAP * ld, char * * referralsp, char * s) {
  int first;
  if (*referralsp == ((void *)0)) {
    first = 1;
    *referralsp = (char *)(ber_memalloc_x((strlen(s) + ((sizeof(("Referral:\x0a"))) - 1) + 1), ((void *)0)));
  } else {
    first = 0;
    *referralsp = (char *)(ber_memrealloc_x((*referralsp), (strlen(*referralsp) + strlen(s) + 2), ((void *)0)));
  }
  if (*referralsp == ((void *)0)) {
    ld->ld_errno = (-10);
    return (-1);
  }
  if (first) {
    strcpy(*referralsp, "Referral:\x0a");
  } else {
    strcat(*referralsp, "\x0a");
  }
  strcat(*referralsp, s);
  return (0);
}

c_fn static BerElement * re_encode_request(LDAP * ld, BerElement * origber, ber_int_t msgid, int sref, LDAPURLDesc * srv, int * type) {
  ber_int_t along;
  ber_tag_t tag;
  ber_tag_t rtag;
  ber_int_t ver;
  ber_int_t scope;
  int rc;
  BerElement tmpber;
  BerElement * ber;
  struct berval dn;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "re_encode_request: new msgid %ld, new dn <%s>\x0a", (long)msgid, (srv == ((void *)0) || srv->lud_dn == ((void *)0)) ? "NONE" : srv->lud_dn);
  } while (0);
  tmpber = *origber;
  rtag = ber_scanf(&tmpber, "{it", &along, &tag);
  if (rtag == ((ber_tag_t)-1)) {
    ld->ld_errno = (-4);
    return (((void *)0));
  }
  ((void)(sizeof(((tag != 0) ? 1 : 0))), __c_stmt_expr({ if (tag != 0) { } else __assert_fail("tag != 0", "request.c", 1601, __PRETTY_FUNCTION__); }));
  if (tag == ((ber_tag_t)96U)) {
    rtag = ber_scanf(&tmpber, "{im", &ver, &dn);
  } else
    if (tag == ((ber_tag_t)74U)) {
      rtag = ber_scanf(&tmpber, "m", &dn);
    } else
      if (tag == ((ber_tag_t)99U)) {
        rtag = ber_scanf(&tmpber, "{me", &dn, &scope);
        if (srv->lud_scope != ((ber_int_t)-1)) {
          scope = srv->lud_scope;
        } else
          if (sref) {
            switch (scope) {
            default:
            case ((ber_int_t)0):
            case ((ber_int_t)1):
              scope = ((ber_int_t)0);
            break;
            case ((ber_int_t)2):
            case ((ber_int_t)3):
              scope = ((ber_int_t)2);
            break;
            }
          }
      } else {
        rtag = ber_scanf(&tmpber, "{m", &dn);
      }
  if (rtag == ((ber_tag_t)-1)) {
    ld->ld_errno = (-4);
    return ((void *)0);
  }
  dn.bv_val[dn.bv_len] = tmpber.ber_tag;
  if ((ber = ldap_alloc_ber_with_options(ld)) == ((void *)0)) {
    return ((void *)0);
  }
  if (srv->lud_dn) {
    ber_str2bv(srv->lud_dn, 0, 0, &dn);
  }
  if (tag == ((ber_tag_t)96U)) {
    rc = ber_printf(ber, "{it{iO", msgid, tag, ver, &dn);
  } else
    if (tag == ((ber_tag_t)74U)) {
      rc = ber_printf(ber, "{itON}", msgid, tag, &dn);
    } else
      if (tag == ((ber_tag_t)99U)) {
        rc = ber_printf(ber, "{it{Oe", msgid, tag, &dn, scope);
      } else {
        rc = ber_printf(ber, "{it{O", msgid, tag, &dn);
      }
  if (rc == -1) {
    ld->ld_errno = (-3);
    ber_free(ber, 1);
    return ((void *)0);
  }
  if (tag != ((ber_tag_t)74U) && (ber_write(ber, tmpber.ber_ptr, (tmpber.ber_end - tmpber.ber_ptr), 0) != (tmpber.ber_end - tmpber.ber_ptr) || ber_printf(ber, "N}N}") == -1)) {
    ld->ld_errno = (-3);
    ber_free(ber, 1);
    return ((void *)0);
  }
  if ((((&ldap_int_global_options))->ldo_debug) & 2) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "re_encode_request new request is:\x0a");
    } while (0);
    ber_log_dump(16, (((&ldap_int_global_options))->ldo_debug), ber, 0);
  }
  *type = tag;
  return ber;
}

c_fn LDAPRequest * ldap_find_request_by_msgid(LDAP * ld, ber_int_t msgid) {
  LDAPRequest * lr;
  LDAPRequest needle = {
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, { 0 }, 0, 0,
    0, 0, 0
  };
  needle.lr_msgid = msgid;
  lr = ldap_tavl_find(ld->ldc->ldc_requests, &needle, ldap_req_cmp);
  if (lr != ((void *)0) && lr->lr_status != 0) {
    ((void)(sizeof(((lr->lr_refcnt >= 0) ? 1 : 0))), __c_stmt_expr({ if (lr->lr_refcnt >= 0) { } else __assert_fail("lr->lr_refcnt >= 0", "request.c", 1707, __PRETTY_FUNCTION__); }));
    lr->lr_refcnt++;
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_find_request_by_msgid: msgid %d, lr %p lr->lr_refcnt = %d\x0a", msgid, (void *)lr, lr->lr_refcnt);
    } while (0);
    return lr;
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_find_request_by_msgid: msgid %d, lr %p\x0a", msgid, (void *)lr);
  } while (0);
  return ((void *)0);
}

c_fn void ldap_return_request(LDAP * ld, LDAPRequest * lrx, int freeit) {
  LDAPRequest * lr;
  lr = ldap_tavl_find(ld->ldc->ldc_requests, lrx, ldap_req_cmp);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_return_request: lrx %p, lr %p\x0a", (void *)lrx, (void *)lr);
  } while (0);
  if (lr) {
    ((void)(sizeof(((lr == lrx) ? 1 : 0))), __c_stmt_expr({ if (lr == lrx) { } else __assert_fail("lr == lrx", "request.c", 1730, __PRETTY_FUNCTION__); }));
    if (lr->lr_refcnt > 0) {
      lr->lr_refcnt.-;
    } else
      if (lr->lr_refcnt < 0) {
        lr->lr_refcnt++;
        if (lr->lr_refcnt == 0) {
          lr = ((void *)0);
        }
      }
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_return_request: lrx->lr_msgid %d, lrx->lr_refcnt is now %d, lr is %s present\x0a", lrx->lr_msgid, lrx->lr_refcnt, lr ? "still" : "not");
  } while (0);
  if (lr == ((void *)0)) {
    ldap_free_request_int(ld, lrx);
  } else
    if (freeit) {
      ldap_free_request(ld, lrx);
    }
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Request
