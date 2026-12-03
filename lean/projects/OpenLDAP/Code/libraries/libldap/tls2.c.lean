import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Tls2

open C99

c_tu_begin sourceTU "libraries/libldap/tls2.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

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

c_proto extern ber_tag_t ber_peek_tag(BerElement * ber, ber_len_t * len);

c_proto extern ber_tag_t ber_get_stringbv(BerElement * ber, struct berval * bv, int options);

c_proto extern ber_tag_t ber_first_element(BerElement * ber, ber_len_t * len, char * * last);

c_proto extern ber_tag_t ber_next_element(BerElement * ber, ber_len_t * len, const char * last);

c_proto extern int ber_decode_oid(struct berval * in, struct berval * out);

c_proto extern ber_slen_t ber_skip_data(BerElement * ber, ber_len_t len);

c_proto extern void ber_init2(BerElement * ber, struct berval * bv, int options);

c_proto extern int ber_sockbuf_add_io(Sockbuf * sb, Sockbuf_IO * sbio, int layer, void * arg);

c_proto extern int ber_sockbuf_remove_io(Sockbuf * sb, Sockbuf_IO * sbio, int layer);

c_proto extern int ber_sockbuf_ctrl(Sockbuf * sb, int opt, void * arg);

c_global extern Sockbuf_IO ber_sockbuf_io_debug;

c_proto extern void ber_bvfree(struct berval * bv);

c_proto extern struct berval * ber_dupbv(struct berval * dst, struct berval * src);

c_union lber_berelement_u {
  char buffer[256];
  int ialign;
  long lalign;
  float falign;
  double dalign;
  char * palign;
};

c_typedef union lber_berelement_u BerElementBuffer;

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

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

c_proto extern void ber_rewind(BerElement * arg0);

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

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

c_proto extern int ldap_extended_operation(LDAP * ld, const char * reqoid, struct berval * reqdata, LDAPControl * * serverctrls, LDAPControl * * clientctrls, int * msgidp);

c_proto extern int ldap_extended_operation_s(LDAP * ld, const char * reqoid, struct berval * reqdata, LDAPControl * * serverctrls, LDAPControl * * clientctrls, char * * retoidp, struct berval * * retdatap);

c_proto extern int ldap_tls_inplace(LDAP * ld);

c_proto extern int ldap_start_tls(LDAP * ld, LDAPControl * * serverctrls, LDAPControl * * clientctrls, int * msgidp);

c_proto extern int ldap_install_tls(LDAP * ld);

c_proto extern int ldap_start_tls_s(LDAP * ld, LDAPControl * * serverctrls, LDAPControl * * clientctrls);

c_struct ldap_ava {
  struct berval la_attr;
  struct berval la_value;
  unsigned int la_flags;
  void * la_private;
};

c_typedef struct ldap_ava LDAPAVA;

c_typedef LDAPAVA * * LDAPRDN;

c_typedef LDAPRDN * LDAPDN;

c_typedef_fn int LDAPDN_rewrite_func(LDAPDN, unsigned int, void *);

c_proto extern int ldap_X509dn2bv(void * x509_name, struct berval * dn, LDAPDN_rewrite_func * func, unsigned int flags);

c_proto extern int ldap_dn2bv_x(LDAPDN dn, struct berval * bv, unsigned int flags, void * ctx);

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_proto extern int ldap_pvt_tls_config(struct ldap * ld, int option, const char * arg);

c_proto extern int ldap_pvt_tls_get_option(struct ldap * ld, int option, void * arg);

c_proto extern int ldap_pvt_tls_set_option(struct ldap * ld, int option, void * arg);

c_proto extern void ldap_pvt_tls_destroy(void);

c_proto extern int ldap_pvt_tls_init(int do_threads);

c_proto extern int ldap_pvt_tls_init_def_ctx(int is_server);

c_proto extern int ldap_pvt_tls_accept(Sockbuf * sb, void * ctx_arg);

c_proto extern int ldap_pvt_tls_connect(struct ldap * ld, Sockbuf * sb, const char * host);

c_proto extern int ldap_pvt_tls_inplace(Sockbuf * sb);

c_proto extern void * ldap_pvt_tls_sb_ctx(Sockbuf * sb);

c_proto extern void ldap_pvt_tls_ctx_free(void * arg0);

c_typedef_fn int LDAPDN_rewrite_dummy(void *, unsigned int);

c_typedef_fn int LDAP_TLS_CONNECT_CB(struct ldap *, void *, void *, void *);

c_proto extern int ldap_pvt_tls_get_my_dn(void * ctx, struct berval * dn, LDAPDN_rewrite_dummy * func, unsigned int flags);

c_proto extern int ldap_pvt_tls_get_peer_dn(void * ctx, struct berval * dn, LDAPDN_rewrite_dummy * func, unsigned int flags);

c_proto extern int ldap_pvt_tls_get_strength(void * ctx);

c_proto extern int ldap_pvt_tls_get_unique(void * ctx, struct berval * buf, int is_server);

c_proto extern int ldap_pvt_tls_get_endpoint(void * ctx, struct berval * buf, int is_server);

c_proto extern const char * ldap_pvt_tls_get_version(void * ctx);

c_proto extern const char * ldap_pvt_tls_get_cipher(void * ctx);

c_proto extern int ldap_ucs_to_utf8s(struct berval * ucs, int csize, struct berval * utf8s);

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

c_proto extern int ldap_int_decode_b64_inplace(struct berval * value);

c_global extern struct ldapoptions ldap_int_global_options;

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_proto extern int ldap_int_poll(LDAP * ld, ber_socket_t s, struct timeval * tvp, int wr);

c_proto extern int ldap_int_tls_start(LDAP * ld, LDAPConn * conn, LDAPURLDesc * srv);

c_proto extern void ldap_int_tls_destroy(struct ldapoptions * lo);

c_proto extern char * * ldap_value_dup(char *const * vals);

c_fwd struct tls_impl;

c_fwd struct tls_ctx;

c_fwd struct tls_session;

c_typedef struct tls_ctx tls_ctx;

c_typedef struct tls_session tls_session;

c_typedef_fn int TI_tls_init(void);

c_typedef_fn void TI_tls_destroy(void);

c_typedef_fn tls_ctx * TI_ctx_new(struct ldapoptions *);

c_typedef_fn void TI_ctx_ref(tls_ctx *);

c_typedef_fn void TI_ctx_free(tls_ctx *);

c_typedef_fn int TI_ctx_init(struct ldapoptions *, struct ldaptls *, int, char *);

c_typedef_fn tls_session * TI_session_new(tls_ctx *, int);

c_typedef_fn int TI_session_connect(LDAP *, tls_session *, const char *);

c_typedef_fn int TI_session_accept(tls_session *);

c_typedef_fn int TI_session_upflags(Sockbuf *, tls_session *, int);

c_typedef_fn char * TI_session_errmsg(tls_session *, int, char *, size_t);

c_typedef_fn int TI_session_dn(tls_session *, struct berval *);

c_typedef_fn int TI_session_chkhost(LDAP *, tls_session *, const char *);

c_typedef_fn int TI_session_strength(tls_session *);

c_typedef_fn int TI_session_unique(tls_session *, struct berval *, int);

c_typedef_fn int TI_session_endpoint(tls_session *, struct berval *, int);

c_typedef_fn const char * TI_session_name(tls_session *);

c_typedef_fn int TI_session_peercert(tls_session *, struct berval *);

c_typedef_fn int TI_session_pinning(LDAP *, tls_session *, char *, struct berval *);

c_typedef_fn void TI_thr_init(void);

c_struct tls_impl {
  const char * ti_name;
  TI_tls_init * ti_tls_init;
  TI_tls_destroy * ti_tls_destroy;
  TI_ctx_new * ti_ctx_new;
  TI_ctx_ref * ti_ctx_ref;
  TI_ctx_free * ti_ctx_free;
  TI_ctx_init * ti_ctx_init;
  TI_session_new * ti_session_new;
  TI_session_connect * ti_session_connect;
  TI_session_accept * ti_session_accept;
  TI_session_upflags * ti_session_upflags;
  TI_session_errmsg * ti_session_errmsg;
  TI_session_dn * ti_session_my_dn;
  TI_session_dn * ti_session_peer_dn;
  TI_session_chkhost * ti_session_chkhost;
  TI_session_strength * ti_session_strength;
  TI_session_unique * ti_session_unique;
  TI_session_endpoint * ti_session_endpoint;
  TI_session_name * ti_session_version;
  TI_session_name * ti_session_cipher;
  TI_session_peercert * ti_session_peercert;
  TI_session_pinning * ti_session_pinning;
  Sockbuf_IO * ti_sbio;
  TI_thr_init * ti_thr_init;
  int ti_inited;
};

c_typedef struct tls_impl tls_impl;

c_global extern tls_impl ldap_int_tls_impl;

c_global static tls_impl * tls_imp = &ldap_int_tls_impl;

c_struct oid_name {
  struct berval oid;
  struct berval name;
};

c_typedef struct oid_name oid_name;

c_global static const oid_name oids[16] = {
  { { ((sizeof(("2.5.4.3"))) - 1), (char *)("2.5.4.3") }, { ((sizeof(("cn"))) - 1), (char *)("cn") } }, { { ((sizeof(("2.5.4.4"))) - 1), (char *)("2.5.4.4") }, { ((sizeof(("sn"))) - 1), (char *)("sn") } }, { { ((sizeof(("2.5.4.6"))) - 1), (char *)("2.5.4.6") }, { ((sizeof(("c"))) - 1), (char *)("c") } }, { { ((sizeof(("2.5.4.7"))) - 1), (char *)("2.5.4.7") }, { ((sizeof(("l"))) - 1), (char *)("l") } }, { { ((sizeof(("2.5.4.8"))) - 1), (char *)("2.5.4.8") }, { ((sizeof(("st"))) - 1), (char *)("st") } }, { { ((sizeof(("2.5.4.10"))) - 1), (char *)("2.5.4.10") }, { ((sizeof(("o"))) - 1), (char *)("o") } }, { { ((sizeof(("2.5.4.11"))) - 1), (char *)("2.5.4.11") }, { ((sizeof(("ou"))) - 1), (char *)("ou") } }, { { ((sizeof(("2.5.4.12"))) - 1), (char *)("2.5.4.12") }, { ((sizeof(("title"))) - 1), (char *)("title") } },
  { { ((sizeof(("2.5.4.41"))) - 1), (char *)("2.5.4.41") }, { ((sizeof(("name"))) - 1), (char *)("name") } }, { { ((sizeof(("2.5.4.42"))) - 1), (char *)("2.5.4.42") }, { ((sizeof(("givenName"))) - 1), (char *)("givenName") } }, { { ((sizeof(("2.5.4.43"))) - 1), (char *)("2.5.4.43") }, { ((sizeof(("initials"))) - 1), (char *)("initials") } }, { { ((sizeof(("2.5.4.44"))) - 1), (char *)("2.5.4.44") }, { ((sizeof(("generationQualifier"))) - 1), (char *)("generationQualifier") } }, { { ((sizeof(("2.5.4.46"))) - 1), (char *)("2.5.4.46") }, { ((sizeof(("dnQualifier"))) - 1), (char *)("dnQualifier") } }, { { ((sizeof(("1.2.840.113549.1.9.1"))) - 1), (char *)("1.2.840.113549.1.9.1") }, { ((sizeof(("email"))) - 1), (char *)("email") } }, { { ((sizeof(("0.9.2342.19200300.100.1.25"))) - 1), (char *)("0.9.2342.19200300.100.1.25") }, { ((sizeof(("dc"))) - 1), (char *)("dc") } }, { { 0L, ((void *)0) }, { 0L, ((void *)0) } }
};

c_proto extern int ldap_pvt_tls_check_hostname(LDAP * ld, void * s, const char * name_in);

c_proto extern int ldap_pvt_tls_get_peercert(void * s, struct berval * der);

c_fn void ldap_pvt_tls_ctx_free(void * c) {
  if (!c)
    return;
  tls_imp->ti_ctx_free(c);
}

c_fn static void tls_ctx_ref(tls_ctx * ctx) {
  if (!ctx)
    return;
  tls_imp->ti_ctx_ref(ctx);
}

c_global static ldap_pvt_thread_mutex_t tls_def_ctx_mutex;

c_fn void ldap_int_tls_destroy(struct ldapoptions * lo) {
  if (lo->ldo_tls_ctx) {
    ldap_pvt_tls_ctx_free(lo->ldo_tls_ctx);
    lo->ldo_tls_ctx = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_certfile) {
    (ber_memfree_x((lo->ldo_tls_info.lt_certfile), ((void *)0)));
    lo->ldo_tls_info.lt_certfile = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_keyfile) {
    (ber_memfree_x((lo->ldo_tls_info.lt_keyfile), ((void *)0)));
    lo->ldo_tls_info.lt_keyfile = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_dhfile) {
    (ber_memfree_x((lo->ldo_tls_info.lt_dhfile), ((void *)0)));
    lo->ldo_tls_info.lt_dhfile = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_ecname) {
    (ber_memfree_x((lo->ldo_tls_info.lt_ecname), ((void *)0)));
    lo->ldo_tls_info.lt_ecname = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_cacertfile) {
    (ber_memfree_x((lo->ldo_tls_info.lt_cacertfile), ((void *)0)));
    lo->ldo_tls_info.lt_cacertfile = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_cacertdir) {
    (ber_memfree_x((lo->ldo_tls_info.lt_cacertdir), ((void *)0)));
    lo->ldo_tls_info.lt_cacertdir = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_ciphersuite) {
    (ber_memfree_x((lo->ldo_tls_info.lt_ciphersuite), ((void *)0)));
    lo->ldo_tls_info.lt_ciphersuite = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_crlfile) {
    (ber_memfree_x((lo->ldo_tls_info.lt_crlfile), ((void *)0)));
    lo->ldo_tls_info.lt_crlfile = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_randfile) {
    (ber_memfree_x((lo->ldo_tls_info.lt_randfile), ((void *)0)));
    lo->ldo_tls_info.lt_randfile = ((void *)0);
  }
  if (!((&lo->ldo_tls_info.lt_cacert)->bv_val == ((void *)0))) {
    (ber_memfree_x((lo->ldo_tls_info.lt_cacert.bv_val), ((void *)0)));
    do {
      (&lo->ldo_tls_info.lt_cacert)->bv_len = 0;
      (&lo->ldo_tls_info.lt_cacert)->bv_val = ((void *)0);
    } while (0);
  }
  if (!((&lo->ldo_tls_info.lt_cert)->bv_val == ((void *)0))) {
    (ber_memfree_x((lo->ldo_tls_info.lt_cert.bv_val), ((void *)0)));
    do {
      (&lo->ldo_tls_info.lt_cert)->bv_len = 0;
      (&lo->ldo_tls_info.lt_cert)->bv_val = ((void *)0);
    } while (0);
  }
  if (!((&lo->ldo_tls_info.lt_key)->bv_val == ((void *)0))) {
    (ber_memfree_x((lo->ldo_tls_info.lt_key.bv_val), ((void *)0)));
    do {
      (&lo->ldo_tls_info.lt_key)->bv_len = 0;
      (&lo->ldo_tls_info.lt_key)->bv_val = ((void *)0);
    } while (0);
  }
  if (lo->ldo_tls_info.lt_uris) {
    (ber_memvfree_x((void * *)(lo->ldo_tls_info.lt_uris), ((void *)0)));
    lo->ldo_tls_info.lt_uris = ((void *)0);
  }
  if (lo->ldo_tls_info.lt_cacerturis) {
    (ber_memvfree_x((void * *)(lo->ldo_tls_info.lt_cacerturis), ((void *)0)));
    lo->ldo_tls_info.lt_cacerturis = ((void *)0);
  }
  if (lo->ldo_tls_pin_hashalg) {
    (ber_memfree_x((lo->ldo_tls_pin_hashalg), ((void *)0)));
    lo->ldo_tls_pin_hashalg = ((void *)0);
  } else {
    (ber_memfree_x((lo->ldo_tls_pin.bv_val), ((void *)0)));
  }
  do {
    (&lo->ldo_tls_pin)->bv_len = 0;
    (&lo->ldo_tls_pin)->bv_val = ((void *)0);
  } while (0);
}

c_fn void ldap_pvt_tls_destroy(void) {
  struct ldapoptions * lo = (&ldap_int_global_options);
  ldap_int_tls_destroy(lo);
  tls_imp->ti_tls_destroy();
}

c_fn static int tls_init(tls_impl * impl, int do_threads) {
  static int tls_initialized = 0;
  if (!tls_initialized++) {
    ldap_pvt_thread_mutex_init(&tls_def_ctx_mutex);
  }
  if (impl->ti_inited++)
    return 0;
  if (do_threads) {
    impl->ti_thr_init();
  }
  return impl->ti_tls_init();
}

c_fn int ldap_pvt_tls_init(int do_threads) {
  return tls_init(tls_imp, do_threads);
}

c_fn static int ldap_int_tls_init_ctx(struct ldapoptions * lo, int is_server, char * errmsg) {
  int rc = 0;
  tls_impl * ti = tls_imp;
  struct ldaptls lts = lo->ldo_tls_info;
  if (lo->ldo_tls_ctx)
    return 0;
  tls_init(ti, 0);
  if (is_server && !lts.lt_certfile && !lts.lt_keyfile && !lts.lt_cacertfile && !lts.lt_cacertdir && !lts.lt_cacert.bv_val && !lts.lt_cert.bv_val && !lts.lt_key.bv_val) {
    return (-12);
  }
  lo->ldo_tls_ctx = ti->ti_ctx_new(lo);
  if (lo->ldo_tls_ctx == ((void *)0)) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "TLS: could not allocate default ctx.\x0a");
    } while (0);
    rc = -1;
    goto error_exit;
  }
  rc = ti->ti_ctx_init(lo, &lts, is_server, errmsg);
  error_exit:
  if (rc < 0 && lo->ldo_tls_ctx != ((void *)0)) {
    ldap_pvt_tls_ctx_free(lo->ldo_tls_ctx);
    lo->ldo_tls_ctx = ((void *)0);
  }
  return rc;
}

c_fn int ldap_pvt_tls_init_def_ctx(int is_server) {
  struct ldapoptions * lo = (&ldap_int_global_options);
  char errmsg[256];
  int rc;
  errmsg[0] = 0;
  ldap_pvt_thread_mutex_lock(&tls_def_ctx_mutex);
  rc = ldap_int_tls_init_ctx(lo, is_server, errmsg);
  ldap_pvt_thread_mutex_unlock(&tls_def_ctx_mutex);
  if (rc) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "TLS: init_def_ctx: %s.\x0a", errmsg);
    } while (0);
  }
  return rc;
}

c_fn static tls_session * alloc_handle(void * ctx_arg, int is_server) {
  tls_ctx * ctx;
  tls_session * ssl;
  if (ctx_arg) {
    ctx = ctx_arg;
  } else {
    struct ldapoptions * lo = (&ldap_int_global_options);
    if (ldap_pvt_tls_init_def_ctx(is_server) < 0)
      return ((void *)0);
    ctx = lo->ldo_tls_ctx;
  }
  ssl = tls_imp->ti_session_new(ctx, is_server);
  if (ssl == ((void *)0)) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "TLS: can't create ssl handle.\x0a");
    } while (0);
    return ((void *)0);
  }
  return ssl;
}

c_fn static int update_flags(Sockbuf * sb, tls_session * ssl, int rc) {
  sb->sb_trans_needs_read = 0;
  sb->sb_trans_needs_write = 0;
  return tls_imp->ti_session_upflags(sb, ssl, rc);
}

c_fn static int ldap_int_tls_connect(LDAP * ld, LDAPConn * conn, const char * host) {
  Sockbuf * sb = conn->lconn_sb;
  int err;
  tls_session * ssl = ((void *)0);
  const char * sni = host;
  if (ber_sockbuf_ctrl(sb, 3, (void *)tls_imp->ti_sbio)) {
    ber_sockbuf_ctrl(sb, 7, (void *)&ssl);
  } else {
    struct ldapoptions * lo;
    tls_ctx * ctx;
    ctx = ld->ldc->ldc_options.ldo_tls_ctx;
    ssl = alloc_handle(ctx, 0);
    if (ssl == ((void *)0))
      return -1;
    ber_sockbuf_add_io(sb, &ber_sockbuf_io_debug, 20, (void *)"tls_");
    ber_sockbuf_add_io(sb, tls_imp->ti_sbio, 20, (void *)ssl);
    lo = (&ldap_int_global_options);
    if (ctx == ((void *)0)) {
      ctx = lo->ldo_tls_ctx;
      ld->ldc->ldc_options.ldo_tls_ctx = ctx;
      tls_ctx_ref(ctx);
    }
    if (ld->ldc->ldc_options.ldo_tls_connect_cb)
      ld->ldc->ldc_options.ldo_tls_connect_cb(ld, ssl, ctx, ld->ldc->ldc_options.ldo_tls_connect_arg);
    if (lo && lo->ldo_tls_connect_cb && lo->ldo_tls_connect_cb != ld->ldc->ldc_options.ldo_tls_connect_cb)
      lo->ldo_tls_connect_cb(ld, ssl, ctx, lo->ldo_tls_connect_arg);
    conn->lconn_status = 4;
  }
  {
    int numeric = 1;
    unsigned char * c;
    for (c = (unsigned char *)sni; *c; c++) {
      if (*c == ':')
        break;
      if (*c == '.')
        continue;
      if (!((*__ctype_b_loc())[(int)((*c))] & (unsigned short)_ISdigit)) {
        numeric = 0;
        break;
      }
    }
    if (numeric)
      sni = ((void *)0);
  }
  err = tls_imp->ti_session_connect(ld, ssl, sni);
  if (err == 0) {
    err = ldap_pvt_tls_check_hostname(ld, ssl, host);
  }
  if (err < 0) {
    char buf[256];
    char * msg;
    if (update_flags(sb, ssl, err)) {
      return 1;
    }
    msg = tls_imp->ti_session_errmsg(ssl, err, buf, (sizeof((buf))));
    if (msg) {
      if (ld->ld_error) {
        (ber_memfree_x((ld->ld_error), ((void *)0)));
      }
      ld->ld_error = (ber_strdup_x((msg), ((void *)0)));
    }
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "TLS: can't connect: %s.\x0a", ld->ld_error ? ld->ld_error : "");
    } while (0);
    ber_sockbuf_remove_io(sb, tls_imp->ti_sbio, 20);
    ber_sockbuf_remove_io(sb, &ber_sockbuf_io_debug, 20);
    conn->lconn_status = 3;
    return -1;
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (8)))
      ldap_log_printf(((void *)0), (8), "TLS: session established tls_proto=%s tls_cipher=%s\x0a", ldap_pvt_tls_get_version(ssl), ldap_pvt_tls_get_cipher(ssl));
  } while (0);
  conn->lconn_status = 3;
  return 0;
}

c_fn int ldap_pvt_tls_connect(LDAP * ld, Sockbuf * sb, const char * host) {
  LDAPConn conn = {
    sb, 0, 0, 0, 0, 0, 0, 0,
    0, 0
  };
  return ldap_int_tls_connect(ld, &conn, host);
}

c_fn int ldap_pvt_tls_accept(Sockbuf * sb, void * ctx_arg) {
  int err;
  tls_session * ssl = ((void *)0);
  if (ber_sockbuf_ctrl(sb, 3, (void *)tls_imp->ti_sbio)) {
    ber_sockbuf_ctrl(sb, 7, (void *)&ssl);
  } else {
    ssl = alloc_handle(ctx_arg, 1);
    if (ssl == ((void *)0))
      return -1;
    ber_sockbuf_add_io(sb, &ber_sockbuf_io_debug, 20, (void *)"tls_");
    ber_sockbuf_add_io(sb, tls_imp->ti_sbio, 20, (void *)ssl);
  }
  err = tls_imp->ti_session_accept(ssl);
  if (err < 0) {
    if (update_flags(sb, ssl, err))
      return 1;
    if (((((&ldap_int_global_options))->ldo_debug) & (-1))) {
      char buf[256];
      char * msg;
      msg = tls_imp->ti_session_errmsg(ssl, err, buf, (sizeof((buf))));
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: can't accept: %s.\x0a", msg ? msg : "(unknown)");
      } while (0);
    }
    ber_sockbuf_remove_io(sb, tls_imp->ti_sbio, 20);
    ber_sockbuf_remove_io(sb, &ber_sockbuf_io_debug, 20);
    return -1;
  }
  return 0;
}

c_fn int ldap_pvt_tls_inplace(Sockbuf * sb) {
  return ber_sockbuf_ctrl(sb, 3, (void *)tls_imp->ti_sbio) ? 1 : 0;
}

c_fn int ldap_tls_inplace(LDAP * ld) {
  Sockbuf * sb = ((void *)0);
  LDAPConn * lc = ld->ldc->ldc_defconn;
  if (lc && lc->lconn_sb) {
    sb = ld->ldc->ldc_defconn->lconn_sb;
  } else
    if (ld->ldc->ldc_sb) {
      sb = ld->ldc->ldc_sb;
    } else {
      return 0;
    }
  if (lc && lc->lconn_status == 4) {
    return 0;
  }
  return ldap_pvt_tls_inplace(sb);
}

c_fn int ldap_pvt_tls_get_peer_dn(void * s, struct berval * dn, LDAPDN_rewrite_dummy * func, unsigned int flags) {
  tls_session * session = s;
  struct berval bvdn;
  int rc;
  rc = tls_imp->ti_session_peer_dn(session, &bvdn);
  if (rc)
    return rc;
  rc = ldap_X509dn2bv(&bvdn, dn, (LDAPDN_rewrite_func *)func, flags);
  return rc;
}

c_fn int ldap_pvt_tls_check_hostname(LDAP * ld, void * s, const char * name_in) {
  tls_session * session = s;
  if (ld->ldc->ldc_options.ldo_tls_require_cert != 0 && ld->ldc->ldc_options.ldo_tls_require_cert != 3) {
    ld->ld_errno = tls_imp->ti_session_chkhost(ld, session, name_in);
    if (ld->ld_errno != 0) {
      return ld->ld_errno;
    }
  }
  if (!((&ld->ldc->ldc_options.ldo_tls_pin)->bv_val == ((void *)0))) {
    ld->ld_errno = tls_imp->ti_session_pinning(ld, s, ld->ldc->ldc_options.ldo_tls_pin_hashalg, &ld->ldc->ldc_options.ldo_tls_pin);
    if (ld->ld_errno != 0) {
      return ld->ld_errno;
    }
  }
  return 0;
}

c_fn int ldap_pvt_tls_config(LDAP * ld, int option, const char * arg) {
  int i;
  switch (option) {
  case 24578:
  case 24579:
  case 24580:
  case 24581:
  case 24585:
  case 24584:
  case 24590:
  case 24601:
  case 24594:
  case 24592:
    return ldap_pvt_tls_set_option(ld, option, (void *)arg);
  case 24582:
  case 24602:
  case 24576:
    i = -1;
  if (strcasecmp(arg, "never") == 0) {
    i = 0;
  } else
    if (strcasecmp(arg, "demand") == 0) {
      i = 2;
    } else
      if (strcasecmp(arg, "allow") == 0) {
        i = 3;
      } else
        if (strcasecmp(arg, "try") == 0) {
          i = 4;
        } else
          if ((strcasecmp(arg, "hard") == 0) || (strcasecmp(arg, "on") == 0) || (strcasecmp(arg, "yes") == 0) || (strcasecmp(arg, "true") == 0)) {
            i = 1;
          }
  if (i >= 0) {
    return ldap_pvt_tls_set_option(ld, option, &i);
  }
  return -1;
  case 24603:
  case 24583:
    {
      char * next;
      long l;
      l = strtol(arg, &next, 10);
      if (l < 0 || l > 255 || next == arg || (*next != '\x00' && *next != '.'))
        return -1;
      i = l << 8;
      if (*next == '.') {
        arg = next + 1;
        l = strtol(arg, &next, 10);
        if (l < 0 || l > 255 || next == arg || *next != '\x00')
          return -1;
        i += l;
      }
      return ldap_pvt_tls_set_option(ld, option, &i);
    }
  case 24587:
    i = -1;
  if (strcasecmp(arg, "none") == 0) {
    i = 0;
  } else
    if (strcasecmp(arg, "peer") == 0) {
      i = 1;
    } else
      if (strcasecmp(arg, "all") == 0) {
        i = 2;
      }
  if (i >= 0) {
    return ldap_pvt_tls_set_option(ld, option, &i);
  }
  return -1;
  }
  return -1;
}

c_fn int ldap_pvt_tls_get_option(LDAP * ld, int option, void * arg) {
  struct ldapoptions * lo;
  if (option == 24593) {
    *(char * *)arg = (ber_strdup_x((tls_imp->ti_name), ((void *)0)));
    return 0;
  }
  if (ld != ((void *)0)) {
    ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "tls2.c", 709, __PRETTY_FUNCTION__); }));
    if (!((ld)->ldc->ldc_options.ldo_valid == 2)) {
      return (-1);
    }
    lo = &ld->ldc->ldc_options;
  } else {
    lo = (&ldap_int_global_options);
    if (lo == ((void *)0)) {
      return (-10);
    }
  }
  switch (option) {
  case 24576:
    *(int *)arg = lo->ldo_tls_mode;
  break;
  case 24577:
    *(void * *)arg = lo->ldo_tls_ctx;
  if (lo->ldo_tls_ctx) {
    tls_ctx_ref(lo->ldo_tls_ctx);
  }
  break;
  case 24578:
    *(char * *)arg = lo->ldo_tls_info.lt_cacertfile ? (ber_strdup_x((lo->ldo_tls_info.lt_cacertfile), ((void *)0))) : ((void *)0);
  break;
  case 24579:
    *(char * *)arg = lo->ldo_tls_info.lt_cacertdir ? (ber_strdup_x((lo->ldo_tls_info.lt_cacertdir), ((void *)0))) : ((void *)0);
  break;
  case 24580:
    *(char * *)arg = lo->ldo_tls_info.lt_certfile ? (ber_strdup_x((lo->ldo_tls_info.lt_certfile), ((void *)0))) : ((void *)0);
  break;
  case 24581:
    *(char * *)arg = lo->ldo_tls_info.lt_keyfile ? (ber_strdup_x((lo->ldo_tls_info.lt_keyfile), ((void *)0))) : ((void *)0);
  break;
  case 24590:
    *(char * *)arg = lo->ldo_tls_info.lt_dhfile ? (ber_strdup_x((lo->ldo_tls_info.lt_dhfile), ((void *)0))) : ((void *)0);
  break;
  case 24594:
    *(char * *)arg = lo->ldo_tls_info.lt_ecname ? (ber_strdup_x((lo->ldo_tls_info.lt_ecname), ((void *)0))) : ((void *)0);
  break;
  case 24592:
    *(char * *)arg = lo->ldo_tls_info.lt_crlfile ? (ber_strdup_x((lo->ldo_tls_info.lt_crlfile), ((void *)0))) : ((void *)0);
  break;
  case 24582:
    *(int *)arg = lo->ldo_tls_require_cert;
  break;
  case 24602:
    *(int *)arg = lo->ldo_tls_require_san;
  break;
  case 24587:
    *(int *)arg = lo->ldo_tls_crlcheck;
  break;
  case 24584:
    *(char * *)arg = lo->ldo_tls_info.lt_ciphersuite ? (ber_strdup_x((lo->ldo_tls_info.lt_ciphersuite), ((void *)0))) : ((void *)0);
  break;
  case 24583:
    *(int *)arg = lo->ldo_tls_info.lt_protocol_min;
  break;
  case 24603:
    *(int *)arg = lo->ldo_tls_info.lt_protocol_max;
  break;
  case 24585:
    *(char * *)arg = lo->ldo_tls_info.lt_randfile ? (ber_strdup_x((lo->ldo_tls_info.lt_randfile), ((void *)0))) : ((void *)0);
  break;
  case 24586:
    {
      void * retval = 0;
      if (ld != ((void *)0)) {
        LDAPConn * conn = ld->ldc->ldc_defconn;
        if (conn != ((void *)0)) {
          Sockbuf * sb = conn->lconn_sb;
          retval = ldap_pvt_tls_sb_ctx(sb);
        }
      }
      *(void * *)arg = retval;
      break;
    }
  case 24588:
    *(LDAP_TLS_CONNECT_CB * *)arg = lo->ldo_tls_connect_cb;
  break;
  case 24589:
    *(void * *)arg = lo->ldo_tls_connect_arg;
  break;
  case 24595:
    {
      void * sess = ((void *)0);
      const char * retval = ((void *)0);
      if (ld != ((void *)0)) {
        LDAPConn * conn = ld->ldc->ldc_defconn;
        if (conn != ((void *)0)) {
          Sockbuf * sb = conn->lconn_sb;
          sess = ldap_pvt_tls_sb_ctx(sb);
          if (sess != ((void *)0))
            retval = ldap_pvt_tls_get_version(sess);
        }
      }
      *(char * *)arg = retval ? (ber_strdup_x((retval), ((void *)0))) : ((void *)0);
      break;
    }
  case 24596:
    {
      void * sess = ((void *)0);
      const char * retval = ((void *)0);
      if (ld != ((void *)0)) {
        LDAPConn * conn = ld->ldc->ldc_defconn;
        if (conn != ((void *)0)) {
          Sockbuf * sb = conn->lconn_sb;
          sess = ldap_pvt_tls_sb_ctx(sb);
          if (sess != ((void *)0))
            retval = ldap_pvt_tls_get_cipher(sess);
        }
      }
      *(char * *)arg = retval ? (ber_strdup_x((retval), ((void *)0))) : ((void *)0);
      break;
    }
  case 24597:
    {
      void * sess = ((void *)0);
      struct berval * bv = arg;
      bv->bv_len = 0;
      bv->bv_val = ((void *)0);
      if (ld != ((void *)0)) {
        LDAPConn * conn = ld->ldc->ldc_defconn;
        if (conn != ((void *)0)) {
          Sockbuf * sb = conn->lconn_sb;
          sess = ldap_pvt_tls_sb_ctx(sb);
          if (sess != ((void *)0))
            return ldap_pvt_tls_get_peercert(sess, bv);
        }
      }
      break;
    }
  case 24598:
    {
      struct berval * bv = arg;
      if (lo->ldo_tls_info.lt_cacert.bv_val) {
        ber_dupbv(bv, &lo->ldo_tls_info.lt_cacert);
      } else {
        do {
          (bv)->bv_len = 0;
          (bv)->bv_val = ((void *)0);
        } while (0);
      }
      break;
    }
  case 24599:
    {
      struct berval * bv = arg;
      if (lo->ldo_tls_info.lt_cert.bv_val) {
        ber_dupbv(bv, &lo->ldo_tls_info.lt_cert);
      } else {
        do {
          (bv)->bv_len = 0;
          (bv)->bv_val = ((void *)0);
        } while (0);
      }
      break;
    }
  case 24600:
    {
      struct berval * bv = arg;
      if (lo->ldo_tls_info.lt_key.bv_val) {
        ber_dupbv(bv, &lo->ldo_tls_info.lt_key);
      } else {
        do {
          (bv)->bv_len = 0;
          (bv)->bv_val = ((void *)0);
        } while (0);
      }
      break;
    }
  case 24604:
    if (lo->ldo_tls_info.lt_uris == ((void *)0)) {
      *(char * * *)arg = ((void *)0);
    } else {
      *(char * * *)arg = ldap_value_dup(lo->ldo_tls_info.lt_uris);
    }
  break;
  case 24605:
    if (lo->ldo_tls_info.lt_cacerturis == ((void *)0)) {
      *(char * * *)arg = ((void *)0);
    } else {
      *(char * * *)arg = ldap_value_dup(lo->ldo_tls_info.lt_cacerturis);
    }
  break;
  default:
    return -1;
  }
  return 0;
}

c_fn int ldap_pvt_tls_set_option(LDAP * ld, int option, void * arg) {
  struct ldapoptions * lo;
  if (ld != ((void *)0)) {
    ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "tls2.c", 905, __PRETTY_FUNCTION__); }));
    if (!((ld)->ldc->ldc_options.ldo_valid == 2)) {
      return (-1);
    }
    lo = &ld->ldc->ldc_options;
  } else {
    lo = (&ldap_int_global_options);
    if (lo == ((void *)0)) {
      return (-10);
    }
  }
  switch (option) {
  case 24576:
    if (!arg)
      return -1;
  switch (*(int *)arg) {
  case 0:
  case 2:
  case 3:
  case 4:
  case 1:
    if (lo != ((void *)0)) {
      lo->ldo_tls_mode = *(int *)arg;
    }
  return 0;
  }
  return -1;
  case 24577:
    if (lo->ldo_tls_ctx)
      ldap_pvt_tls_ctx_free(lo->ldo_tls_ctx);
  lo->ldo_tls_ctx = arg;
  tls_ctx_ref(lo->ldo_tls_ctx);
  return 0;
  case 24588:
    lo->ldo_tls_connect_cb = (LDAP_TLS_CONNECT_CB *)arg;
  return 0;
  case 24589:
    lo->ldo_tls_connect_arg = arg;
  return 0;
  case 24578:
    if (lo->ldo_tls_info.lt_cacertfile)
      (ber_memfree_x((lo->ldo_tls_info.lt_cacertfile), ((void *)0)));
  lo->ldo_tls_info.lt_cacertfile = (arg && *(char *)arg) ? (ber_strdup_x(((char *)arg), ((void *)0))) : ((void *)0);
  return 0;
  case 24579:
    if (lo->ldo_tls_info.lt_cacertdir)
      (ber_memfree_x((lo->ldo_tls_info.lt_cacertdir), ((void *)0)));
  lo->ldo_tls_info.lt_cacertdir = (arg && *(char *)arg) ? (ber_strdup_x(((char *)arg), ((void *)0))) : ((void *)0);
  return 0;
  case 24580:
    if (lo->ldo_tls_info.lt_certfile)
      (ber_memfree_x((lo->ldo_tls_info.lt_certfile), ((void *)0)));
  lo->ldo_tls_info.lt_certfile = (arg && *(char *)arg) ? (ber_strdup_x(((char *)arg), ((void *)0))) : ((void *)0);
  return 0;
  case 24581:
    if (lo->ldo_tls_info.lt_keyfile)
      (ber_memfree_x((lo->ldo_tls_info.lt_keyfile), ((void *)0)));
  lo->ldo_tls_info.lt_keyfile = (arg && *(char *)arg) ? (ber_strdup_x(((char *)arg), ((void *)0))) : ((void *)0);
  return 0;
  case 24590:
    if (lo->ldo_tls_info.lt_dhfile)
      (ber_memfree_x((lo->ldo_tls_info.lt_dhfile), ((void *)0)));
  lo->ldo_tls_info.lt_dhfile = (arg && *(char *)arg) ? (ber_strdup_x(((char *)arg), ((void *)0))) : ((void *)0);
  return 0;
  case 24594:
    if (lo->ldo_tls_info.lt_ecname)
      (ber_memfree_x((lo->ldo_tls_info.lt_ecname), ((void *)0)));
  lo->ldo_tls_info.lt_ecname = (arg && *(char *)arg) ? (ber_strdup_x(((char *)arg), ((void *)0))) : ((void *)0);
  return 0;
  case 24592:
    if (lo->ldo_tls_info.lt_crlfile)
      (ber_memfree_x((lo->ldo_tls_info.lt_crlfile), ((void *)0)));
  lo->ldo_tls_info.lt_crlfile = (arg && *(char *)arg) ? (ber_strdup_x(((char *)arg), ((void *)0))) : ((void *)0);
  return 0;
  case 24582:
    if (!arg)
      return -1;
  switch (*(int *)arg) {
  case 0:
  case 2:
  case 3:
  case 4:
  case 1:
    lo->ldo_tls_require_cert = *(int *)arg;
  return 0;
  }
  return -1;
  case 24602:
    if (!arg)
      return -1;
  switch (*(int *)arg) {
  case 0:
  case 2:
  case 3:
  case 4:
  case 1:
    lo->ldo_tls_require_san = *(int *)arg;
  return 0;
  }
  return -1;
  case 24587:
    if (!arg)
      return -1;
  switch (*(int *)arg) {
  case 0:
  case 1:
  case 2:
    lo->ldo_tls_crlcheck = *(int *)arg;
  return 0;
  }
  return -1;
  case 24584:
    if (lo->ldo_tls_info.lt_ciphersuite)
      (ber_memfree_x((lo->ldo_tls_info.lt_ciphersuite), ((void *)0)));
  lo->ldo_tls_info.lt_ciphersuite = (arg && *(char *)arg) ? (ber_strdup_x(((char *)arg), ((void *)0))) : ((void *)0);
  return 0;
  case 24583:
    if (!arg)
      return -1;
  lo->ldo_tls_info.lt_protocol_min = *(int *)arg;
  return 0;
  case 24603:
    if (!arg)
      return -1;
  lo->ldo_tls_info.lt_protocol_max = *(int *)arg;
  return 0;
  case 24585:
    if (ld != ((void *)0))
      return -1;
  if (lo->ldo_tls_info.lt_randfile)
    (ber_memfree_x((lo->ldo_tls_info.lt_randfile), ((void *)0)));
  lo->ldo_tls_info.lt_randfile = (arg && *(char *)arg) ? (ber_strdup_x(((char *)arg), ((void *)0))) : ((void *)0);
  break;
  case 24591:
    {
      int rc;
      char errmsg[256];
      if (!arg)
        return -1;
      if (lo->ldo_tls_ctx)
        ldap_pvt_tls_ctx_free(lo->ldo_tls_ctx);
      lo->ldo_tls_ctx = ((void *)0);
      errmsg[0] = 0;
      rc = ldap_int_tls_init_ctx(lo, *(int *)arg, errmsg);
      if (rc && errmsg[0] && ld) {
        if (ld->ld_error)
          (ber_memfree_x((ld->ld_error), ((void *)0)));
        ld->ld_error = (ber_strdup_x((errmsg), ((void *)0)));
      }
      return rc;
    }
  case 24598:
    if (lo->ldo_tls_info.lt_cacert.bv_val)
      (ber_memfree_x((lo->ldo_tls_info.lt_cacert.bv_val), ((void *)0)));
  if (arg) {
    lo->ldo_tls_info.lt_cacert.bv_len = ((struct berval *)arg)->bv_len;
    lo->ldo_tls_info.lt_cacert.bv_val = (ber_memalloc_x((lo->ldo_tls_info.lt_cacert.bv_len), ((void *)0)));
    if (!lo->ldo_tls_info.lt_cacert.bv_val)
      return -1;
    (memmove(((lo->ldo_tls_info.lt_cacert.bv_val)), ((((struct berval *)arg)->bv_val)), ((lo->ldo_tls_info.lt_cacert.bv_len))));
  } else {
    do {
      (&lo->ldo_tls_info.lt_cacert)->bv_len = 0;
      (&lo->ldo_tls_info.lt_cacert)->bv_val = ((void *)0);
    } while (0);
  }
  break;
  case 24599:
    if (lo->ldo_tls_info.lt_cert.bv_val)
      (ber_memfree_x((lo->ldo_tls_info.lt_cert.bv_val), ((void *)0)));
  if (arg) {
    lo->ldo_tls_info.lt_cert.bv_len = ((struct berval *)arg)->bv_len;
    lo->ldo_tls_info.lt_cert.bv_val = (ber_memalloc_x((lo->ldo_tls_info.lt_cert.bv_len), ((void *)0)));
    if (!lo->ldo_tls_info.lt_cert.bv_val)
      return -1;
    (memmove(((lo->ldo_tls_info.lt_cert.bv_val)), ((((struct berval *)arg)->bv_val)), ((lo->ldo_tls_info.lt_cert.bv_len))));
  } else {
    do {
      (&lo->ldo_tls_info.lt_cert)->bv_len = 0;
      (&lo->ldo_tls_info.lt_cert)->bv_val = ((void *)0);
    } while (0);
  }
  break;
  case 24600:
    if (lo->ldo_tls_info.lt_key.bv_val)
      (ber_memfree_x((lo->ldo_tls_info.lt_key.bv_val), ((void *)0)));
  if (arg) {
    lo->ldo_tls_info.lt_key.bv_len = ((struct berval *)arg)->bv_len;
    lo->ldo_tls_info.lt_key.bv_val = (ber_memalloc_x((lo->ldo_tls_info.lt_key.bv_len), ((void *)0)));
    if (!lo->ldo_tls_info.lt_key.bv_val)
      return -1;
    (memmove(((lo->ldo_tls_info.lt_key.bv_val)), ((((struct berval *)arg)->bv_val)), ((lo->ldo_tls_info.lt_key.bv_len))));
  } else {
    do {
      (&lo->ldo_tls_info.lt_key)->bv_len = 0;
      (&lo->ldo_tls_info.lt_key)->bv_val = ((void *)0);
    } while (0);
  }
  break;
  case 24601:
    {
      struct berval bv;
      char * p;
      char * pin = arg;
      int rc = 0;
      if (!tls_imp->ti_session_pinning)
        return -1;
      if (!pin || !*pin) {
        if (lo->ldo_tls_pin_hashalg) {
          (ber_memfree_x((lo->ldo_tls_pin_hashalg), ((void *)0)));
        } else
          if (lo->ldo_tls_pin.bv_val) {
            (ber_memfree_x((lo->ldo_tls_pin.bv_val), ((void *)0)));
          }
        lo->ldo_tls_pin_hashalg = ((void *)0);
        do {
          (&lo->ldo_tls_pin)->bv_len = 0;
          (&lo->ldo_tls_pin)->bv_val = ((void *)0);
        } while (0);
        return rc;
      }
      pin = (ber_strdup_x((pin), ((void *)0)));
      p = strchr(pin, ':');
      if (p) {
        *p = '\x00';
        bv.bv_val = p + 1;
        p = pin;
      } else {
        bv.bv_val = pin;
      }
      bv.bv_len = strlen(bv.bv_val);
      if (ldap_int_decode_b64_inplace(&bv)) {
        (ber_memfree_x((pin), ((void *)0)));
        return -1;
      }
      if (ld != ((void *)0)) {
        LDAPConn * conn = ld->ldc->ldc_defconn;
        if (conn != ((void *)0)) {
          Sockbuf * sb = conn->lconn_sb;
          void * sess = ldap_pvt_tls_sb_ctx(sb);
          if (sess != ((void *)0)) {
            rc = tls_imp->ti_session_pinning(ld, sess, p, &bv);
          }
        }
      }
      if (rc == 0) {
        if (lo->ldo_tls_pin_hashalg) {
          (ber_memfree_x((lo->ldo_tls_pin_hashalg), ((void *)0)));
        } else
          if (lo->ldo_tls_pin.bv_val) {
            (ber_memfree_x((lo->ldo_tls_pin.bv_val), ((void *)0)));
          }
        lo->ldo_tls_pin_hashalg = p;
        lo->ldo_tls_pin = bv;
      } else {
        (ber_memfree_x((pin), ((void *)0)));
      }
      return rc;
    }
  case 24604:
    {
      char *const * uris = (char *const *)arg;
      if (lo->ldo_tls_info.lt_uris) {
        (ber_memvfree_x((void * *)(lo->ldo_tls_info.lt_uris), ((void *)0)));
        lo->ldo_tls_info.lt_uris = ((void *)0);
      }
      if (uris) {
        lo->ldo_tls_info.lt_uris = ldap_value_dup(uris);
      }
      return 0;
    }
  case 24605:
    {
      char *const * uris = (char *const *)arg;
      if (lo->ldo_tls_info.lt_cacerturis) {
        (ber_memvfree_x((void * *)(lo->ldo_tls_info.lt_cacerturis), ((void *)0)));
        lo->ldo_tls_info.lt_cacerturis = ((void *)0);
      }
      if (uris) {
        lo->ldo_tls_info.lt_cacerturis = ldap_value_dup(uris);
      }
      return 0;
    }
  default:
    return -1;
  }
  return 0;
}

c_fn int ldap_int_tls_start(LDAP * ld, LDAPConn * conn, LDAPURLDesc * srv) {
  Sockbuf * sb;
  char * host;
  void * ssl;
  int ret;
  int async;
  struct timeval start_time_tv;
  struct timeval tv;
  struct timeval tv0;
  ber_socket_t sd = (-1);
  if (!conn)
    return (-9);
  sb = conn->lconn_sb;
  if (srv) {
    host = srv->lud_host;
  } else {
    host = conn->lconn_server->lud_host;
  }
  if (host == ((void *)0)) {
    host = "localhost";
  }
  (void)tls_init(tls_imp, 0);
  async = ((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (4)) ? -1 : 0);
  if (ld->ldc->ldc_options.ldo_tm_net.tv_sec >= 0) {
    if (!async) {
      ber_sockbuf_ctrl(sb, 4, (void *)1);
    }
    ber_sockbuf_ctrl(sb, 1, &sd);
    tv = ld->ldc->ldc_options.ldo_tm_net;
    tv0 = tv;
    gettimeofday(&start_time_tv, ((void *)0));
  }
  ld->ld_errno = 0;
  ret = ldap_int_tls_connect(ld, conn, host);
  while (ret > 0) {
    if (async) {
      ld->ld_errno = (-18);
      return (ld->ld_errno);
    } else
      if (ld->ldc->ldc_options.ldo_tm_net.tv_sec >= 0) {
        struct timeval curr_time_tv;
        struct timeval delta_tv;
        int wr = 0;
        if (sb->sb_trans_needs_read) {
          wr = 0;
        } else
          if (sb->sb_trans_needs_write) {
            wr = 1;
          }
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_int_tls_start: ldap_int_tls_connect needs %s\x0a", wr ? "write" : "read");
        } while (0);
        gettimeofday(&curr_time_tv, ((void *)0));
        delta_tv.tv_sec = curr_time_tv.tv_sec - start_time_tv.tv_sec;
        delta_tv.tv_usec = curr_time_tv.tv_usec - start_time_tv.tv_usec;
        if (delta_tv.tv_usec < 0) {
          delta_tv.tv_sec.-;
          delta_tv.tv_usec += 1000000;
        }
        if ((tv0.tv_sec < delta_tv.tv_sec) || ((tv0.tv_sec == delta_tv.tv_sec) && (tv0.tv_usec < delta_tv.tv_usec))) {
          ret = -1;
          ld->ld_errno = (-5);
          break;
        }
        tv0.tv_sec -= delta_tv.tv_sec;
        tv0.tv_usec -= delta_tv.tv_usec;
        if (tv0.tv_usec < 0) {
          tv0.tv_sec.-;
          tv0.tv_usec += 1000000;
        }
        start_time_tv.tv_sec = curr_time_tv.tv_sec;
        start_time_tv.tv_usec = curr_time_tv.tv_usec;
        tv = tv0;
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_int_tls_start: ld %p %ld s %ld us to go\x0a", (void *)ld, (long)tv.tv_sec, (long)tv.tv_usec);
        } while (0);
        ret = ldap_int_poll(ld, sd, &tv, wr);
        if (ret < 0) {
          ld->ld_errno = (-5);
          break;
        }
        ber_sockbuf_ctrl(sb, 4, (void *)1);
      }
    ret = ldap_int_tls_connect(ld, conn, host);
  }
  if (!async && ld->ldc->ldc_options.ldo_tm_net.tv_sec >= 0) {
    ber_sockbuf_ctrl(sb, 4, (void *)0);
  }
  if (ret < 0) {
    if (ld->ld_errno == 0)
      ld->ld_errno = (-11);
    return (ld->ld_errno);
  }
  return 0;
}

c_fn void * ldap_pvt_tls_sb_ctx(Sockbuf * sb) {
  void * p = ((void *)0);
  ber_sockbuf_ctrl(sb, 7, (void *)&p);
  return p;
}

c_fn int ldap_pvt_tls_get_strength(void * s) {
  tls_session * session = s;
  return tls_imp->ti_session_strength(session);
}

c_fn int ldap_pvt_tls_get_my_dn(void * s, struct berval * dn, LDAPDN_rewrite_dummy * func, unsigned int flags) {
  tls_session * session = s;
  struct berval der_dn;
  int rc;
  rc = tls_imp->ti_session_my_dn(session, &der_dn);
  if (rc == 0)
    rc = ldap_X509dn2bv(&der_dn, dn, (LDAPDN_rewrite_func *)func, flags);
  return rc;
}

c_fn int ldap_pvt_tls_get_unique(void * s, struct berval * buf, int is_server) {
  tls_session * session = s;
  return tls_imp->ti_session_unique(session, buf, is_server);
}

c_fn int ldap_pvt_tls_get_endpoint(void * s, struct berval * buf, int is_server) {
  tls_session * session = s;
  return tls_imp->ti_session_endpoint(session, buf, is_server);
}

c_fn const char * ldap_pvt_tls_get_version(void * s) {
  tls_session * session = s;
  return tls_imp->ti_session_version(session);
}

c_fn const char * ldap_pvt_tls_get_cipher(void * s) {
  tls_session * session = s;
  return tls_imp->ti_session_cipher(session);
}

c_fn int ldap_pvt_tls_get_peercert(void * s, struct berval * der) {
  tls_session * session = s;
  return tls_imp->ti_session_peercert(session, der);
}

c_fn int ldap_start_tls(LDAP * ld, LDAPControl * * serverctrls, LDAPControl * * clientctrls, int * msgidp) {
  return ldap_extended_operation(ld, "1.3.6.1.4.1.1466.20037", ((void *)0), serverctrls, clientctrls, msgidp);
}

c_fn int ldap_install_tls(LDAP * ld) {
  if (ldap_tls_inplace(ld)) {
    return (-2);
  }
  return ldap_int_tls_start(ld, ld->ldc->ldc_defconn, ((void *)0));
}

c_fn int ldap_start_tls_s(LDAP * ld, LDAPControl * * serverctrls, LDAPControl * * clientctrls) {
  int rc;
  char * rspoid = ((void *)0);
  struct berval * rspdata = ((void *)0);
  if (ldap_tls_inplace(ld)) {
    return (-2);
  }
  rc = ldap_extended_operation_s(ld, "1.3.6.1.4.1.1466.20037", ((void *)0), serverctrls, clientctrls, &rspoid, &rspdata);
  if (rspoid != ((void *)0)) {
    (ber_memfree_x((rspoid), ((void *)0)));
  }
  if (rspdata != ((void *)0)) {
    ber_bvfree(rspdata);
  }
  if (rc == 0) {
    rc = ldap_int_tls_start(ld, ld->ldc->ldc_defconn, ((void *)0));
  }
  return rc;
}

c_fn static const oid_name * find_oid(struct berval * oid) {
  int i;
  for (i = 0; !((&oids[i].oid)->bv_val == ((void *)0)); i++) {
    if (oids[i].oid.bv_len != oid->bv_len)
      continue;
    if (!strcmp(oids[i].oid.bv_val, oid->bv_val))
      return &oids[i];
  }
  return ((void *)0);
}

c_fn static int der_to_ldap_BitString(struct berval * berValue, struct berval * ldapValue) {
  ber_len_t bitPadding = 0;
  ber_len_t bits;
  ber_len_t maxBits;
  char * tmpStr;
  unsigned char byte;
  ber_len_t bitLength;
  ber_len_t valLen;
  unsigned char * valPtr;
  ldapValue->bv_len = 0;
  ldapValue->bv_val = ((void *)0);
  valLen = berValue->bv_len;
  valPtr = (unsigned char *)berValue->bv_val;
  if (valLen) {
    bitPadding = (ber_len_t)(valPtr[0]);
    valLen.-;
    valPtr++;
  }
  if (bitPadding >= 8) {
    if (valLen * 8 > bitPadding) {
      valLen -= (bitPadding / 8);
      bitPadding %= 8;
    } else {
      valLen = 0;
      bitPadding = 0;
    }
  }
  if (valLen * 8 < bitPadding) {
    bitPadding = 0;
    valLen = 0;
  }
  bitLength = valLen * 8 - bitPadding;
  tmpStr = (ber_memalloc_x((bitLength + (2 * 1 + 1) + 1), ((void *)0)));
  if (!tmpStr)
    return (-10);
  ldapValue->bv_val = tmpStr;
  ldapValue->bv_len = bitLength + (2 * 1 + 1);
  maxBits = 8;
  *tmpStr++ = '\x27';
  while (valLen) {
    byte = *valPtr;
    if (valLen == 1)
      maxBits -= bitPadding;
    for (bits = 0; bits < maxBits; bits++) {
      if (128 & byte)
        *tmpStr = '1';
      else
        *tmpStr = '0';
      tmpStr++;
      byte <<= 1;
    }
    valPtr++;
    valLen.-;
  }
  *tmpStr++ = '\x27';
  *tmpStr++ = 'B';
  *tmpStr = 0;
  return 0;
}

c_fn int ldap_X509dn2bv(void * x509_name, struct berval * bv, LDAPDN_rewrite_func * func, unsigned int flags) {
  LDAPDN newDN;
  LDAPRDN newRDN;
  LDAPAVA * newAVA;
  LDAPAVA * baseAVA;
  BerElementBuffer berbuf;
  BerElement * ber = (BerElement *)&berbuf;
  char oids[8192];
  char * oidptr = oids;
  char * oidbuf = ((void *)0);
  void * ptrs[2048];
  char * dn_end;
  char * rdn_end;
  int i;
  int navas;
  int nrdns;
  int rc = 0;
  size_t dnsize;
  size_t oidrem = (sizeof((oids)));
  size_t oidsize = 0;
  int csize;
  ber_tag_t tag;
  ber_len_t len;
  const oid_name * oidname;
  struct berval Oid;
  struct berval Val;
  struct berval oid2;
  struct berval * in = x509_name;
  ((void)(sizeof(((bv != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (bv != ((void *)0)) { } else __assert_fail("bv != NULL", "tls2.c", 1590, __PRETTY_FUNCTION__); }));
  bv->bv_len = 0;
  bv->bv_val = ((void *)0);
  navas = 0;
  nrdns = 0;
  ber_init2(ber, in, 1);
  tag = ber_peek_tag(ber, &len);
  if (tag != ((ber_tag_t)48UL))
    return (-4);
  for (tag = ber_first_element(ber, &len, &dn_end); tag == ((ber_tag_t)49UL); tag = ber_next_element(ber, &len, dn_end)) {
    nrdns++;
    for (tag = ber_first_element(ber, &len, &rdn_end); tag == ((ber_tag_t)48UL); tag = ber_next_element(ber, &len, rdn_end)) {
      if (rdn_end > dn_end)
        return (-4);
      tag = ber_skip_tag(ber, &len);
      if (tag == ((ber_tag_t)-1) || len > (ber_len_t)(rdn_end - ber->ber_ptr))
        return (-4);
      ber_skip_data(ber, len);
      navas++;
    }
    if (rdn_end != ((void *)0) && ber->ber_ptr != rdn_end)
      return (-4);
  }
  ber_rewind(ber);
  tag = ber_first_element(ber, &len, &dn_end);
  if (tag != ((ber_tag_t)49UL))
    return (-4);
  dnsize = (sizeof(LDAPRDN)) * (nrdns + 1);
  dnsize += (sizeof(LDAPAVA *)) * (navas + nrdns);
  dnsize += (sizeof(LDAPAVA)) * navas;
  if (dnsize > (sizeof((ptrs)))) {
    newDN = (LDAPDN)(ber_memalloc_x((dnsize), ((void *)0)));
    if (newDN == ((void *)0))
      return (-10);
  } else {
    newDN = (LDAPDN)(char *)ptrs;
  }
  newDN[nrdns] = ((void *)0);
  newRDN = (LDAPRDN)(newDN + nrdns + 1);
  newAVA = (LDAPAVA *)(newRDN + navas + nrdns);
  baseAVA = newAVA;
  for (i = nrdns - 1; i >= 0; i.-) {
    newDN[i] = newRDN;
    for (tag = ber_first_element(ber, &len, &rdn_end); tag == ((ber_tag_t)48UL); tag = ber_next_element(ber, &len, rdn_end)) {
      char * ava_end;
      if (newAVA - baseAVA >= navas) {
        rc = (-4);
        goto nomem;
      }
      *newRDN++ = newAVA;
      tag = ber_skip_tag(ber, &len);
      if (tag == ((ber_tag_t)-1) || len > (ber_len_t)(rdn_end - ber->ber_ptr)) {
        rc = (-4);
        goto nomem;
      }
      ava_end = ber->ber_ptr + len;
      tag = ber_get_stringbv(ber, &Oid, 2);
      if (tag != ((ber_tag_t)6UL)) {
        rc = (-4);
        goto nomem;
      }
      oid2.bv_val = oidptr;
      oid2.bv_len = oidrem;
      if (ber_decode_oid(&Oid, &oid2) < 0) {
        rc = (-4);
        goto nomem;
      }
      oidname = find_oid(&oid2);
      if (!oidname) {
        newAVA->la_attr = oid2;
        oidptr += oid2.bv_len + 1;
        oidrem -= oid2.bv_len + 1;
        if (oidrem < 128) {
          if (oidsize == 0) {
            oidsize = (sizeof((oids))) * 2;
            oidrem = oidsize;
            oidbuf = (ber_memalloc_x((oidsize), ((void *)0)));
            if (oidbuf == ((void *)0))
              goto nomem;
            oidptr = oidbuf;
          } else {
            char * old = oidbuf;
            oidbuf = (ber_memrealloc_x((oidbuf), (oidsize * 2), ((void *)0)));
            if (oidbuf == ((void *)0))
              goto nomem;
            if (old != oidbuf) {
              LDAPAVA * a;
              long dif = oidbuf - old;
              for (a = baseAVA; a <= newAVA; a++) {
                if (a->la_attr.bv_val >= old && a->la_attr.bv_val <= (old + oidsize))
                  a->la_attr.bv_val += dif;
              }
            }
            oidptr = oidbuf + oidsize - oidrem;
            oidrem += oidsize;
            oidsize *= 2;
          }
        }
      } else {
        if (func) {
          newAVA->la_attr = oidname->oid;
        } else {
          newAVA->la_attr = oidname->name;
        }
      }
      newAVA->la_private = ((void *)0);
      newAVA->la_flags = 1U;
      tag = ber_get_stringbv(ber, &Val, 2);
      switch (tag) {
      case ((ber_tag_t)28UL):
        csize = 4;
      goto to_utf8;
      case ((ber_tag_t)30UL):
        csize = 2;
      goto to_utf8;
      case ((ber_tag_t)20UL):
        csize = 1;
      to_utf8:
      rc = ldap_ucs_to_utf8s(&Val, csize, &newAVA->la_value);
      newAVA->la_flags |= 4U;
      allocd:
      newAVA->la_flags |= 32U;
      if (rc != 0)
        goto nomem;
      break;
      case ((ber_tag_t)12UL):
        newAVA->la_flags |= 4U;
      case ((ber_tag_t)22UL):
      case ((ber_tag_t)19UL):
        newAVA->la_value = Val;
      break;
      case ((ber_tag_t)3UL):
        rc = der_to_ldap_BitString(&Val, &newAVA->la_value);
      goto allocd;
      case ((ber_tag_t)-1):
        rc = (-4);
      goto nomem;
      default:
        newAVA->la_flags = 0;
      newAVA->la_value = Val;
      break;
      }
      newAVA++;
      if (ber->ber_ptr != ava_end) {
        rc = (-4);
        goto nomem;
      }
    }
    *newRDN++ = ((void *)0);
    tag = ber_next_element(ber, &len, dn_end);
  }
  if (func) {
    rc = func(newDN, flags, ((void *)0));
    if (rc != 0)
      goto nomem;
  }
  rc = ldap_dn2bv_x(newDN, bv, 16U, ((void *)0));
  nomem:
  for (; baseAVA < newAVA; baseAVA++) {
    if (baseAVA->la_flags & 16U)
      (ber_memfree_x((baseAVA->la_attr.bv_val), ((void *)0)));
    if (baseAVA->la_flags & 32U)
      (ber_memfree_x((baseAVA->la_value.bv_val), ((void *)0)));
  }
  if (oidsize != 0)
    (ber_memfree_x((oidbuf), ((void *)0)));
  if (newDN != (LDAPDN)(char *)ptrs)
    (ber_memfree_x((newDN), ((void *)0)));
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Tls2
