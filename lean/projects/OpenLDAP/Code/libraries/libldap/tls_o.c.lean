import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.TlsO

open C99

c_tu_begin sourceTU "libraries/libldap/tls_o.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_pp "extern int inet_pton(int, const char *restrict, void *restrict) __attribute__((nothrow));"
c_proto extern int inet_pton(int __af, const char * __cp, void * __buf);

c_pp "extern int inet_aton(const char *, struct in_addr *) __attribute__((nothrow));"
c_proto extern int inet_aton(const char * __cp, struct in_addr * __inp);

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

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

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

c_proto extern void ldap_charray_free(char * * a);

c_proto extern char * * ldap_str2charray(const char * str, const char * brkstr);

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

c_global extern char * ldap_int_hostname;

c_proto extern void ldap_int_resolve_hostname(void);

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

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_store_st;

c_typedef struct x509_store_st X509_STORE;

c_fwd struct x509_store_ctx_st;

c_typedef struct x509_store_ctx_st X509_STORE_CTX;

c_fwd struct x509_lookup_st;

c_typedef struct x509_lookup_st X509_LOOKUP;

c_fwd struct x509_lookup_method_st;

c_typedef struct x509_lookup_method_st X509_LOOKUP_METHOD;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_fwd struct ssl_ctx_st;

c_typedef struct ssl_ctx_st SSL_CTX;

c_fwd struct ossl_store_info_st;

c_typedef struct ossl_store_info_st OSSL_STORE_INFO;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void BIO_set_flags(BIO * b, int flags);

c_proto void BIO_clear_flags(BIO * b, int flags);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto BIO * BIO_new_file(const char * filename, const char * mode);

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto void BIO_set_data(BIO * a, void * ptr);

c_proto void * BIO_get_data(BIO * a);

c_proto void BIO_set_init(BIO * a, int init);

c_proto BIO_METHOD * BIO_meth_new(int type, const char * name);

c_proto void BIO_meth_free(BIO_METHOD * biom);

c_proto int BIO_meth_set_write(BIO_METHOD * biom, int (*write)(BIO *, const char *, int));

c_proto int BIO_meth_set_read(BIO_METHOD * biom, int (*read)(BIO *, char *, int));

c_proto int BIO_meth_set_puts(BIO_METHOD * biom, int (*puts)(BIO *, const char *));

c_proto int BIO_meth_set_gets(BIO_METHOD * biom, int (*ossl_gets)(BIO *, char *, int));

c_proto int BIO_meth_set_ctrl(BIO_METHOD * biom, long (*ctrl)(BIO *, int, long, void *));

c_proto int BIO_meth_set_create(BIO_METHOD * biom, int (*create)(BIO *));

c_proto int BIO_meth_set_destroy(BIO_METHOD * biom, int (*destroy)(BIO *));

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto int ASN1_STRING_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_cmp(const ASN1_OBJECT * a, const ASN1_OBJECT * b);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto const EVP_MD * EVP_md_null(void);

c_proto const EVP_MD * EVP_md4(void);

c_proto const EVP_MD * EVP_md5(void);

c_proto const EVP_MD * EVP_sha1(void);

c_proto const EVP_MD * EVP_sha256(void);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_PKEY * d2i_AutoPrivateKey(EVP_PKEY * * a, const unsigned char * * pp, long length);

c_fwd struct stack_st_X509_NAME;

c_pp "__attribute__((unused))"
c_fn static inline X509_NAME * ossl_check_X509_NAME_type(X509_NAME * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_X509_NAME_sk_type(struct stack_st_X509_NAME * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct X509_name_entry_st;

c_typedef struct X509_name_entry_st X509_NAME_ENTRY;

c_fwd struct X509_extension_st;

c_typedef struct X509_extension_st X509_EXTENSION;

c_proto int X509_STORE_set_flags(X509_STORE * xs, unsigned long flags);

c_proto X509_LOOKUP * X509_STORE_add_lookup(X509_STORE * xs, X509_LOOKUP_METHOD * m);

c_proto X509_LOOKUP_METHOD * X509_LOOKUP_hash_dir(void);

c_proto int X509_STORE_add_cert(X509_STORE * xs, X509 * x);

c_proto int X509_STORE_add_crl(X509_STORE * xs, X509_CRL * x);

c_proto int X509_LOOKUP_ctrl(X509_LOOKUP * ctx, int cmd, const char * argc, long argl, char * * ret);

c_proto int X509_STORE_CTX_get_error(const X509_STORE_CTX * ctx);

c_proto int X509_STORE_CTX_get_error_depth(const X509_STORE_CTX * ctx);

c_proto X509 * X509_STORE_CTX_get_current_cert(const X509_STORE_CTX * ctx);

c_proto const char * X509_verify_cert_error_string(long n);

c_proto int X509_digest(const X509 * data, const EVP_MD * type, unsigned char * md, unsigned int * len);

c_proto extern X509_NAME * X509_NAME_dup(const X509_NAME * a);

c_proto extern int i2d_X509_PUBKEY(const X509_PUBKEY * a, unsigned char * * out);

c_proto extern void X509_free(X509 * a);

c_proto extern X509 * d2i_X509(X509 * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509(const X509 * a, unsigned char * * out);

c_proto int X509_get_signature_nid(const X509 * x);

c_proto char * X509_NAME_oneline(const X509_NAME * a, char * buf, int size);

c_proto X509_NAME * X509_get_issuer_name(const X509 * a);

c_proto X509_NAME * X509_get_subject_name(const X509 * a);

c_proto X509_PUBKEY * X509_get_X509_PUBKEY(const X509 * x);

c_proto int X509_NAME_entry_count(const X509_NAME * name);

c_proto X509_NAME_ENTRY * X509_NAME_get_entry(const X509_NAME * name, int loc);

c_proto ASN1_OBJECT * X509_NAME_ENTRY_get_object(const X509_NAME_ENTRY * ne);

c_proto ASN1_STRING * X509_NAME_ENTRY_get_data(const X509_NAME_ENTRY * ne);

c_proto int X509_NAME_get0_der(const X509_NAME * nm, const unsigned char * * pder, size_t * pderlen);

c_proto int X509_get_ext_by_NID(const X509 * x, int nid, int lastpos);

c_proto X509_EXTENSION * X509_get_ext(const X509 * x, int loc);

c_proto EVP_PKEY * PEM_read_bio_Parameters(BIO * bp, EVP_PKEY * * x);

c_fwd struct ssl_method_st;

c_typedef struct ssl_method_st SSL_METHOD;

c_fwd struct ssl_cipher_st;

c_typedef struct ssl_cipher_st SSL_CIPHER;

c_fwd struct stack_st_SSL_CIPHER;

c_typedef int (*SSL_verify_cb)(int, X509_STORE_CTX *);

c_proto uint64_t SSL_CTX_clear_options(SSL_CTX * ctx, uint64_t op);

c_proto uint64_t SSL_CTX_set_options(SSL_CTX * ctx, uint64_t op);

c_proto void SSL_CTX_set_info_callback(SSL_CTX * ctx, void (*cb)(const SSL *, int, int));

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_SSL_CIPHER_sk_type(const struct stack_st_SSL_CIPHER * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_proto size_t SSL_get_finished(const SSL * s, void * buf, size_t count);

c_proto size_t SSL_get_peer_finished(const SSL * s, void * buf, size_t count);

c_proto int SSL_CTX_set0_tmp_dh_pkey(SSL_CTX * ctx, EVP_PKEY * dhpkey);

c_proto int SSL_CTX_set_cipher_list(SSL_CTX * arg0, const char * str);

c_proto SSL_CTX * SSL_CTX_new(const SSL_METHOD * meth);

c_proto int SSL_CTX_up_ref(SSL_CTX * ctx);

c_proto void SSL_CTX_free(SSL_CTX * arg0);

c_proto X509_STORE * SSL_CTX_get_cert_store(const SSL_CTX * arg0);

c_proto const SSL_CIPHER * SSL_get_current_cipher(const SSL * s);

c_proto int SSL_CIPHER_get_bits(const SSL_CIPHER * c, int * alg_bits);

c_proto const char * SSL_CIPHER_get_version(const SSL_CIPHER * c);

c_proto const char * SSL_CIPHER_get_name(const SSL_CIPHER * c);

c_proto int SSL_pending(const SSL * s);

c_proto void SSL_set_bio(SSL * s, BIO * rbio, BIO * wbio);

c_proto int SSL_set_cipher_list(SSL * s, const char * str);

c_proto int SSL_CTX_set_ciphersuites(SSL_CTX * ctx, const char * str);

c_proto int SSL_set_ciphersuites(SSL * s, const char * str);

c_proto int SSL_CTX_use_PrivateKey_file(SSL_CTX * ctx, const char * file, int type);

c_proto int SSL_CTX_use_certificate_chain_file(SSL_CTX * ctx, const char * file);

c_proto int SSL_add_file_cert_subjects_to_stack(struct stack_st_X509_NAME * stackCAs, const char * file);

c_proto int SSL_add_dir_cert_subjects_to_stack(struct stack_st_X509_NAME * stackCAs, const char * dir);

c_proto const char * SSL_state_string_long(const SSL * s);

c_proto X509 * SSL_get1_peer_certificate(const SSL * s);

c_proto void SSL_CTX_set_verify(SSL_CTX * ctx, int mode, SSL_verify_cb callback);

c_proto int SSL_CTX_use_PrivateKey(SSL_CTX * ctx, EVP_PKEY * pkey);

c_proto int SSL_CTX_use_certificate(SSL_CTX * ctx, X509 * x);

c_proto int SSL_CTX_set_session_id_context(SSL_CTX * ctx, const unsigned char * sid_ctx, unsigned int sid_ctx_len);

c_proto SSL * SSL_new(SSL_CTX * ctx);

c_proto void SSL_free(SSL * ssl);

c_proto int SSL_accept(SSL * ssl);

c_proto int SSL_connect(SSL * ssl);

c_proto int SSL_read(SSL * ssl, void * buf, int num);

c_proto int SSL_write(SSL * ssl, const void * buf, int num);

c_proto long SSL_ctrl(SSL * ssl, int cmd, long larg, void * parg);

c_proto long SSL_CTX_ctrl(SSL_CTX * ctx, int cmd, long larg, void * parg);

c_proto int SSL_get_error(const SSL * s, int ret_code);

c_proto const char * SSL_get_version(const SSL * s);

c_proto const SSL_METHOD * TLS_method(void);

c_proto struct stack_st_SSL_CIPHER * SSL_get_ciphers(const SSL * s);

c_proto int SSL_shutdown(SSL * s);

c_proto const char * SSL_alert_type_string_long(int value);

c_proto const char * SSL_alert_desc_string_long(int value);

c_proto void SSL_CTX_set_client_CA_list(SSL_CTX * ctx, struct stack_st_X509_NAME * name_list);

c_proto struct stack_st_X509_NAME * SSL_CTX_get_client_CA_list(const SSL_CTX * s);

c_proto X509 * SSL_get_certificate(const SSL * ssl);

c_proto int SSL_CTX_set_default_verify_paths(SSL_CTX * ctx);

c_proto int SSL_CTX_load_verify_locations(SSL_CTX * ctx, const char * CAfile, const char * CApath);

c_proto long SSL_get_verify_result(const SSL * ssl);

c_proto int SSL_session_reused(const SSL * s);

c_proto int OPENSSL_init_ssl(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_struct otherName_st {
  ASN1_OBJECT * type_id;
  ASN1_TYPE * value;
};

c_typedef struct otherName_st OTHERNAME;

c_struct EDIPartyName_st {
  ASN1_STRING * nameAssigner;
  ASN1_STRING * partyName;
};

c_typedef struct EDIPartyName_st EDIPARTYNAME;

c_struct GENERAL_NAME_st {
  int type;
  union {
    char * ptr;
    OTHERNAME * otherName;
    ASN1_IA5STRING * rfc822Name;
    ASN1_IA5STRING * dNSName;
    ASN1_STRING * x400Address;
    X509_NAME * directoryName;
    EDIPARTYNAME * ediPartyName;
    ASN1_IA5STRING * uniformResourceIdentifier;
    ASN1_OCTET_STRING * iPAddress;
    ASN1_OBJECT * registeredID;
    ASN1_OCTET_STRING * ip;
    X509_NAME * dirn;
    ASN1_IA5STRING * ia5;
    ASN1_OBJECT * rid;
    ASN1_TYPE * other;
  } d;
};

c_typedef struct GENERAL_NAME_st GENERAL_NAME;

c_fwd struct stack_st_GENERAL_NAME;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_GENERAL_NAME_sk_type(const struct stack_st_GENERAL_NAME * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_typedef struct stack_st_GENERAL_NAME GENERAL_NAMES;

c_proto extern void GENERAL_NAMES_free(GENERAL_NAMES * a);

c_proto int X509V3_add_standard_extensions(void);

c_proto void * X509V3_EXT_d2i(X509_EXTENSION * ext);

c_proto int X509_check_ca(X509 * x);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_LIB(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return 2;
  return (errcode >> 23L) & 255;
}

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto unsigned long ERR_get_error_all(const char * * file, int * line, const char * * func, const char * * data, int * flags);

c_proto unsigned long ERR_peek_error(void);

c_proto void ERR_clear_error(void);

c_proto void ERR_error_string_n(unsigned long e, char * buf, size_t len);

c_fwd struct ossl_store_ctx_st;

c_typedef struct ossl_store_ctx_st OSSL_STORE_CTX;

c_typedef OSSL_STORE_INFO * (*OSSL_STORE_post_process_info_fn)(OSSL_STORE_INFO *, void *);

c_proto OSSL_STORE_CTX * OSSL_STORE_open(const char * uri, const UI_METHOD * ui_method, void * ui_data, OSSL_STORE_post_process_info_fn post_process, void * post_process_data);

c_proto OSSL_STORE_INFO * OSSL_STORE_load(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_eof(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_error(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_close(OSSL_STORE_CTX * ctx);

c_proto int OSSL_STORE_INFO_get_type(const OSSL_STORE_INFO * info);

c_proto EVP_PKEY * OSSL_STORE_INFO_get0_PARAMS(const OSSL_STORE_INFO * info);

c_proto EVP_PKEY * OSSL_STORE_INFO_get1_PARAMS(const OSSL_STORE_INFO * info);

c_proto EVP_PKEY * OSSL_STORE_INFO_get0_PKEY(const OSSL_STORE_INFO * info);

c_proto X509 * OSSL_STORE_INFO_get0_CERT(const OSSL_STORE_INFO * info);

c_proto X509 * OSSL_STORE_INFO_get1_CERT(const OSSL_STORE_INFO * info);

c_proto X509_CRL * OSSL_STORE_INFO_get0_CRL(const OSSL_STORE_INFO * info);

c_proto void OSSL_STORE_INFO_free(OSSL_STORE_INFO * info);

c_typedef SSL_CTX tlso_ctx;

c_typedef SSL tlso_session;

c_global static BIO_METHOD * tlso_bio_method = ((void *)0);

c_proto static BIO_METHOD * tlso_bio_setup(void);

c_global static int tlso_opt_trace = 1;

c_proto static void tlso_report_error(char * errmsg);

c_proto static void tlso_info_cb(const SSL * ssl, int where, int ret);

c_proto static int tlso_verify_cb(int ok, X509_STORE_CTX * ctx);

c_proto static int tlso_verify_ok(int ok, X509_STORE_CTX * ctx);

c_proto static int tlso_seed_PRNG(const char * randfile);

c_fn static void tlso_thr_init(void) {
}

c_fn static struct stack_st_X509_NAME * tlso_ca_list(char * bundle, char * dir, X509 * cert, struct stack_st_X509_NAME * ca_list) {
  if (bundle) {
    if (!SSL_add_file_cert_subjects_to_stack(ca_list, bundle)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not load client CA list (file:`%s').\x0a", bundle);
      } while (0);
      return ((void *)0);
    }
  }
  if (dir) {
    char * * dirs = ldap_str2charray(dir, ";");
    int i;
    for (i = 0; dirs[i]; i++) {
      if (!SSL_add_dir_cert_subjects_to_stack(ca_list, dirs[i])) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "TLS: could not load client CA list (dir:`%s').\x0a", dirs[i]);
        } while (0);
        ldap_charray_free(dirs);
        return ((void *)0);
      }
    }
    ldap_charray_free(dirs);
  }
  if (cert) {
    const X509_NAME * cxn = X509_get_subject_name(cert);
    X509_NAME * xn = X509_NAME_dup(cxn);
    if (xn && ca_list) {
      OPENSSL_sk_push(ossl_check_X509_NAME_sk_type(ca_list), ossl_check_X509_NAME_type(xn));
    } else {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not load client CA list: subject missing\x0a");
      } while (0);
      return ((void *)0);
    }
  }
  return ca_list;
}

c_fn static int tlso_init(void) {
  struct ldapoptions * lo = (&ldap_int_global_options);
  (void)tlso_seed_PRNG(lo->ldo_tls_info.lt_randfile);
  OPENSSL_init_ssl(524288L, ((void *)0));
  X509V3_add_standard_extensions();
  tlso_bio_method = tlso_bio_setup();
  return 0;
}

c_fn static void tlso_destroy(void) {
  struct ldapoptions * lo = (&ldap_int_global_options);
  BIO_meth_free(tlso_bio_method);
  if (lo->ldo_tls_info.lt_randfile) {
    (ber_memfree_x((lo->ldo_tls_info.lt_randfile), ((void *)0)));
    lo->ldo_tls_info.lt_randfile = ((void *)0);
  }
}

c_fn static tls_ctx * tlso_ctx_new(struct ldapoptions * lo) {
  return (tls_ctx *)SSL_CTX_new(TLS_method());
}

c_fn static void tlso_ctx_ref(tls_ctx * ctx) {
  tlso_ctx * c = (tlso_ctx *)ctx;
  SSL_CTX_up_ref(c);
}

c_fn static void tlso_ctx_free(tls_ctx * ctx) {
  tlso_ctx * c = (tlso_ctx *)ctx;
  SSL_CTX_free(c);
}

c_fn static char * tlso_stecpy(char * dst, const char * src, const char * end) {
  while (dst < end && *src)
    *dst++ = *src++;
  *dst = '\x00';
  return dst;
}

c_fn static int tlso_ctx_cipher13(tlso_ctx * ctx, char * suites, char * * oldsuites) {
  char tls13_suites[1024];
  char * ts = tls13_suites;
  char * te = tls13_suites + (sizeof((tls13_suites))) - 1;
  char * ptr;
  char * colon;
  char * nptr;
  char sname[128];
  struct stack_st_SSL_CIPHER * cs;
  SSL * s = SSL_new(ctx);
  int ret = 0;
  *oldsuites = ((void *)0);
  if (!s)
    return ret;
  *ts = '\x00';
  SSL_set_ciphersuites(s, "");
  SSL_set_cipher_list(s, "NULL-SHA");
  for (ptr = suites; ; ) {
    colon = strchr(ptr, ':');
    if (colon) {
      int len = colon - ptr;
      if (len > 63)
        len = 63;
      strncpy(sname, ptr, len);
      sname[len] = '\x00';
      nptr = sname;
    } else {
      nptr = ptr;
    }
    if (SSL_set_ciphersuites(s, nptr)) {
      cs = SSL_get_ciphers(s);
      if (cs) {
        const char * ver = SSL_CIPHER_get_version(((const SSL_CIPHER *)OPENSSL_sk_value(ossl_check_const_SSL_CIPHER_sk_type(cs), (0))));
        if (!strncmp(ver, "TLSv", 4) && strncmp(ver + 4, "1.3", 3) >= 0) {
          if (tls13_suites[0])
            ts = tlso_stecpy(ts, ":", te);
          ts = tlso_stecpy(ts, nptr, te);
        } else
          if (!*oldsuites) {
            *oldsuites = ptr;
          }
      }
    } else
      if (!*oldsuites) {
        *oldsuites = ptr;
      }
    if (!colon || ts >= te)
      break;
    ptr = colon + 1;
  }
  SSL_free(s);
  if (tls13_suites[0] && !SSL_CTX_set_ciphersuites(ctx, tls13_suites))
    ret = -1;
  return ret;
}

c_fn static int tlso_ctx_init(struct ldapoptions * lo, struct ldaptls * lt, int is_server, char * errmsg) {
  tlso_ctx * ctx = (tlso_ctx *)lo->ldo_tls_ctx;
  int i;
  if (is_server) {
    SSL_CTX_set_session_id_context(ctx, (const unsigned char *)"OpenLDAP", (sizeof(("OpenLDAP"))) - 1);
  }
  if (lo->ldo_tls_info.lt_protocol_min) {
    int opt = 0;
    if (lo->ldo_tls_info.lt_protocol_min > (2 << 8)) {
      opt |= 0;
      SSL_CTX_clear_options(ctx, ((uint64_t)1 << (uint64_t)25));
    }
    if (lo->ldo_tls_info.lt_protocol_min > (3 << 8))
      opt |= ((uint64_t)1 << (uint64_t)25);
    if (lo->ldo_tls_info.lt_protocol_min > ((3 << 8) + 1))
      opt |= ((uint64_t)1 << (uint64_t)26);
    if (lo->ldo_tls_info.lt_protocol_min > ((3 << 8) + 2))
      opt |= ((uint64_t)1 << (uint64_t)28);
    if (lo->ldo_tls_info.lt_protocol_min > ((3 << 8) + 3))
      opt |= ((uint64_t)1 << (uint64_t)27);
    if (lo->ldo_tls_info.lt_protocol_min > ((3 << 8) + 4))
      opt |= ((uint64_t)1 << (uint64_t)29);
    if (opt)
      SSL_CTX_set_options(ctx, opt);
  }
  if (lo->ldo_tls_info.lt_protocol_max) {
    int opt = 0;
    if (lo->ldo_tls_info.lt_protocol_max < ((3 << 8) + 4))
      opt |= ((uint64_t)1 << (uint64_t)29);
    if (lo->ldo_tls_info.lt_protocol_max < ((3 << 8) + 3))
      opt |= ((uint64_t)1 << (uint64_t)27);
    if (lo->ldo_tls_info.lt_protocol_max < ((3 << 8) + 2))
      opt |= ((uint64_t)1 << (uint64_t)28);
    if (lo->ldo_tls_info.lt_protocol_max < ((3 << 8) + 1))
      opt |= ((uint64_t)1 << (uint64_t)26);
    if (lo->ldo_tls_info.lt_protocol_max < (3 << 8))
      opt |= ((uint64_t)1 << (uint64_t)25);
    if (opt)
      SSL_CTX_set_options(ctx, opt);
  }
  if (lo->ldo_tls_info.lt_ciphersuite) {
    char * oldsuites = lt->lt_ciphersuite;
    if (tlso_ctx_cipher13(ctx, lt->lt_ciphersuite, &oldsuites)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not set TLSv1.3 cipher list %s.\x0a", lo->ldo_tls_info.lt_ciphersuite);
      } while (0);
      tlso_report_error(errmsg);
      return -1;
    }
    if (oldsuites && !SSL_CTX_set_cipher_list(ctx, oldsuites)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not set cipher list %s.\x0a", lo->ldo_tls_info.lt_ciphersuite);
      } while (0);
      tlso_report_error(errmsg);
      return -1;
    }
  }
  if (lo->ldo_tls_info.lt_cacertfile == ((void *)0) && lo->ldo_tls_info.lt_cacertdir == ((void *)0) && lo->ldo_tls_info.lt_cacert.bv_val == ((void *)0) && lo->ldo_tls_info.lt_cacerturis == ((void *)0)) {
    if (!SSL_CTX_set_default_verify_paths(ctx)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not use default certificate paths");
      } while (0);
      tlso_report_error(errmsg);
      return -1;
    }
  } else {
    X509 * cert = ((void *)0);
    if (is_server) {
      struct stack_st_X509_NAME * ca_list = ((struct stack_st_X509_NAME *)OPENSSL_sk_new_null());
      SSL_CTX_set_client_CA_list(ctx, ca_list);
    }
    if (lo->ldo_tls_info.lt_cacert.bv_val) {
      const unsigned char * pp = (const unsigned char *)(lo->ldo_tls_info.lt_cacert.bv_val);
      cert = d2i_X509(((void *)0), &pp, lo->ldo_tls_info.lt_cacert.bv_len);
      X509_STORE * store = SSL_CTX_get_cert_store(ctx);
      if (!X509_STORE_add_cert(store, cert)) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "TLS: could not use CA certificate");
        } while (0);
        tlso_report_error(errmsg);
        if (cert)
          X509_free(cert);
        return -1;
      }
    }
    if (lt->lt_cacertfile || lt->lt_cacertdir) {
      char * * dirs;
      char * dummy = ((void *)0);
      if (lt->lt_cacertdir) {
        dirs = ldap_str2charray(lt->lt_cacertdir, ";");
      } else {
        dirs = &dummy;
      }
      if (!SSL_CTX_load_verify_locations(ctx, lt->lt_cacertfile, dirs[0])) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "TLS: could not load verify locations (file:`%s',dir:`%s').\x0a", lo->ldo_tls_info.lt_cacertfile ? lo->ldo_tls_info.lt_cacertfile : "", dirs[0] ? dirs[0] : "");
        } while (0);
        tlso_report_error(errmsg);
        if (dirs != &dummy)
          ldap_charray_free(dirs);
        if (cert)
          X509_free(cert);
        return -1;
      }
      if (dirs != &dummy) {
        if (dirs[1]) {
          int i;
          X509_STORE * store = SSL_CTX_get_cert_store(ctx);
          X509_LOOKUP * lookup = X509_STORE_add_lookup(store, X509_LOOKUP_hash_dir());
          for (i = 1; dirs[i]; i++)
            X509_LOOKUP_ctrl((lookup), 2, (dirs[i]), (long)(1), ((void *)0));
        }
        ldap_charray_free(dirs);
      }
    }
    if (lo->ldo_tls_info.lt_cacerturis) {
      int i;
      for (i = 0; lo->ldo_tls_info.lt_cacerturis[i] != ((void *)0); i++) {
        OSSL_STORE_CTX * sctx;
        OSSL_STORE_INFO * info;
        sctx = OSSL_STORE_open(lo->ldo_tls_info.lt_cacerturis[i], ((void *)0), ((void *)0), ((void *)0), ((void *)0));
        if (!sctx) {
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
              ldap_log_printf(((void *)0), ((-1)), "TLS: could not open uri `%s'.\x0a", lo->ldo_tls_info.lt_cacerturis[i]);
          } while (0);
          tlso_report_error(errmsg);
          if (cert)
            X509_free(cert);
          return -1;
        }
        while ((info = OSSL_STORE_load(sctx))) {
          switch (OSSL_STORE_INFO_get_type(info)) {
          case 5:
            {
              X509 * ucert = OSSL_STORE_INFO_get0_CERT(info);
              X509_STORE * store = SSL_CTX_get_cert_store(ctx);
              if (!X509_STORE_add_cert(store, ucert)) {
                do {
                  if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                    ldap_log_printf(((void *)0), ((-1)), "TLS: could not use certificate from uri `%s'.\x0a", lo->ldo_tls_info.lt_cacerturis[i]);
                } while (0);
                tlso_report_error(errmsg);
                OSSL_STORE_INFO_free(info);
                OSSL_STORE_close(sctx);
                if (cert)
                  X509_free(cert);
                return -1;
              }
              if (is_server) {
                struct stack_st_X509_NAME * ca_list = SSL_CTX_get_client_CA_list(ctx);
                if (ca_list) {
                  X509_NAME * xn = (X509_NAME *)X509_get_subject_name(ucert);
                  if (xn)
                    xn = X509_NAME_dup(xn);
                  if (xn)
                    OPENSSL_sk_push(ossl_check_X509_NAME_sk_type(ca_list), ossl_check_X509_NAME_type(xn));
                }
              }
              break;
            }
          default:
            break;
          }
          OSSL_STORE_INFO_free(info);
        }
        if (!OSSL_STORE_eof(sctx) && OSSL_STORE_error(sctx)) {
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
              ldap_log_printf(((void *)0), ((-1)), "TLS: could not load from uri `%s'.\x0a", lo->ldo_tls_info.lt_cacerturis[i]);
          } while (0);
          tlso_report_error(errmsg);
          OSSL_STORE_close(sctx);
          if (cert)
            X509_free(cert);
          return -1;
        }
        OSSL_STORE_close(sctx);
      }
    }
    if (is_server) {
      struct stack_st_X509_NAME * ca_list = SSL_CTX_get_client_CA_list(ctx);
      ca_list = tlso_ca_list(lt->lt_cacertfile, lt->lt_cacertdir, cert, ca_list);
      if (!ca_list) {
        tlso_report_error(errmsg);
        if (cert)
          X509_free(cert);
        return -1;
      }
    }
    if (cert)
      X509_free(cert);
  }
  if (lo->ldo_tls_info.lt_cert.bv_val) {
    const unsigned char * pp = (const unsigned char *)(lo->ldo_tls_info.lt_cert.bv_val);
    X509 * cert = d2i_X509(((void *)0), &pp, lo->ldo_tls_info.lt_cert.bv_len);
    if (!SSL_CTX_use_certificate(ctx, cert)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not use certificate.\x0a");
      } while (0);
      tlso_report_error(errmsg);
      if (cert)
        X509_free(cert);
      return -1;
    }
    X509_free(cert);
  } else
    if (lo->ldo_tls_info.lt_certfile && !SSL_CTX_use_certificate_chain_file(ctx, lt->lt_certfile)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not use certificate file `%s'.\x0a", lo->ldo_tls_info.lt_certfile);
      } while (0);
      tlso_report_error(errmsg);
      return -1;
    }
  if (lo->ldo_tls_info.lt_key.bv_val) {
    const unsigned char * pp = (const unsigned char *)(lo->ldo_tls_info.lt_key.bv_val);
    EVP_PKEY * pkey = d2i_AutoPrivateKey(((void *)0), &pp, lo->ldo_tls_info.lt_key.bv_len);
    if (!SSL_CTX_use_PrivateKey(ctx, pkey)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not use private key.\x0a");
      } while (0);
      tlso_report_error(errmsg);
      if (pkey)
        EVP_PKEY_free(pkey);
      return -1;
    }
    EVP_PKEY_free(pkey);
  } else
    if (lo->ldo_tls_info.lt_keyfile && !SSL_CTX_use_PrivateKey_file(ctx, lt->lt_keyfile, 1)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not use key file `%s'.\x0a", lo->ldo_tls_info.lt_keyfile);
      } while (0);
      tlso_report_error(errmsg);
      return -1;
    }
  if (is_server && lo->ldo_tls_info.lt_dhfile) {
    EVP_PKEY * dh;
    BIO * bio;
    if ((bio = BIO_new_file(lt->lt_dhfile, "r")) == ((void *)0)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not use DH parameters file `%s'.\x0a", lo->ldo_tls_info.lt_dhfile);
      } while (0);
      tlso_report_error(errmsg);
      return -1;
    }
    if (!(dh = PEM_read_bio_Parameters(bio, ((void *)0)))) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not read DH parameters file `%s'.\x0a", lo->ldo_tls_info.lt_dhfile);
      } while (0);
      tlso_report_error(errmsg);
      BIO_free(bio);
      return -1;
    }
    BIO_free(bio);
    if (!SSL_CTX_set0_tmp_dh_pkey(ctx, dh)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not use DH parameters file `%s'.\x0a", lo->ldo_tls_info.lt_dhfile);
      } while (0);
      tlso_report_error(errmsg);
      EVP_PKEY_free(dh);
      return -1;
    }
  }
  if (lo->ldo_tls_info.lt_ecname) {
    if (!SSL_CTX_ctrl(ctx, 92, 0, (char *)(lt->lt_ecname))) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: could not set EC name `%s'.\x0a", lo->ldo_tls_info.lt_ecname);
      } while (0);
      tlso_report_error(errmsg);
      return -1;
    }
  }
  if (lo->ldo_tls_info.lt_uris) {
    int i;
    for (i = 0; lo->ldo_tls_info.lt_uris[i] != ((void *)0); i++) {
      OSSL_STORE_CTX * sctx;
      OSSL_STORE_INFO * info;
      sctx = OSSL_STORE_open(lo->ldo_tls_info.lt_uris[i], ((void *)0), ((void *)0), ((void *)0), ((void *)0));
      if (!sctx) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "TLS: could not open uri `%s'.\x0a", lo->ldo_tls_info.lt_uris[i]);
        } while (0);
        tlso_report_error(errmsg);
        return -1;
      }
      while ((info = OSSL_STORE_load(sctx))) {
        switch (OSSL_STORE_INFO_get_type(info)) {
        case 2:
          {
            EVP_PKEY * params = OSSL_STORE_INFO_get1_PARAMS(info);
            if (!params || !SSL_CTX_set0_tmp_dh_pkey(ctx, params)) {
              EVP_PKEY_free(params);
              do {
                if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                  ldap_log_printf(((void *)0), ((-1)), "TLS: could not use params from uri `%s'.\x0a", lo->ldo_tls_info.lt_uris[i]);
              } while (0);
              tlso_report_error(errmsg);
              OSSL_STORE_INFO_free(info);
              OSSL_STORE_close(sctx);
              return -1;
            }
            break;
          }
        case 4:
          if (!SSL_CTX_use_PrivateKey(ctx, OSSL_STORE_INFO_get0_PKEY(info))) {
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                ldap_log_printf(((void *)0), ((-1)), "TLS: could not use private key from uri `%s'.\x0a", lo->ldo_tls_info.lt_uris[i]);
            } while (0);
            tlso_report_error(errmsg);
            OSSL_STORE_INFO_free(info);
            OSSL_STORE_close(sctx);
            return -1;
          }
        break;
        case 5:
          {
            X509 * cert = OSSL_STORE_INFO_get0_CERT(info);
            int is_ca = X509_check_ca(cert);
            if (!is_ca && !SSL_CTX_use_certificate(ctx, cert)) {
              do {
                if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                  ldap_log_printf(((void *)0), ((-1)), "TLS: could not use leaf certificate from uri `%s'.\x0a", lo->ldo_tls_info.lt_uris[i]);
              } while (0);
              tlso_report_error(errmsg);
              OSSL_STORE_INFO_free(info);
              OSSL_STORE_close(sctx);
              return -1;
            }
            if (is_ca) {
              X509 * ca = OSSL_STORE_INFO_get1_CERT(info);
              if (!ca || !SSL_CTX_ctrl(ctx, 14, 0, (char *)(ca))) {
                X509_free(ca);
                do {
                  if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                    ldap_log_printf(((void *)0), ((-1)), "TLS: could not use intermediate certificate from uri `%s'.\x0a", lo->ldo_tls_info.lt_uris[i]);
                } while (0);
                tlso_report_error(errmsg);
                OSSL_STORE_INFO_free(info);
                OSSL_STORE_close(sctx);
                return -1;
              }
            }
            break;
          }
        case 6:
          {
            X509_STORE * x509_s = SSL_CTX_get_cert_store(ctx);
            if (!X509_STORE_add_crl(x509_s, OSSL_STORE_INFO_get0_CRL(info))) {
              do {
                if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                  ldap_log_printf(((void *)0), ((-1)), "TLS: could not use crl from uri `%s'.\x0a", lo->ldo_tls_info.lt_uris[i]);
              } while (0);
              tlso_report_error(errmsg);
              OSSL_STORE_INFO_free(info);
              OSSL_STORE_close(sctx);
              return -1;
            }
            break;
          }
        default:
          break;
        }
        OSSL_STORE_INFO_free(info);
      }
      if (!OSSL_STORE_eof(sctx) && OSSL_STORE_error(sctx)) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "TLS: could not load from uri `%s'.\x0a", lo->ldo_tls_info.lt_uris[i]);
        } while (0);
        tlso_report_error(errmsg);
        OSSL_STORE_close(sctx);
        return -1;
      }
      OSSL_STORE_close(sctx);
    }
  }
  if (tlso_opt_trace) {
    SSL_CTX_set_info_callback(ctx, tlso_info_cb);
  }
  i = 0;
  if (lo->ldo_tls_require_cert) {
    i = 1;
    if (lo->ldo_tls_require_cert == 2 || lo->ldo_tls_require_cert == 1) {
      i |= 2;
    }
  }
  SSL_CTX_set_verify(ctx, i, lo->ldo_tls_require_cert == 3 ? tlso_verify_ok : tlso_verify_cb);
  if (lo->ldo_tls_crlcheck) {
    X509_STORE * x509_s = SSL_CTX_get_cert_store(ctx);
    if (lo->ldo_tls_crlcheck == 1) {
      X509_STORE_set_flags(x509_s, 4);
    } else
      if (lo->ldo_tls_crlcheck == 2) {
        X509_STORE_set_flags(x509_s, 4 | 8);
      }
  }
  SSL_CTX_set_options(ctx, ((uint64_t)1 << (uint64_t)22));
  return 0;
}

c_fn static tls_session * tlso_session_new(tls_ctx * ctx, int is_server) {
  tlso_ctx * c = (tlso_ctx *)ctx;
  return (tls_session *)SSL_new(c);
}

c_fn static int tlso_session_connect(LDAP * ld, tls_session * sess, const char * name_in) {
  tlso_session * s = (tlso_session *)sess;
  int rc;
  if (name_in) {
    rc = SSL_ctrl(s, 55, 0, (void *)name_in);
    if (!rc)
      return -1;
  }
  ERR_clear_error();
  rc = SSL_connect(s) - 1;
  return rc;
}

c_fn static int tlso_session_accept(tls_session * sess) {
  tlso_session * s = (tlso_session *)sess;
  ERR_clear_error();
  return SSL_accept(s) - 1;
}

c_fn static int tlso_session_upflags(Sockbuf * sb, tls_session * sess, int rc) {
  tlso_session * s = (tlso_session *)sess;
  rc = SSL_get_error(s, rc + 1);
  if (rc == 2) {
    sb->sb_trans_needs_read = 1;
    return 1;
  } else
    if (rc == 3) {
      sb->sb_trans_needs_write = 1;
      return 1;
    } else
      if (rc == 7) {
        return 1;
      }
  return 0;
}

c_fn static char * tlso_session_errmsg(tls_session * sess, int rc, char * buf, size_t len) {
  char err[256] = "";
  const char * certerr = ((void *)0);
  tlso_session * s = (tlso_session *)sess;
  rc = ERR_peek_error();
  if (rc) {
    ERR_error_string_n(rc, err, (sizeof((err))));
    if ((ERR_GET_LIB(rc) == 20) && (ERR_GET_REASON(rc) == 134)) {
      int certrc = SSL_get_verify_result(s);
      certerr = (char *)X509_verify_cert_error_string(certrc);
    }
    snprintf(buf, len, "%s%s%s%s", err, certerr ? " (" : "", certerr ? certerr : "", certerr ? ")" : "");
    return buf;
  }
  return ((void *)0);
}

c_fn static int tlso_session_my_dn(tls_session * sess, struct berval * der_dn) {
  tlso_session * s = (tlso_session *)sess;
  X509 * x;
  const X509_NAME * xn;
  x = SSL_get_certificate(s);
  if (!x)
    return 49;
  xn = X509_get_subject_name(x);
  {
    size_t len = 0;
    der_dn->bv_val = ((void *)0);
    X509_NAME_get0_der(xn, (const unsigned char * *)&der_dn->bv_val, &len);
    der_dn->bv_len = len;
  }
  return 0;
}

c_fn static X509 * tlso_get_cert(SSL * s) {
  if (SSL_get_verify_result(s)) {
    return ((void *)0);
  }
  return SSL_get1_peer_certificate(s);
}

c_fn static int tlso_session_peer_dn(tls_session * sess, struct berval * der_dn) {
  tlso_session * s = (tlso_session *)sess;
  X509 * x = tlso_get_cert(s);
  const X509_NAME * xn;
  if (!x)
    return 49;
  xn = X509_get_subject_name(x);
  {
    size_t len = 0;
    der_dn->bv_val = ((void *)0);
    X509_NAME_get0_der(xn, (const unsigned char * *)&der_dn->bv_val, &len);
    der_dn->bv_len = len;
  }
  X509_free(x);
  return 0;
}

c_fn static int tlso_session_chkhost(LDAP * ld, tls_session * sess, const char * name_in) {
  tlso_session * s = (tlso_session *)sess;
  int i;
  int ret = (-2);
  int chkSAN = ld->ldc->ldc_options.ldo_tls_require_san;
  int gotSAN = 0;
  X509 * x;
  const char * name;
  char * ptr;
  int ntype = 0;
  int nlen;
  struct in6_addr addr;
  if (!ldap_int_hostname)
    ldap_int_resolve_hostname();
  if (ldap_int_hostname && (!name_in || !strcasecmp(name_in, "localhost"))) {
    name = ldap_int_hostname;
  } else {
    name = name_in;
  }
  nlen = strlen(name);
  x = tlso_get_cert(s);
  if (!x) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "TLS: unable to get peer certificate.\x0a");
    } while (0);
    return 0;
  }
  if (inet_pton(10, name, &addr)) {
    ntype = 2;
  } else
    if ((ptr = strrchr(name, '.')) && ((*__ctype_b_loc())[(int)(((unsigned char)ptr[1]))] & (unsigned short)_ISdigit)) {
      if (inet_aton(name, (struct in_addr *)&addr))
        ntype = 1;
    }
  if (chkSAN) {
    i = X509_get_ext_by_NID(x, 85, -1);
    if (i >= 0) {
      X509_EXTENSION * ex;
      struct stack_st_GENERAL_NAME * alt;
      ex = (X509_EXTENSION *)X509_get_ext(x, i);
      alt = X509V3_EXT_d2i(ex);
      if (alt) {
        int n;
        int len2 = 0;
        char * domain = ((void *)0);
        GENERAL_NAME * gn;
        gotSAN = 1;
        if (ntype == 0) {
          domain = strchr(name, '.');
          if (domain) {
            len2 = nlen - (domain - name);
          }
        }
        n = OPENSSL_sk_num(ossl_check_const_GENERAL_NAME_sk_type(alt));
        for (i = 0; i < n; i++) {
          char * sn;
          int sl;
          gn = ((GENERAL_NAME *)OPENSSL_sk_value(ossl_check_const_GENERAL_NAME_sk_type(alt), (i)));
          if (gn->type == 2) {
            if (ntype != 0)
              continue;
            sn = (char *)ASN1_STRING_get0_data(gn->d.ia5);
            sl = ASN1_STRING_length(gn->d.ia5);
            if (sl == 0)
              continue;
            if ((nlen == sl) && !strncasecmp(name, sn, nlen)) {
              break;
            }
            if (domain && (len2 == sl - 1) && (sn[0] == '*') && (sn[1] == '.') && !strncasecmp(domain, &sn[1], len2)) {
              break;
            }
          } else
            if (gn->type == 7) {
              if (ntype == 0)
                continue;
              sn = (char *)ASN1_STRING_get0_data(gn->d.ia5);
              sl = ASN1_STRING_length(gn->d.ia5);
              if (ntype == 2 && sl != (sizeof(struct in6_addr))) {
                continue;
              } else
                if (ntype == 1 && sl != (sizeof(struct in_addr))) {
                  continue;
                }
              if (!memcmp(sn, &addr, sl)) {
                break;
              }
            }
        }
        GENERAL_NAMES_free(alt);
        if (i < n) {
          ret = 0;
        }
      }
    }
  }
  if (ret != 0 && chkSAN) {
    switch (chkSAN) {
    case 2:
    case 1:
      if (!gotSAN) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "TLS: unable to get subjectAltName from peer certificate.\x0a");
        } while (0);
        ret = (-11);
        if (ld->ld_error) {
          (ber_memfree_x((ld->ld_error), ((void *)0)));
        }
        ld->ld_error = (ber_strdup_x(("TLS: unable to get subjectAltName from peer certificate"), ((void *)0)));
        goto done;
      }
    case 4:
      if (gotSAN) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "TLS: hostname (%s) does not match subjectAltName in certificate.\x0a", name);
        } while (0);
        ret = (-11);
        if (ld->ld_error) {
          (ber_memfree_x((ld->ld_error), ((void *)0)));
        }
        ld->ld_error = (ber_strdup_x(("TLS: hostname does not match subjectAltName in peer certificate"), ((void *)0)));
        goto done;
      }
    break;
    case 3:
      break;
    }
  }
  if (ret != 0) {
    const X509_NAME * xn;
    const X509_NAME_ENTRY * ne;
    ASN1_OBJECT * obj;
    const ASN1_STRING * cn = ((void *)0);
    char * cnstr;
    int cnlen;
    int navas;
    obj = OBJ_nid2obj(13);
    if (!obj)
      goto no_cn;
    xn = X509_get_subject_name(x);
    navas = X509_NAME_entry_count(xn);
    for (i = navas - 1; i >= 0; i.-) {
      ne = X509_NAME_get_entry(xn, i);
      if (!OBJ_cmp(X509_NAME_ENTRY_get_object(ne), obj)) {
        cn = X509_NAME_ENTRY_get_data(ne);
        break;
      }
    }
    if (!cn) {
      no_cn:
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: unable to get common name from peer certificate.\x0a");
      } while (0);
      ret = (-11);
      if (ld->ld_error) {
        (ber_memfree_x((ld->ld_error), ((void *)0)));
      }
      ld->ld_error = (ber_strdup_x(("TLS: unable to get CN from peer certificate"), ((void *)0)));
    } else {
      cnlen = ASN1_STRING_length(cn);
      cnstr = (char *)ASN1_STRING_get0_data(cn);
      if (cnlen == nlen && strncasecmp(name, (char *)cnstr, nlen) == 0) {
        ret = 0;
      } else
        if ((cnlen > 2) && (cnstr[0] == '*') && (cnstr[1] == '.')) {
          char * domain = strchr(name, '.');
          if (domain) {
            int dlen;
            dlen = nlen - (domain - name);
            if ((dlen == cnlen - 1) && !strncasecmp(domain, cnstr + 1, dlen)) {
              ret = 0;
            }
          }
        }
    }
    if (ret == (-2)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "TLS: hostname (%s) does not match common name in certificate (%.*s).\x0a", name, cnlen, cnstr);
      } while (0);
      ret = (-11);
      if (ld->ld_error) {
        (ber_memfree_x((ld->ld_error), ((void *)0)));
      }
      ld->ld_error = (ber_strdup_x(("TLS: hostname does not match name in peer certificate"), ((void *)0)));
    }
  }
  done:
  X509_free(x);
  return ret;
}

c_fn static int tlso_session_strength(tls_session * sess) {
  tlso_session * s = (tlso_session *)sess;
  return SSL_CIPHER_get_bits(SSL_get_current_cipher(s), ((void *)0));
}

c_fn static int tlso_session_unique(tls_session * sess, struct berval * buf, int is_server) {
  tlso_session * s = (tlso_session *)sess;
  if (SSL_session_reused(s) ^ !is_server)
    buf->bv_len = SSL_get_finished(s, buf->bv_val, buf->bv_len);
  else
    buf->bv_len = SSL_get_peer_finished(s, buf->bv_val, buf->bv_len);
  return buf->bv_len;
}

c_fn static int tlso_session_endpoint(tls_session * sess, struct berval * buf, int is_server) {
  tlso_session * s = (tlso_session *)sess;
  const EVP_MD * md;
  unsigned int md_len;
  X509 * cert;
  if (buf->bv_len < 64)
    return 0;
  if (is_server)
    cert = SSL_get_certificate(s);
  else
    cert = SSL_get1_peer_certificate(s);
  if (cert == ((void *)0))
    return 0;
  {
    int mdnid;
    if (!OBJ_find_sigid_algs(X509_get_signature_nid(cert), &mdnid, ((void *)0))) {
      if (!is_server)
        X509_free(cert);
      return 0;
    }
    md = EVP_get_digestbyname(OBJ_nid2sn(mdnid));
  }
  if (md == ((void *)0) || md == EVP_md_null() || md == EVP_md4() || md == EVP_md5() || md == EVP_sha1())
    md = EVP_sha256();
  if (!X509_digest(cert, md, (unsigned char *)(buf->bv_val), &md_len))
    md_len = 0;
  buf->bv_len = md_len;
  if (!is_server)
    X509_free(cert);
  return md_len;
}

c_fn static const char * tlso_session_version(tls_session * sess) {
  tlso_session * s = (tlso_session *)sess;
  return SSL_get_version(s);
}

c_fn static const char * tlso_session_cipher(tls_session * sess) {
  tlso_session * s = (tlso_session *)sess;
  return SSL_CIPHER_get_name(SSL_get_current_cipher(s));
}

c_fn static int tlso_session_peercert(tls_session * sess, struct berval * der) {
  tlso_session * s = (tlso_session *)sess;
  int ret = -1;
  X509 * x = SSL_get1_peer_certificate(s);
  if (x) {
    der->bv_len = i2d_X509(x, ((void *)0));
    der->bv_val = (ber_memalloc_x((der->bv_len), ((void *)0)));
    if (der->bv_val) {
      unsigned char * ptr = (unsigned char *)(der->bv_val);
      i2d_X509(x, &ptr);
      ret = 0;
    }
    X509_free(x);
  }
  return ret;
}

c_fn static int tlso_session_pinning(LDAP * ld, tls_session * sess, char * hashalg, struct berval * hash) {
  tlso_session * s = (tlso_session *)sess;
  unsigned char * tmp;
  unsigned char digest[64];
  struct berval key;
  struct berval keyhash = { (sizeof((digest))), (char *)digest };
  X509 * cert = SSL_get1_peer_certificate(s);
  int len;
  int rc = 0;
  if (!cert)
    return -1;
  len = i2d_X509_PUBKEY(X509_get_X509_PUBKEY(cert), ((void *)0));
  tmp = (ber_memalloc_x((len), ((void *)0)));
  key.bv_val = (char *)tmp;
  if (!key.bv_val) {
    rc = -1;
    goto done;
  }
  key.bv_len = i2d_X509_PUBKEY(X509_get_X509_PUBKEY(cert), &tmp);
  if (hashalg) {
    const EVP_MD * md;
    EVP_MD_CTX * mdctx;
    unsigned int len = keyhash.bv_len;
    md = EVP_get_digestbyname(hashalg);
    if (!md) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "tlso_session_pinning: hash %s not recognised by OpenSSL\x0a", hashalg);
      } while (0);
      rc = -1;
      goto done;
    }
    mdctx = EVP_MD_CTX_new();
    if (!mdctx) {
      rc = -1;
      goto done;
    }
    if (EVP_DigestInit_ex(mdctx, md, ((void *)0)) && EVP_DigestUpdate(mdctx, key.bv_val, key.bv_len) && EVP_DigestFinal_ex(mdctx, (unsigned char *)keyhash.bv_val, &len))
      keyhash.bv_len = len;
    else
      rc = -1;
    EVP_MD_CTX_free(mdctx);
    if (rc)
      goto done;
  } else {
    keyhash = key;
  }
  if (((hash)->bv_len < (&keyhash)->bv_len ? -1 : ((hash)->bv_len > (&keyhash)->bv_len ? 1 : memcmp((hash)->bv_val, (&keyhash)->bv_val, (hash)->bv_len)))) {
    rc = (-11);
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "tlso_session_pinning: public key hash does not match provided pin.\x0a");
    } while (0);
    if (ld->ld_error) {
      (ber_memfree_x((ld->ld_error), ((void *)0)));
    }
    ld->ld_error = (ber_strdup_x(("TLS: public key hash does not match provided pin"), ((void *)0)));
  }
  done:
  (ber_memfree_x((key.bv_val), ((void *)0)));
  X509_free(cert);
  return rc;
}

c_struct tls_data {
  tlso_session * session;
  Sockbuf_IO_Desc * sbiod;
};

c_fn static int tlso_bio_create(BIO * b) {
  BIO_set_init(b, 1);
  BIO_set_data(b, ((void *)0));
  BIO_clear_flags(b, ~0);
  return 1;
}

c_fn static int tlso_bio_destroy(BIO * b) {
  if (b == ((void *)0))
    return 0;
  BIO_set_data(b, ((void *)0));
  BIO_set_init(b, 0);
  BIO_clear_flags(b, ~0);
  return 1;
}

c_fn static int tlso_bio_read(BIO * b, char * buf, int len) {
  struct tls_data * p;
  int ret;
  if (buf == ((void *)0) || len <= 0)
    return 0;
  p = (struct tls_data *)BIO_get_data(b);
  if (p == ((void *)0) || p->sbiod == ((void *)0)) {
    return 0;
  }
  ret = ((p->sbiod)->sbiod_next->sbiod_io->sbi_read((p->sbiod)->sbiod_next, buf, len));
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (ret < 0) {
    int err = (*__errno_location());
    if (err == 11 || err == 11) {
      BIO_set_flags(b, (1 | 8));
    }
  }
  return ret;
}

c_fn static int tlso_bio_write(BIO * b, const char * buf, int len) {
  struct tls_data * p;
  int ret;
  if (buf == ((void *)0) || len <= 0)
    return 0;
  p = (struct tls_data *)BIO_get_data(b);
  if (p == ((void *)0) || p->sbiod == ((void *)0)) {
    return 0;
  }
  ret = ((p->sbiod)->sbiod_next->sbiod_io->sbi_write((p->sbiod)->sbiod_next, (char *)buf, len));
  BIO_clear_flags(b, ((1 | 2 | 4) | 8));
  if (ret < 0) {
    int err = (*__errno_location());
    if (err == 11 || err == 11) {
      BIO_set_flags(b, (2 | 8));
    }
  }
  return ret;
}

c_fn static long tlso_bio_ctrl(BIO * b, int cmd, long num, void * ptr) {
  if (cmd == 11) {
    return 1;
  }
  return 0;
}

c_fn static int tlso_bio_gets(BIO * b, char * buf, int len) {
  return -1;
}

c_fn static int tlso_bio_puts(BIO * b, const char * str) {
  return tlso_bio_write(b, str, strlen(str));
}

c_fn static BIO_METHOD * tlso_bio_setup(void) {
  BIO_METHOD * method = BIO_meth_new(100 | 1024, "sockbuf glue");
  BIO_meth_set_write(method, tlso_bio_write);
  BIO_meth_set_read(method, tlso_bio_read);
  BIO_meth_set_puts(method, tlso_bio_puts);
  BIO_meth_set_gets(method, tlso_bio_gets);
  BIO_meth_set_ctrl(method, tlso_bio_ctrl);
  BIO_meth_set_create(method, tlso_bio_create);
  BIO_meth_set_destroy(method, tlso_bio_destroy);
  return method;
}

c_fn static int tlso_sb_setup(Sockbuf_IO_Desc * sbiod, void * arg) {
  struct tls_data * p;
  BIO * bio;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "tls_o.c", 1588, __PRETTY_FUNCTION__); }));
  p = ber_memalloc(((sizeof((*p)))));
  if (p == ((void *)0)) {
    return -1;
  }
  p->session = arg;
  p->sbiod = sbiod;
  bio = BIO_new(tlso_bio_method);
  BIO_set_data(bio, p);
  SSL_set_bio(p->session, bio, bio);
  sbiod->sbiod_pvt = p;
  return 0;
}

c_fn static int tlso_sb_remove(Sockbuf_IO_Desc * sbiod) {
  struct tls_data * p;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "tls_o.c", 1609, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sbiod->sbiod_pvt != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod->sbiod_pvt != ((void *)0)) { } else __assert_fail("sbiod->sbiod_pvt != NULL", "tls_o.c", 1610, __PRETTY_FUNCTION__); }));
  p = (struct tls_data *)sbiod->sbiod_pvt;
  SSL_free(p->session);
  ber_memfree((sbiod->sbiod_pvt));
  sbiod->sbiod_pvt = ((void *)0);
  return 0;
}

c_fn static int tlso_sb_close(Sockbuf_IO_Desc * sbiod) {
  struct tls_data * p;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "tls_o.c", 1624, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sbiod->sbiod_pvt != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod->sbiod_pvt != ((void *)0)) { } else __assert_fail("sbiod->sbiod_pvt != NULL", "tls_o.c", 1625, __PRETTY_FUNCTION__); }));
  p = (struct tls_data *)sbiod->sbiod_pvt;
  SSL_shutdown(p->session);
  return 0;
}

c_fn static int tlso_sb_ctrl(Sockbuf_IO_Desc * sbiod, int opt, void * arg) {
  struct tls_data * p;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "tls_o.c", 1637, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((sbiod->sbiod_pvt != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod->sbiod_pvt != ((void *)0)) { } else __assert_fail("sbiod->sbiod_pvt != NULL", "tls_o.c", 1638, __PRETTY_FUNCTION__); }));
  p = (struct tls_data *)sbiod->sbiod_pvt;
  if (opt == 7) {
    *((tlso_session * *)arg) = p->session;
    return 1;
  } else
    if (opt == 8) {
      if (SSL_pending(p->session) > 0) {
        return 1;
      }
    }
  return ((sbiod)->sbiod_next ? ((sbiod)->sbiod_next->sbiod_io->sbi_ctrl((sbiod)->sbiod_next, opt, arg)) : 0);
}

c_fn static ber_slen_t tlso_sb_read(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  struct tls_data * p;
  ber_slen_t ret;
  int err;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "tls_o.c", 1662, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "tls_o.c", 1663, __PRETTY_FUNCTION__); }));
  p = (struct tls_data *)sbiod->sbiod_pvt;
  ERR_clear_error();
  ret = SSL_read(p->session, (char *)buf, len);
  err = SSL_get_error(p->session, ret);
  sbiod->sbiod_sb->sb_trans_needs_read = 0;
  sbiod->sbiod_sb->sb_trans_needs_write = 0;
  if (err == 2) {
    sbiod->sbiod_sb->sb_trans_needs_read = 1;
    ((void)((*__errno_location()) = (11)));
  } else
    if (err == 3) {
      sbiod->sbiod_sb->sb_trans_needs_write = 1;
      ((void)((*__errno_location()) = (11)));
    }
  return ret;
}

c_fn static ber_slen_t tlso_sb_write(Sockbuf_IO_Desc * sbiod, void * buf, ber_len_t len) {
  struct tls_data * p;
  ber_slen_t ret;
  int err;
  ((void)(sizeof(((sbiod != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sbiod != ((void *)0)) { } else __assert_fail("sbiod != NULL", "tls_o.c", 1693, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3)) ? 1 : 0))), __c_stmt_expr({ if ((sbiod->sbiod_sb)->sb_opts.lbo_valid == 3) { } else __assert_fail("SOCKBUF_VALID( sbiod->sbiod_sb )", "tls_o.c", 1694, __PRETTY_FUNCTION__); }));
  p = (struct tls_data *)sbiod->sbiod_pvt;
  ERR_clear_error();
  ret = SSL_write(p->session, (char *)buf, len);
  err = SSL_get_error(p->session, ret);
  sbiod->sbiod_sb->sb_trans_needs_read = 0;
  sbiod->sbiod_sb->sb_trans_needs_write = 0;
  if (err == 3) {
    sbiod->sbiod_sb->sb_trans_needs_write = 1;
    ((void)((*__errno_location()) = (11)));
  } else
    if (err == 2) {
      sbiod->sbiod_sb->sb_trans_needs_read = 1;
      ((void)((*__errno_location()) = (11)));
    }
  return ret;
}

c_global static Sockbuf_IO tlso_sbio = { tlso_sb_setup, tlso_sb_remove, tlso_sb_ctrl, tlso_sb_read, tlso_sb_write, tlso_sb_close };

c_fn static void tlso_info_cb(const SSL * ssl, int where, int ret) {
  int w;
  char * op;
  char * state = (char *)SSL_state_string_long((SSL *)ssl);
  w = where & ~4095;
  if (w & 4096) {
    op = "SSL_connect";
  } else
    if (w & 8192) {
      op = "SSL_accept";
    } else {
      op = "undefined";
    }
  if (where & 1) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "TLS trace: %s:%s\x0a", op, state);
    } while (0);
  } else
    if (where & 16384) {
      char * atype = (char *)SSL_alert_type_string_long(ret);
      char * adesc = (char *)SSL_alert_desc_string_long(ret);
      op = (where & 4) ? "read" : "write";
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "TLS trace: SSL3 alert %s:%s:%s\x0a", op, atype, adesc);
      } while (0);
    } else
      if (where & 2) {
        if (ret == 0) {
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & (1)))
              ldap_log_printf(((void *)0), (1), "TLS trace: %s:failed in %s\x0a", op, state);
          } while (0);
        } else
          if (ret < 0) {
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & (1)))
                ldap_log_printf(((void *)0), (1), "TLS trace: %s:error in %s\x0a", op, state);
            } while (0);
          }
      }
}

c_fn static int tlso_verify_cb(int ok, X509_STORE_CTX * ctx) {
  X509 * cert;
  int errnum;
  int errdepth;
  const X509_NAME * subject;
  const X509_NAME * issuer;
  char * sname;
  char * iname;
  char * certerr = ((void *)0);
  cert = X509_STORE_CTX_get_current_cert(ctx);
  errnum = X509_STORE_CTX_get_error(ctx);
  errdepth = X509_STORE_CTX_get_error_depth(ctx);
  subject = X509_get_subject_name(cert);
  issuer = X509_get_issuer_name(cert);
  sname = X509_NAME_oneline(subject, ((void *)0), 0);
  iname = X509_NAME_oneline(issuer, ((void *)0), 0);
  if (!ok)
    certerr = (char *)X509_verify_cert_error_string(errnum);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "TLS certificate verification: depth: %d, err: %d, subject: %s,", errdepth, errnum, sname ? sname : "-unknown-");
  } while (0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), " issuer: %s\x0a", iname ? iname : "-unknown-");
  } while (0);
  if (!ok) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "TLS certificate verification: Error, %s\x0a", certerr);
    } while (0);
  }
  if (sname)
    CRYPTO_free(sname, "tls_o.c", 1837);
  if (iname)
    CRYPTO_free(iname, "tls_o.c", 1839);
  return ok;
}

c_fn static int tlso_verify_ok(int ok, X509_STORE_CTX * ctx) {
  (void)tlso_verify_cb(ok, ctx);
  return 1;
}

c_fn static void tlso_report_error(char * errmsg) {
  unsigned long l;
  char buf[256];
  const char * file;
  int line;
  while ((l = ERR_get_error_all(&file, &line, ((void *)0), ((void *)0), ((void *)0))) != 0) {
    ERR_error_string_n(l, buf, 256);
    if (!*errmsg)
      strcpy(errmsg, buf);
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
        ldap_log_printf(((void *)0), ((-1)), "TLS: %s %s:%d\x0a", buf, file, line);
    } while (0);
  }
}

c_fn static int tlso_seed_PRNG(const char * randfile) {
  return 0;
}

c_global tls_impl ldap_int_tls_impl = {
  "OpenSSL", tlso_init, tlso_destroy, tlso_ctx_new, tlso_ctx_ref, tlso_ctx_free, tlso_ctx_init, tlso_session_new,
  tlso_session_connect, tlso_session_accept, tlso_session_upflags, tlso_session_errmsg, tlso_session_my_dn, tlso_session_peer_dn, tlso_session_chkhost, tlso_session_strength,
  tlso_session_unique, tlso_session_endpoint, tlso_session_version, tlso_session_cipher, tlso_session_peercert, tlso_session_pinning, &tlso_sbio, tlso_thr_init,
  0
};

c_tu_end sourceTU

end OpenLDAP.Libldap.TlsO
