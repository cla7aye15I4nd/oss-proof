import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Init

open C99

c_tu_begin sourceTU "libraries/libldap/init.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __uid_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2 : 24;
  char _short_backupbuf[1];
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  struct _IO_FILE * * _prevchain;
  int _mode;
  int _unused3;
  __uint64_t _total_written;
  char _unused2[8];
};

c_pp "extern int fclose(FILE *) __attribute__((nonnull(1)));"
c_proto extern int fclose(FILE * __stream);

c_pp "extern FILE * fopen(const char *restrict, const char *restrict) __attribute__((malloc));"
c_proto extern FILE * fopen(const char * __filename, const char * __modes);

c_pp "extern int sprintf(char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sprintf(char * __s, const char * __format, ...);

c_pp "extern char * fgets(char *restrict, int, FILE *restrict) __attribute__((nonnull(3)));"
c_proto extern char * fgets(char * __s, int __n, FILE * __stream);

c_pp "extern int atoi(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern int atoi(const char * __nptr);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern inline int atoi(const char *) __attribute__((pure, nonnull(1), gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int atoi(const char * __nptr) {"
c_pp "  return (int)strtol(__nptr, (char * *)((void *)0), 10);"
c_pp "}"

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

c_pp "extern char * getenv(const char *) __attribute__((nothrow, nonnull(1)));"
c_proto extern char * getenv(const char * __name);

c_pp "extern __uid_t getuid(void) __attribute__((nothrow));"
c_proto extern __uid_t getuid(void);

c_pp "extern __uid_t geteuid(void) __attribute__((nothrow));"
c_proto extern __uid_t geteuid(void);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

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

c_enum {
  PTHREAD_MUTEX_TIMED_NP,
  PTHREAD_MUTEX_RECURSIVE_NP,
  PTHREAD_MUTEX_ERRORCHECK_NP,
  PTHREAD_MUTEX_ADAPTIVE_NP,
  PTHREAD_MUTEX_NORMAL = 0,
  PTHREAD_MUTEX_RECURSIVE = 1,
  PTHREAD_MUTEX_ERRORCHECK = 2,
  PTHREAD_MUTEX_DEFAULT = 0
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

c_proto extern int ldap_set_option(LDAP * ld, int option, const void * invalue);

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

c_proto extern int ldap_url_parselist(struct ldap_url_desc * * ludlist, const char * url);

c_proto extern void ldap_free_urllist(struct ldap_url_desc * ludlist);

c_proto extern char * ldap_pvt_get_fqdn(char * arg0);

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_proto extern int ldap_pvt_conf_option(char * cmd, char * opt, int userconf);

c_proto extern int ldap_pvt_tls_config(struct ldap * ld, int option, const char * arg);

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

c_global extern ldap_pvt_thread_mutex_t ldap_int_hostname_mutex;

c_global extern int ldap_int_stackguard;

c_global extern struct ldapoptions ldap_int_global_options;

c_proto extern void ldap_int_initialize(struct ldapoptions * arg0, int * arg1);

c_proto extern void ldap_int_initialize_global_options(struct ldapoptions * arg0, int * arg1);

c_proto extern void ldap_int_error_init(void);

c_proto extern void ldap_int_utils_init(void);

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_global extern char * ldap_int_hostname;

c_proto extern void ldap_int_resolve_hostname(void);

c_proto extern void ldap_int_tls_destroy(struct ldapoptions * lo);

c_global struct ldapoptions ldap_int_global_options = {
  0, 32768, 0, 0, 0, 0, { 0, 0 }, { 0, 0 },
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, { 0, { 0 }, 0, { { .__u6_addr8 = { 0, 0 } } }, 0 }, 0, 0, 0, {
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, { 0 }, { 0 }, { 0 }, 0, 0
  },
  0, 0, 0, 0, 0, 0, { 0, 0 }, { .__data = { 0, 0, 0, 0, PTHREAD_MUTEX_TIMED_NP, 0, 0, { ((void *)0), ((void *)0) } } }
};

c_struct ol_keyvalue {
  const char * key;
  int value;
};

c_global static const struct ol_keyvalue deref_kv[5] = { { "never", 0 }, { "searching", 1 }, { "finding", 2 }, { "always", 3 }, { ((void *)0), 0 } };

c_struct ol_attribute {
  int useronly;
  int type;
  const char * name;
  const void * data;
  size_t offset;
};

c_global static const struct ol_attribute attrs[31] = {
  { 0, 8, "TIMEOUT", ((void *)0), 20482 }, { 0, 8, "NETWORK_TIMEOUT", ((void *)0), 20485 }, { 0, 9, "VERSION", ((void *)0), 17 }, { 0, 3, "DEREF", deref_kv, __builtin_offsetof(struct ldapoptions, ldo_deref) }, { 0, 2, "REFHOPLIMIT", ((void *)0), __builtin_offsetof(struct ldapoptions, ldo_refhoplimit) }, { 0, 2, "SIZELIMIT", ((void *)0), __builtin_offsetof(struct ldapoptions, ldo_sizelimit) }, { 0, 2, "TIMELIMIT", ((void *)0), __builtin_offsetof(struct ldapoptions, ldo_timelimit) }, { 1, 4, "BINDDN", ((void *)0), __builtin_offsetof(struct ldapoptions, ldo_defbinddn) },
  { 0, 4, "BASE", ((void *)0), __builtin_offsetof(struct ldapoptions, ldo_defbase) }, { 0, 2, "PORT", ((void *)0), __builtin_offsetof(struct ldapoptions, ldo_defport) }, { 0, 5, "HOST", ((void *)0), 48 }, { 0, 5, "URI", ((void *)0), 20486 }, { 0, 5, "SOCKET_BIND_ADDRESSES", ((void *)0), 20500 }, { 0, 1, "REFERRALS", ((void *)0), 0 }, { 0, 9, "KEEPALIVE_IDLE", ((void *)0), 25344 }, { 0, 9, "KEEPALIVE_PROBES", ((void *)0), 25345 },
  { 0, 9, "KEEPALIVE_INTERVAL", ((void *)0), 25346 }, { 1, 7, "TLS_CERT", ((void *)0), 24580 }, { 1, 7, "TLS_KEY", ((void *)0), 24581 }, { 0, 7, "TLS_CACERT", ((void *)0), 24578 }, { 0, 7, "TLS_CACERTDIR", ((void *)0), 24579 }, { 0, 7, "TLS_REQCERT", ((void *)0), 24582 }, { 0, 7, "TLS_REQSAN", ((void *)0), 24602 }, { 0, 7, "TLS_RANDFILE", ((void *)0), 24585 },
  { 0, 7, "TLS_CIPHER_SUITE", ((void *)0), 24584 }, { 0, 7, "TLS_PROTOCOL_MIN", ((void *)0), 24583 }, { 0, 7, "TLS_PROTOCOL_MAX", ((void *)0), 24603 }, { 0, 7, "TLS_PEERKEY_HASH", ((void *)0), 24601 }, { 0, 7, "TLS_ECNAME", ((void *)0), 24594 }, { 0, 7, "TLS_CRLCHECK", ((void *)0), 24587 }, { 0, 0, ((void *)0), ((void *)0), 0 }
};

c_fn static int ldap_int_conf_option(struct ldapoptions * gopts, char * cmd, char * opt, int userconf) {
  int i;
  for (i = 0; attrs[i].type != 0; i++) {
    void * p;
    if (!userconf && attrs[i].useronly) {
      continue;
    }
    if (strcasecmp(cmd, attrs[i].name) != 0) {
      continue;
    }
    switch (attrs[i].type) {
    case 1:
      if ((strcasecmp(opt, "on") == 0) || (strcasecmp(opt, "yes") == 0) || (strcasecmp(opt, "true") == 0)) {
        ((gopts)->ldo_booleans |= ((unsigned long)1 << (attrs[i].offset)));
      } else {
        ((gopts)->ldo_booleans &= ~((unsigned long)1 << (attrs[i].offset)));
      }
    break;
    case 2:
      {
        char * next;
        long l;
        p = &((char *)gopts)[attrs[i].offset];
        l = strtol(opt, &next, 10);
        if (next != opt && next[0] == '\x00') {
          *(int *)p = l;
        }
      }
    break;
    case 3:
      {
        const struct ol_keyvalue * kv;
        for (kv = attrs[i].data; kv->key != ((void *)0); kv++) {
          if (strcasecmp(opt, kv->key) == 0) {
            p = &((char *)gopts)[attrs[i].offset];
            *(int *)p = kv->value;
            break;
          }
        }
      }
    break;
    case 4:
      p = &((char *)gopts)[attrs[i].offset];
    if (*(char * *)p != ((void *)0))
      (ber_memfree_x((*(char * *)p), ((void *)0)));
    *(char * *)p = (ber_strdup_x((opt), ((void *)0)));
    break;
    case 5:
      ldap_set_option(((void *)0), attrs[i].offset, opt);
    break;
    case 6:
      break;
    case 7:
      ldap_pvt_tls_config(((void *)0), attrs[i].offset, opt);
    break;
    case 8:
      {
        struct timeval tv;
        char * next;
        tv.tv_usec = 0;
        tv.tv_sec = strtol(opt, &next, 10);
        if (next != opt) {
          if (next[0] == '.') {
            int digits;
            opt = next + 1;
            tv.tv_usec = strtol(opt, &next, 10);
            digits = next - opt;
            while (digits > 6) {
              tv.tv_usec /= 10;
              digits.-;
            }
            while (digits < 6) {
              tv.tv_usec *= 10;
              digits++;
            }
          }
          if (next[0] == '\x00' && (tv.tv_sec > 0 || tv.tv_usec > 0))
            (void)ldap_set_option(((void *)0), attrs[i].offset, (const void *)&tv);
        }
      }
    break;
    case 9:
      {
        long l;
        char * next;
        l = strtol(opt, &next, 10);
        if (next != opt && next[0] == '\x00' && l > 0 && (long)((int)l) == l) {
          int v = (int)l;
          (void)ldap_set_option(((void *)0), attrs[i].offset, (const void *)&v);
        }
      }
    break;
    }
    break;
  }
  if (attrs[i].type == 0) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_pvt_tls_config: unknown option '%s'", cmd);
    } while (0);
    return 1;
  }
  return 0;
}

c_fn int ldap_pvt_conf_option(char * cmd, char * opt, int userconf) {
  struct ldapoptions * gopts;
  int rc = (-1);
  gopts = (&ldap_int_global_options);
  if (((void *)0) == gopts) {
    return (-10);
  }
  if (gopts->ldo_valid != 1) {
    ldap_int_initialize(gopts, ((void *)0));
    if (gopts->ldo_valid != 1)
      return (-2);
  }
  return ldap_int_conf_option(gopts, cmd, opt, userconf);
}

c_fn static void openldap_ldap_init_w_conf(const char * file, int userconf) {
  char linebuf[2048];
  FILE * fp;
  int i;
  char * cmd;
  char * opt;
  char * start;
  char * end;
  struct ldapoptions * gopts;
  if ((gopts = (&ldap_int_global_options)) == ((void *)0)) {
    return;
  }
  if (file == ((void *)0)) {
    return;
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_init: trying %s\x0a", file);
  } while (0);
  fp = fopen(file, "r");
  if (fp == ((void *)0)) {
    return;
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_init: using %s\x0a", file);
  } while (0);
  while ((start = fgets(linebuf, (sizeof((linebuf))), fp)) != ((void *)0)) {
    if (*start == '#')
      continue;
    while ((*start != '\x00') && ((*__ctype_b_loc())[(int)(((unsigned char)*start))] & (unsigned short)_ISspace))
      start++;
    if (*start == '\x00')
      continue;
    end = &start[strlen(start) - 1];
    while (((*__ctype_b_loc())[(int)(((unsigned char)*end))] & (unsigned short)_ISspace))
      end.-;
    end[1] = '\x00';
    if (*start == '\x00')
      continue;
    cmd = start;
    while ((*start != '\x00') && !((*__ctype_b_loc())[(int)(((unsigned char)*start))] & (unsigned short)_ISspace)) {
      start++;
    }
    if (*start == '\x00') {
      continue;
    }
    *start++ = '\x00';
    while (((*__ctype_b_loc())[(int)(((unsigned char)*start))] & (unsigned short)_ISspace))
      start++;
    opt = start;
    ldap_int_conf_option(gopts, cmd, opt, userconf);
  }
  fclose(fp);
}

c_fn static void openldap_ldap_init_w_sysconf(const char * file) {
  openldap_ldap_init_w_conf(file, 0);
}

c_fn static void openldap_ldap_init_w_userconf(const char * file) {
  char * home;
  char * path = ((void *)0);
  if (file == ((void *)0)) {
    return;
  }
  home = getenv("HOME");
  if (home != ((void *)0)) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_init: HOME env is %s\x0a", home);
    } while (0);
    path = (ber_memalloc_x((strlen(home) + strlen(file) + (sizeof(("/.")))), ((void *)0)));
  } else {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_init: HOME env is NULL\x0a");
    } while (0);
  }
  if (home != ((void *)0) && path != ((void *)0)) {
    sprintf(path, "%s/%s", home, file);
    openldap_ldap_init_w_conf(path, 1);
    sprintf(path, "%s/.%s", home, file);
    openldap_ldap_init_w_conf(path, 1);
  }
  if (path != ((void *)0)) {
    (ber_memfree_x((path), ((void *)0)));
  }
  openldap_ldap_init_w_conf(file, 1);
}

c_fn static void openldap_ldap_init_w_env(struct ldapoptions * gopts, const char * prefix) {
  char buf[30];
  int len;
  int i;
  void * p;
  char * value;
  if (prefix == ((void *)0)) {
    prefix = "LDAP";
  }
  strncpy(buf, prefix, 8);
  buf[8] = '\x00';
  len = strlen(buf);
  for (i = 0; attrs[i].type != 0; i++) {
    strcpy(&buf[len], attrs[i].name);
    value = getenv(buf);
    if (value == ((void *)0)) {
      continue;
    }
    switch (attrs[i].type) {
    case 1:
      if ((strcasecmp(value, "on") == 0) || (strcasecmp(value, "yes") == 0) || (strcasecmp(value, "true") == 0)) {
        ((gopts)->ldo_booleans |= ((unsigned long)1 << (attrs[i].offset)));
      } else {
        ((gopts)->ldo_booleans &= ~((unsigned long)1 << (attrs[i].offset)));
      }
    break;
    case 2:
      p = &((char *)gopts)[attrs[i].offset];
    *(int *)p = atoi(value);
    break;
    case 3:
      {
        const struct ol_keyvalue * kv;
        for (kv = attrs[i].data; kv->key != ((void *)0); kv++) {
          if (strcasecmp(value, kv->key) == 0) {
            p = &((char *)gopts)[attrs[i].offset];
            *(int *)p = kv->value;
            break;
          }
        }
      }
    break;
    case 4:
      p = &((char *)gopts)[attrs[i].offset];
    if (*(char * *)p != ((void *)0))
      (ber_memfree_x((*(char * *)p), ((void *)0)));
    if (*value == '\x00') {
      *(char * *)p = ((void *)0);
    } else {
      *(char * *)p = (ber_strdup_x((value), ((void *)0)));
    }
    break;
    case 5:
      ldap_set_option(((void *)0), attrs[i].offset, value);
    break;
    case 6:
      break;
    case 7:
      ldap_pvt_tls_config(((void *)0), attrs[i].offset, value);
    break;
    case 8:
      {
        struct timeval tv;
        char * next;
        tv.tv_usec = 0;
        tv.tv_sec = strtol(value, &next, 10);
        if (next != value && next[0] == '\x00' && tv.tv_sec > 0) {
          (void)ldap_set_option(((void *)0), attrs[i].offset, (const void *)&tv);
        }
      }
    break;
    case 9:
      {
        long l;
        char * next;
        l = strtol(value, &next, 10);
        if (next != value && next[0] == '\x00' && l > 0 && (long)((int)l) == l) {
          int v = (int)l;
          (void)ldap_set_option(((void *)0), attrs[i].offset, (const void *)&v);
        }
      }
    break;
    }
  }
}

c_pp "static void ldap_int_destroy_global_options(void) __attribute__((destructor));"
c_proto static void ldap_int_destroy_global_options(void);

c_fn static void ldap_int_destroy_global_options(void) {
  struct ldapoptions * gopts = (&ldap_int_global_options);
  if (gopts == ((void *)0))
    return;
  gopts->ldo_valid = 0;
  if (gopts->ldo_defludp) {
    ldap_free_urllist(gopts->ldo_defludp);
    gopts->ldo_defludp = ((void *)0);
  }
  if (gopts->ldo_local_ip_addrs.local_ip_addrs) {
    (ber_memfree_x((gopts->ldo_local_ip_addrs.local_ip_addrs), ((void *)0)));
    gopts->ldo_local_ip_addrs.local_ip_addrs = ((void *)0);
  }
  if (ldap_int_hostname) {
    (ber_memfree_x((ldap_int_hostname), ((void *)0)));
    ldap_int_hostname = ((void *)0);
  }
  ldap_int_tls_destroy(gopts);
}

c_fn void ldap_int_initialize_global_options(struct ldapoptions * gopts, int * dbglvl) {
  if (dbglvl)
    gopts->ldo_debug = *dbglvl;
  else
    gopts->ldo_debug = 0;
  gopts->ldo_version = 2;
  gopts->ldo_deref = 0;
  gopts->ldo_timelimit = 0;
  gopts->ldo_sizelimit = 0;
  gopts->ldo_tm_api.tv_sec = -1;
  gopts->ldo_tm_net.tv_sec = -1;
  memset(&gopts->ldo_local_ip_addrs, 0, (sizeof((gopts->ldo_local_ip_addrs))));
  ldap_url_parselist(&gopts->ldo_defludp, "ldap://localhost/");
  gopts->ldo_defport = 389;
  gopts->ldo_refhoplimit = 5;
  gopts->ldo_rebind_proc = ((void *)0);
  gopts->ldo_rebind_params = ((void *)0);
  ((gopts)->ldo_booleans = 0);
  ((gopts)->ldo_booleans |= ((unsigned long)1 << (0)));
  gopts->ldo_tls_connect_cb = ((void *)0);
  gopts->ldo_tls_connect_arg = ((void *)0);
  gopts->ldo_tls_require_cert = 2;
  gopts->ldo_tls_require_san = 3;
  gopts->ldo_keepalive_probes = 0;
  gopts->ldo_keepalive_interval = 0;
  gopts->ldo_keepalive_idle = 0;
  gopts->ldo_tcp_user_timeout = 0;
  ldap_pvt_thread_mutex_init(&gopts->ldo_mutex);
  gopts->ldo_valid = 1;
  return;
}

c_global char * ldap_int_hostname = ((void *)0);

c_fn void ldap_int_resolve_hostname(void) {
  static int resolved = 0;
  ldap_pvt_thread_mutex_lock(&ldap_int_hostname_mutex);
  if (!resolved) {
    char * name = ldap_int_hostname;
    ldap_int_hostname = ldap_pvt_get_fqdn(name);
    if (name != ((void *)0) && name != ldap_int_hostname) {
      (ber_memfree_x((name), ((void *)0)));
    }
    resolved = 1;
  }
  ldap_pvt_thread_mutex_unlock(&ldap_int_hostname_mutex);
}

c_global int ldap_int_stackguard;

c_fn void ldap_int_initialize(struct ldapoptions * gopts, int * dbglvl) {
  static ldap_pvt_thread_mutex_t init_mutex;
  ((void)0);
  ldap_pvt_thread_mutex_lock(&init_mutex);
  if (gopts->ldo_valid == 1) {
    goto done;
  }
  ldap_int_error_init();
  ldap_int_utils_init();
  ldap_int_initialize_global_options(gopts, dbglvl);
  if (getenv("LDAPNOINIT") != ((void *)0)) {
    goto done;
  }
  if (getenv("LDAPSTACKGUARD") != ((void *)0)) {
    ldap_int_stackguard = 1;
  }
  openldap_ldap_init_w_sysconf("/usr/local/etc/openldap/ldap.conf");
  if (geteuid() != getuid())
    goto done;
  openldap_ldap_init_w_userconf("ldaprc");
  {
    char * altfile = getenv("LDAPCONF");
    if (altfile != ((void *)0)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_init: %s env is %s\x0a", "LDAPCONF", altfile);
      } while (0);
      openldap_ldap_init_w_sysconf(altfile);
    } else
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_init: %s env is NULL\x0a", "LDAPCONF");
      } while (0);
  }
  {
    char * altfile = getenv("LDAPRC");
    if (altfile != ((void *)0)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_init: %s env is %s\x0a", "LDAPRC", altfile);
      } while (0);
      openldap_ldap_init_w_userconf(altfile);
    } else
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_init: %s env is NULL\x0a", "LDAPRC");
      } while (0);
  }
  openldap_ldap_init_w_env(gopts, ((void *)0));
  done:
  ;
  ldap_pvt_thread_mutex_unlock(&init_mutex);
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Init
