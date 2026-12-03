import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.LdapSync

open C99

c_tu_begin sourceTU "libraries/libldap/ldap_sync.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef __time_t time_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_typedef int ber_int_t;

c_typedef unsigned int ber_uint_t;

c_typedef unsigned long ber_tag_t;

c_typedef int ber_socket_t;

c_typedef unsigned long ber_len_t;

c_typedef long ber_slen_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_typedef BerValue * BerVarray;

c_proto extern ber_tag_t ber_peek_tag(BerElement * ber, ber_len_t * len);

c_proto extern ber_tag_t ber_scanf(BerElement * ber, const char * fmt, ...);

c_proto extern int ber_printf(BerElement * ber, const char * fmt, ...);

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern BerElement * ber_alloc_t(int beroptions);

c_proto extern BerElement * ber_init(struct berval * bv);

c_proto extern int ber_flatten2(BerElement * ber, struct berval * bv, int alloc);

c_proto extern void ber_bvfree(struct berval * bv);

c_proto extern struct berval * ber_bvreplace(struct berval * dst, const struct berval * src);

c_proto extern void ber_bvarray_free(BerVarray p);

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

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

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

c_fwd struct ldap_sync_t;

c_typedef struct ldap_sync_t ldap_sync_t;

c_typedef enum { LDAP_SYNC_CAPI_NONE = -1, LDAP_SYNC_CAPI_PHASE_FLAG = 16U, LDAP_SYNC_CAPI_IDSET_FLAG = 32U, LDAP_SYNC_CAPI_DONE_FLAG = 64U, LDAP_SYNC_CAPI_PRESENT = 0, LDAP_SYNC_CAPI_ADD = 1, LDAP_SYNC_CAPI_MODIFY = 2, LDAP_SYNC_CAPI_DELETE = 3, LDAP_SYNC_CAPI_PRESENTS = 16, LDAP_SYNC_CAPI_DELETES = 19, LDAP_SYNC_CAPI_PRESENTS_IDSET = 48, LDAP_SYNC_CAPI_DELETES_IDSET = 51, LDAP_SYNC_CAPI_DONE = 80 } ldap_sync_refresh_t;

c_typedef int (*ldap_sync_search_entry_f)(ldap_sync_t *, LDAPMessage *, struct berval *, ldap_sync_refresh_t);

c_typedef int (*ldap_sync_search_reference_f)(ldap_sync_t *, LDAPMessage *);

c_typedef int (*ldap_sync_intermediate_f)(ldap_sync_t *, LDAPMessage *, BerVarray, ldap_sync_refresh_t);

c_typedef int (*ldap_sync_search_result_f)(ldap_sync_t *, LDAPMessage *, int);

c_struct ldap_sync_t {
  char * ls_base;
  int ls_scope;
  char * ls_filter;
  char * * ls_attrs;
  int ls_timelimit;
  int ls_sizelimit;
  int ls_timeout;
  ldap_sync_search_entry_f ls_search_entry;
  ldap_sync_search_reference_f ls_search_reference;
  ldap_sync_intermediate_f ls_intermediate;
  ldap_sync_search_result_f ls_search_result;
  void * ls_private;
  LDAP * ls_ld;
  int ls_msgid;
  int ls_reloadHint;
  struct berval ls_cookie;
  ldap_sync_refresh_t ls_refreshPhase;
};

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

c_proto extern void ldap_controls_free(LDAPControl * * ctrls);

c_proto extern int ldap_parse_intermediate(LDAP * ld, LDAPMessage * res, char * * retoidp, struct berval * * retdatap, LDAPControl * * * serverctrls, int freeit);

c_proto extern int ldap_parse_result(LDAP * ld, LDAPMessage * res, int * errcodep, char * * matcheddnp, char * * diagmsgp, char * * * referralsp, LDAPControl * * * serverctrls, int freeit);

c_proto extern LDAPMessage * ldap_first_message(LDAP * ld, LDAPMessage * chain);

c_proto extern LDAPMessage * ldap_next_message(LDAP * ld, LDAPMessage * msg);

c_proto extern int ldap_get_entry_controls(LDAP * ld, LDAPMessage * entry, LDAPControl * * * serverctrls);

c_proto extern int ldap_result(LDAP * ld, int msgid, int all, struct timeval * timeout, LDAPMessage * * result);

c_proto extern int ldap_msgtype(LDAPMessage * lm);

c_proto extern int ldap_msgfree(LDAPMessage * lm);

c_proto extern int ldap_search_ext(LDAP * ld, const char * base, int scope, const char * filter, char * * attrs, int attrsonly, LDAPControl * * serverctrls, LDAPControl * * clientctrls, struct timeval * timeout, int sizelimit, int * msgidp);

c_proto extern int ldap_unbind_ext(LDAP * ld, LDAPControl * * serverctrls, LDAPControl * * clientctrls);

c_proto extern void * ldap_memalloc(ber_len_t s);

c_proto extern void ldap_memfree(void * p);

c_proto extern ldap_sync_t * ldap_sync_initialize(ldap_sync_t * ls);

c_proto extern void ldap_sync_destroy(ldap_sync_t * ls, int freeit);

c_proto extern int ldap_sync_init(ldap_sync_t * ls, int mode);

c_proto extern int ldap_sync_init_refresh_only(ldap_sync_t * ls);

c_proto extern int ldap_sync_init_refresh_and_persist(ldap_sync_t * ls);

c_proto extern int ldap_sync_poll(ldap_sync_t * ls);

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

c_fn ldap_sync_t * ldap_sync_initialize(ldap_sync_t * ls_in) {
  ldap_sync_t * ls = ls_in;
  if (ls == ((void *)0)) {
    ls = ldap_memalloc((sizeof(ldap_sync_t)));
    if (ls == ((void *)0)) {
      return ((void *)0);
    }
  }
  memset(ls, 0, (sizeof(ldap_sync_t)));
  ls->ls_scope = ((ber_int_t)2);
  ls->ls_timeout = -1;
  return ls;
}

c_fn void ldap_sync_destroy(ldap_sync_t * ls, int freeit) {
  ((void)(sizeof(((ls != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ls != ((void *)0)) { } else __assert_fail("ls != NULL", "ldap_sync.c", 82, __PRETTY_FUNCTION__); }));
  if (ls->ls_base != ((void *)0)) {
    ldap_memfree(ls->ls_base);
    ls->ls_base = ((void *)0);
  }
  if (ls->ls_filter != ((void *)0)) {
    ldap_memfree(ls->ls_filter);
    ls->ls_filter = ((void *)0);
  }
  if (ls->ls_attrs != ((void *)0)) {
    int i;
    for (i = 0; ls->ls_attrs[i] != ((void *)0); i++) {
      ldap_memfree(ls->ls_attrs[i]);
    }
    ldap_memfree(ls->ls_attrs);
    ls->ls_attrs = ((void *)0);
  }
  if (ls->ls_ld != ((void *)0)) {
    (void)ldap_unbind_ext(ls->ls_ld, ((void *)0), ((void *)0));
    ls->ls_ld = ((void *)0);
  }
  if (ls->ls_cookie.bv_val != ((void *)0)) {
    ldap_memfree(ls->ls_cookie.bv_val);
    ls->ls_cookie.bv_val = ((void *)0);
  }
  if (freeit) {
    ldap_memfree(ls);
  }
}

c_fn static int ldap_sync_search_entry(ldap_sync_t * ls, LDAPMessage * res) {
  LDAPControl * * ctrls = ((void *)0);
  int rc = 80;
  int i;
  BerElement * ber = ((void *)0);
  struct berval entryUUID = { 0, 0 };
  struct berval cookie = { 0, 0 };
  int state = -1;
  ber_len_t len;
  ldap_sync_refresh_t phase;
  ((void)(sizeof(((ls != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ls != ((void *)0)) { } else __assert_fail("ls != NULL", "ldap_sync.c", 142, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((res != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (res != ((void *)0)) { } else __assert_fail("res != NULL", "ldap_sync.c", 143, __PRETTY_FUNCTION__); }));
  phase = ls->ls_refreshPhase;
  ldap_get_entry_controls(ls->ls_ld, res, &ctrls);
  if (ctrls == ((void *)0)) {
    goto done;
  }
  for (i = 0; ctrls[i] != ((void *)0); i++) {
    if (strcmp(ctrls[i]->ldctl_oid, "1.3.6.1.4.1.4203.1.9.1.2") == 0) {
      break;
    }
  }
  if (ctrls[i] == ((void *)0)) {
    goto done;
  }
  if (ctrls[i]->ldctl_value.bv_val == ((void *)0)) {
    goto done;
  }
  ber = ber_init(&ctrls[i]->ldctl_value);
  if (ber == ((void *)0)) {
    goto done;
  }
  if (ber_scanf(ber, "{em", &state, &entryUUID) == ((ber_tag_t)-1) || entryUUID.bv_len == 0) {
    goto done;
  }
  if (ber_peek_tag(ber, &len) == ((ber_tag_t)4U)) {
    if (ber_scanf(ber, "m}", &cookie) == ((ber_tag_t)-1)) {
      goto done;
    }
    if (cookie.bv_val != ((void *)0)) {
      ber_bvreplace(&ls->ls_cookie, &cookie);
    }
  }
  switch (state) {
  case 0:
  case 3:
  case 1:
  case 2:
    phase = state;
  break;
  default:
    goto done;
  }
  rc = ls->ls_search_entry ? ls->ls_search_entry(ls, res, &entryUUID, phase) : 0;
  done:
  ;
  if (ber != ((void *)0)) {
    ber_free(ber, 1);
  }
  if (ctrls != ((void *)0)) {
    ldap_controls_free(ctrls);
  }
  return rc;
}

c_fn static int ldap_sync_search_reference(ldap_sync_t * ls, LDAPMessage * res) {
  int rc = 0;
  ((void)(sizeof(((ls != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ls != ((void *)0)) { } else __assert_fail("ls != NULL", "ldap_sync.c", 256, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((res != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (res != ((void *)0)) { } else __assert_fail("res != NULL", "ldap_sync.c", 257, __PRETTY_FUNCTION__); }));
  if (ls->ls_search_reference) {
    rc = ls->ls_search_reference(ls, res);
  }
  return rc;
}

c_fn static int ldap_sync_search_result(ldap_sync_t * ls, LDAPMessage * res) {
  int err;
  char * matched = ((void *)0);
  char * msg = ((void *)0);
  LDAPControl * * ctrls = ((void *)0);
  int rc;
  int refreshDeletes = -1;
  ((void)(sizeof(((ls != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ls != ((void *)0)) { } else __assert_fail("ls != NULL", "ldap_sync.c", 283, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((res != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (res != ((void *)0)) { } else __assert_fail("res != NULL", "ldap_sync.c", 284, __PRETTY_FUNCTION__); }));
  rc = ldap_parse_result(ls->ls_ld, res, &err, &matched, &msg, ((void *)0), &ctrls, 0);
  if (rc == 0) {
    rc = err;
  }
  ls->ls_refreshPhase = LDAP_SYNC_CAPI_DONE;
  switch (rc) {
  case 0:
    {
      int i;
      BerElement * ber = ((void *)0);
      ber_len_t len;
      struct berval cookie = { 0, 0 };
      rc = 80;
      if (ctrls == ((void *)0)) {
        goto done;
      }
      for (i = 0; ctrls[i] != ((void *)0); i++) {
        if (strcmp(ctrls[i]->ldctl_oid, "1.3.6.1.4.1.4203.1.9.1.3") == 0) {
          break;
        }
      }
      if (ctrls[i] == ((void *)0)) {
        goto done;
      }
      if (ctrls[i]->ldctl_value.bv_val == ((void *)0)) {
    goto done;
  }
  ber = ber_init(&ctrls[i]->ldctl_value);
      if (ber == ((void *)0)) {
        goto done;
      }
      if (ber_scanf(ber, "{") == ((ber_tag_t)-1)) {
        goto ber_done;
      }
      if (ber_peek_tag(ber, &len) == ((ber_tag_t)4U)) {
        if (ber_scanf(ber, "m", &cookie) == ((ber_tag_t)-1)) {
          goto ber_done;
        }
        if (cookie.bv_val != ((void *)0)) {
          ber_bvreplace(&ls->ls_cookie, &cookie);
        }
      }
      refreshDeletes = 0;
      if (ber_peek_tag(ber, &len) == ((ber_tag_t)1U)) {
        if (ber_scanf(ber, "b", &refreshDeletes) == ((ber_tag_t)-1)) {
          goto ber_done;
        }
        if (refreshDeletes) {
          refreshDeletes = 1;
        }
      }
      if (ber_scanf(ber, "}") != ((ber_tag_t)-1)) {
        rc = 0;
      }
      ber_done:
      ;
      ber_free(ber, 1);
      if (rc != 0) {
        break;
      }
      switch (refreshDeletes) {
      case 0:
        ls->ls_refreshPhase = LDAP_SYNC_CAPI_PRESENTS;
      break;
      default:
        ls->ls_refreshPhase = LDAP_SYNC_CAPI_DELETES;
      break;
      }
    }
  case 4096:
    if (ls->ls_search_result) {
      err = ls->ls_search_result(ls, res, refreshDeletes);
    }
  break;
  }
  done:
  ;
  if (matched != ((void *)0)) {
    ldap_memfree(matched);
  }
  if (msg != ((void *)0)) {
    ldap_memfree(msg);
  }
  if (ctrls != ((void *)0)) {
    ldap_controls_free(ctrls);
  }
  ls->ls_refreshPhase = LDAP_SYNC_CAPI_DONE;
  return rc;
}

c_fn static int ldap_sync_search_intermediate(ldap_sync_t * ls, LDAPMessage * res, int * refreshDone) {
  int rc;
  char * retoid = ((void *)0);
  struct berval * retdata = ((void *)0);
  BerElement * ber = ((void *)0);
  ber_len_t len;
  ber_tag_t syncinfo_tag;
  struct berval cookie;
  int refreshDeletes = 0;
  BerVarray syncUUIDs = ((void *)0);
  ldap_sync_refresh_t phase;
  ((void)(sizeof(((ls != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ls != ((void *)0)) { } else __assert_fail("ls != NULL", "ldap_sync.c", 444, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((res != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (res != ((void *)0)) { } else __assert_fail("res != NULL", "ldap_sync.c", 445, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((refreshDone != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (refreshDone != ((void *)0)) { } else __assert_fail("refreshDone != NULL", "ldap_sync.c", 446, __PRETTY_FUNCTION__); }));
  *refreshDone = 0;
  rc = ldap_parse_intermediate(ls->ls_ld, res, &retoid, &retdata, ((void *)0), 0);
  if (rc != 0) {
    goto done;
  }
  rc = 80;
  if (retoid == ((void *)0) || strcmp(retoid, "1.3.6.1.4.1.4203.1.9.1.4") != 0) {
    goto done;
  }
  if (retdata == ((void *)0) || retdata->bv_val == ((void *)0)) {
    goto done;
  }
  ber = ber_init(retdata);
  if (ber == ((void *)0)) {
    goto done;
  }
  syncinfo_tag = ber_peek_tag(ber, &len);
  switch (syncinfo_tag) {
  case ((ber_tag_t)128U):
    if (ber_scanf(ber, "m", &cookie) == ((ber_tag_t)-1)) {
      goto done;
    }
  if (cookie.bv_val != ((void *)0)) {
    ber_bvreplace(&ls->ls_cookie, &cookie);
  }
  break;
  case ((ber_tag_t)161U):
  case ((ber_tag_t)162U):
    if (syncinfo_tag == ((ber_tag_t)161U)) {
      switch (ls->ls_refreshPhase) {
      case LDAP_SYNC_CAPI_NONE:
      case LDAP_SYNC_CAPI_PRESENTS:
        ls->ls_refreshPhase = LDAP_SYNC_CAPI_DELETES;
      break;
      default:
        goto done;
      }
    } else {
      switch (ls->ls_refreshPhase) {
      case LDAP_SYNC_CAPI_NONE:
        ls->ls_refreshPhase = LDAP_SYNC_CAPI_PRESENTS;
      break;
      default:
        goto done;
      }
    }
  if (ber_scanf(ber, "{") == ((ber_tag_t)-1)) {
    goto done;
  }
  if (ber_peek_tag(ber, &len) == ((ber_tag_t)4U)) {
    if (ber_scanf(ber, "m", &cookie) == ((ber_tag_t)-1)) {
      goto done;
    }
    if (cookie.bv_val != ((void *)0)) {
      ber_bvreplace(&ls->ls_cookie, &cookie);
    }
  }
  *refreshDone = 1;
  if (ber_peek_tag(ber, &len) == ((ber_tag_t)1U)) {
    if (ber_scanf(ber, "b", refreshDone) == ((ber_tag_t)-1)) {
      goto done;
    }
  }
  if (ber_scanf(ber, "}") == ((ber_tag_t)-1)) {
    goto done;
  }
  if (*refreshDone) {
    ls->ls_refreshPhase = LDAP_SYNC_CAPI_DONE;
  }
  if (ls->ls_intermediate) {
    ls->ls_intermediate(ls, res, ((void *)0), ls->ls_refreshPhase);
  }
  break;
  case ((ber_tag_t)163U):
    if (ber_scanf(ber, "{") == ((ber_tag_t)-1)) {
      goto done;
    }
  if (ber_peek_tag(ber, &len) == ((ber_tag_t)4U)) {
    if (ber_scanf(ber, "m", &cookie) == ((ber_tag_t)-1)) {
      goto done;
    }
    if (cookie.bv_val != ((void *)0)) {
      ber_bvreplace(&ls->ls_cookie, &cookie);
    }
  }
  if (ber_peek_tag(ber, &len) == ((ber_tag_t)1U)) {
    if (ber_scanf(ber, "b", &refreshDeletes) == ((ber_tag_t)-1)) {
      goto done;
    }
  }
  if (ber_scanf(ber, "[W]}", &syncUUIDs) == ((ber_tag_t)-1) || syncUUIDs == ((void *)0)) {
    goto done;
  }
  if (refreshDeletes) {
    phase = LDAP_SYNC_CAPI_DELETES_IDSET;
  } else {
    phase = LDAP_SYNC_CAPI_PRESENTS_IDSET;
  }
  if (ls->ls_intermediate) {
    ls->ls_intermediate(ls, res, syncUUIDs, phase);
  }
  ber_bvarray_free(syncUUIDs);
  break;
  default:
    goto done;
  }
  rc = 0;
  done:
  ;
  if (ber != ((void *)0)) {
    ber_free(ber, 1);
  }
  if (retoid != ((void *)0)) {
    ldap_memfree(retoid);
  }
  if (retdata != ((void *)0)) {
    ber_bvfree(retdata);
  }
  return rc;
}

c_fn int ldap_sync_init(ldap_sync_t * ls, int mode) {
  LDAPControl ctrl = { 0, { 0 }, 0 };
  LDAPControl * ctrls[2];
  BerElement * ber = ((void *)0);
  int rc;
  struct timeval tv = { 0, 0 };
  struct timeval * tvp = ((void *)0);
  LDAPMessage * res = ((void *)0);
  ((void)(sizeof(((ls != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ls != ((void *)0)) { } else __assert_fail("ls != NULL", "ldap_sync.c", 678, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ls->ls_ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ls->ls_ld != ((void *)0)) { } else __assert_fail("ls->ls_ld != NULL", "ldap_sync.c", 679, __PRETTY_FUNCTION__); }));
  switch (mode) {
  case 3:
  case 1:
    break;
  default:
    fprintf(stderr, "ldap_sync_init: unknown mode=%d\x0a", mode);
  return (-9);
  }
  if (ls->ls_cookie.bv_val == ((void *)0) && ls->ls_reloadHint != 0) {
    fprintf(stderr, "ldap_sync_init: inconsistent cookie/rhint\x0a");
    return (-9);
  }
  ctrls[0] = &ctrl;
  ctrls[1] = ((void *)0);
  ber = ber_alloc_t(1);
  if (ber == ((void *)0)) {
    rc = (-10);
    goto done;
  }
  ls->ls_refreshPhase = LDAP_SYNC_CAPI_NONE;
  if (ls->ls_cookie.bv_val != ((void *)0)) {
    ber_printf(ber, "{eOb}", mode, &ls->ls_cookie, ls->ls_reloadHint);
  } else {
    ber_printf(ber, "{eb}", mode, ls->ls_reloadHint);
  }
  rc = ber_flatten2(ber, &ctrl.ldctl_value, 0);
  if (rc < 0) {
    rc = 80;
    goto done;
  }
  ctrl.ldctl_oid = "1.3.6.1.4.1.4203.1.9.1.1";
  ctrl.ldctl_iscritical = 1;
  if (ls->ls_timelimit) {
    tv.tv_sec = ls->ls_timelimit;
    tvp = &tv;
  }
  rc = ldap_search_ext(ls->ls_ld, ls->ls_base, ls->ls_scope, ls->ls_filter, ls->ls_attrs, 0, ctrls, ((void *)0), tvp, ls->ls_sizelimit, &ls->ls_msgid);
  if (rc != 0) {
    goto done;
  }
  for (; ; ) {
    LDAPMessage * msg = ((void *)0);
    tv.tv_sec = 0;
    tv.tv_usec = 100000;
    rc = ldap_result(ls->ls_ld, ls->ls_msgid, 2, &tv, &res);
    switch (rc) {
    case 0:
      break;
    case -1:
      goto done;
    default:
      for (msg = ldap_first_message(ls->ls_ld, res); msg != ((void *)0); msg = ldap_next_message(ls->ls_ld, msg)) {
        int refreshDone;
        switch (ldap_msgtype(msg)) {
        case ((ber_tag_t)100U):
          rc = ldap_sync_search_entry(ls, msg);
        break;
        case ((ber_tag_t)115U):
          rc = ldap_sync_search_reference(ls, msg);
        break;
        case ((ber_tag_t)101U):
          rc = ldap_sync_search_result(ls, msg);
        goto done_search;
        case ((ber_tag_t)121U):
          rc = ldap_sync_search_intermediate(ls, msg, &refreshDone);
        if (rc != 0 || refreshDone) {
          goto done_search;
        }
        break;
        default:
          ldap_msgfree(res);
        rc = 80;
        goto done;
        }
      }
    ldap_msgfree(res);
    res = ((void *)0);
    break;
    }
  }
  done_search:
  ;
  ldap_msgfree(res);
  done:
  ;
  if (ber != ((void *)0)) {
    ber_free(ber, 1);
  }
  return rc;
}

c_fn int ldap_sync_init_refresh_only(ldap_sync_t * ls) {
  return ldap_sync_init(ls, 1);
}

c_fn int ldap_sync_init_refresh_and_persist(ldap_sync_t * ls) {
  return ldap_sync_init(ls, 3);
}

c_fn int ldap_sync_poll(ldap_sync_t * ls) {
  struct timeval tv;
  struct timeval * tvp = ((void *)0);
  LDAPMessage * res = ((void *)0);
  LDAPMessage * msg;
  int rc = 0;
  ((void)(sizeof(((ls != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ls != ((void *)0)) { } else __assert_fail("ls != NULL", "ldap_sync.c", 879, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ls->ls_ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ls->ls_ld != ((void *)0)) { } else __assert_fail("ls->ls_ld != NULL", "ldap_sync.c", 880, __PRETTY_FUNCTION__); }));
  if (ls->ls_timeout != -1) {
    tv.tv_sec = ls->ls_timeout;
    tv.tv_usec = 0;
    tvp = &tv;
  }
  rc = ldap_result(ls->ls_ld, ls->ls_msgid, 2, tvp, &res);
  if (rc <= 0) {
    return rc;
  }
  for (msg = ldap_first_message(ls->ls_ld, res); msg; msg = ldap_next_message(ls->ls_ld, msg)) {
    int refreshDone;
    switch (ldap_msgtype(msg)) {
    case ((ber_tag_t)100U):
      rc = ldap_sync_search_entry(ls, msg);
    break;
    case ((ber_tag_t)115U):
      rc = ldap_sync_search_reference(ls, msg);
    break;
    case ((ber_tag_t)101U):
      rc = ldap_sync_search_result(ls, msg);
    goto done_search;
    case ((ber_tag_t)121U):
      rc = ldap_sync_search_intermediate(ls, msg, &refreshDone);
    if (rc != 0 || refreshDone) {
      goto done_search;
    }
    break;
    default:
      ldap_msgfree(res);
    rc = 80;
    goto done;
    }
  }
  done_search:
  ;
  ldap_msgfree(res);
  done:
  ;
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.LdapSync
