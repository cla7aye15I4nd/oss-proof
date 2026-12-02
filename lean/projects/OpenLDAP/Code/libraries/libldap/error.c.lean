import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Error

open C99

c_tu_begin sourceTU "libraries/libldap/error.c"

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

c_proto extern int fflush(FILE * __stream);

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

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

c_proto extern ber_tag_t ber_peek_tag(BerElement * ber, ber_len_t * len);

c_proto extern ber_tag_t ber_scanf(BerElement * ber, const char * fmt, ...);

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern BerElement * ber_dup(BerElement * ber);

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

c_proto extern int ldap_parse_result(LDAP * ld, LDAPMessage * res, int * errcodep, char * * matcheddnp, char * * diagmsgp, char * * * referralsp, LDAPControl * * * serverctrls, int freeit);

c_proto extern char * ldap_err2string(int err);

c_proto extern int ldap_result2error(LDAP * ld, LDAPMessage * r, int freeit);

c_proto extern void ldap_perror(LDAP * ld, const char * s);

c_proto extern int ldap_msgfree(LDAPMessage * lm);

c_proto extern int ldap_pvt_get_controls(BerElement * be, struct ldapcontrol * * * ctrlsp);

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

c_proto extern void ldap_int_error_init(void);

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_proto extern char * * ldap_value_dup(char *const * vals);

c_fn void ldap_int_error_init(void) {
}

c_fn char * ldap_err2string(int err) {
  char * m;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_err2string\x0a");
  } while (0);
  switch (err) {
  case 0:
    m = "Success";
  break;
  case 1:
    m = "Operations error";
  break;
  case 2:
    m = "Protocol error";
  break;
  case 3:
    m = "Time limit exceeded";
  break;
  case 4:
    m = "Size limit exceeded";
  break;
  case 5:
    m = "Compare False";
  break;
  case 6:
    m = "Compare True";
  break;
  case 7:
    m = "Authentication method not supported";
  break;
  case 8:
    m = "Strong(er) authentication required";
  break;
  case 10:
    m = "Referral";
  break;
  case 11:
    m = "Administrative limit exceeded";
  break;
  case 12:
    m = "Critical extension is unavailable";
  break;
  case 13:
    m = "Confidentiality required";
  break;
  case 14:
    m = "SASL bind in progress";
  break;
  case 16:
    m = "No such attribute";
  break;
  case 17:
    m = "Undefined attribute type";
  break;
  case 18:
    m = "Inappropriate matching";
  break;
  case 19:
    m = "Constraint violation";
  break;
  case 20:
    m = "Type or value exists";
  break;
  case 21:
    m = "Invalid syntax";
  break;
  case 32:
    m = "No such object";
  break;
  case 33:
    m = "Alias problem";
  break;
  case 34:
    m = "Invalid DN syntax";
  break;
  case 36:
    m = "Alias dereferencing problem";
  break;
  case 48:
    m = "Inappropriate authentication";
  break;
  case 49:
    m = "Invalid credentials";
  break;
  case 50:
    m = "Insufficient access";
  break;
  case 51:
    m = "Server is busy";
  break;
  case 52:
    m = "Server is unavailable";
  break;
  case 53:
    m = "Server is unwilling to perform";
  break;
  case 54:
    m = "Loop detected";
  break;
  case 64:
    m = "Naming violation";
  break;
  case 65:
    m = "Object class violation";
  break;
  case 66:
    m = "Operation not allowed on non-leaf";
  break;
  case 67:
    m = "Operation not allowed on RDN";
  break;
  case 68:
    m = "Already exists";
  break;
  case 69:
    m = "Cannot modify object class";
  break;
  case 71:
    m = "Operation affects multiple DSAs";
  break;
  case 76:
    m = "Virtual List View error";
  break;
  case 80:
    m = "Other (e.g., implementation specific) error";
  break;
  case 9:
    m = "Partial results and referral received";
  break;
  case 35:
    m = "Entry is a leaf";
  break;
  case 70:
    m = "Results too large";
  break;
  case 118:
    m = "Cancelled";
  break;
  case 119:
    m = "No Operation to Cancel";
  break;
  case 120:
    m = "Too Late to Cancel";
  break;
  case 121:
    m = "Cannot Cancel";
  break;
  case 122:
    m = "Assertion Failed";
  break;
  case 16655:
    m = "Assertion Failed (X)";
  break;
  case 123:
    m = "Proxied Authorization Denied";
  break;
  case 47:
    m = "Proxy Authorization Failure (X)";
  break;
  case 4096:
    m = "Content Sync Refresh Required";
  break;
  case 16640:
    m = "Content Sync Refresh Required (X)";
  break;
  case 16654:
    m = "No Operation (X)";
  break;
  case 113:
    m = "LCUP Resources Exhausted";
  break;
  case 114:
    m = "LCUP Security Violation";
  break;
  case 115:
    m = "LCUP Invalid Data";
  break;
  case 116:
    m = "LCUP Unsupported Scheme";
  break;
  case 117:
    m = "LCUP Reload Required";
  break;
  case 16672:
    m = "TXN specify okay";
  break;
  case 16673:
    m = "TXN ID is invalid";
  break;
  case (-1):
    m = "Can't contact LDAP server";
  break;
  case (-2):
    m = "Local error";
  break;
  case (-3):
    m = "Encoding error";
  break;
  case (-4):
    m = "Decoding error";
  break;
  case (-5):
    m = "Timed out";
  break;
  case (-6):
    m = "Unknown authentication method";
  break;
  case (-7):
    m = "Bad search filter";
  break;
  case (-8):
    m = "User cancelled operation";
  break;
  case (-9):
    m = "Bad parameter to an ldap routine";
  break;
  case (-10):
    m = "Out of memory";
  break;
  case (-11):
    m = "Connect error";
  break;
  case (-12):
    m = "Not Supported";
  break;
  case (-13):
    m = "Control not found";
  break;
  case (-14):
    m = "No results returned";
  break;
  case (-15):
    m = "More results to return";
  break;
  case (-16):
    m = "Client Loop";
  break;
  case (-17):
    m = "Referral Limit Exceeded";
  break;
  case (-18):
    m = "Connecting (X)";
  break;
  case (-19):
    m = "Unknown server (X)";
  break;
  default:
    m = (((err) < 0) ? "Unknown API error" : (((4096) <= ((err))) && (((err)) <= (16383))) ? "Unknown (extension) error" : (((16384) <= ((err))) && (((err)) <= (65535))) ? "Unknown (private extension) error" : "Unknown error");
  break;
  }
  return m;
}

c_fn void ldap_perror(LDAP * ld, const char * str) {
  int i;
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "error.c", 171, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "error.c", 172, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((str != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (str != ((void *)0)) { } else __assert_fail("str != NULL", "error.c", 173, __PRETTY_FUNCTION__); }));
  fprintf(stderr, "%s: %s (%d)\x0a", str ? str : "ldap_perror", ldap_err2string(ld->ld_errno), ld->ld_errno);
  if (ld->ld_matched != ((void *)0) && ld->ld_matched[0] != '\x00') {
    fprintf(stderr, "\x09matched DN: %s\x0a", ld->ld_matched);
  }
  if (ld->ld_error != ((void *)0) && ld->ld_error[0] != '\x00') {
    fprintf(stderr, "\x09additional info: %s\x0a", ld->ld_error);
  }
  if (ld->ld_referrals != ((void *)0) && ld->ld_referrals[0] != ((void *)0)) {
    fprintf(stderr, "\x09referrals:\x0a");
    for (i = 0; ld->ld_referrals[i]; i++) {
      fprintf(stderr, "\x09\x09%s\x0a", ld->ld_referrals[i]);
    }
  }
  fflush(stderr);
}

c_fn int ldap_result2error(LDAP * ld, LDAPMessage * r, int freeit) {
  int rc;
  int err;
  rc = ldap_parse_result(ld, r, &err, ((void *)0), ((void *)0), ((void *)0), ((void *)0), freeit);
  return err != 0 ? err : rc;
}

c_fn int ldap_parse_result(LDAP * ld, LDAPMessage * r, int * errcodep, char * * matcheddnp, char * * errmsgp, char * * * referralsp, LDAPControl * * * serverctrls, int freeit) {
  LDAPMessage * lm;
  ber_int_t errcode = 0;
  ber_tag_t tag;
  BerElement * ber;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_parse_result\x0a");
  } while (0);
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "error.c", 252, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "error.c", 253, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((r != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (r != ((void *)0)) { } else __assert_fail("r != NULL", "error.c", 254, __PRETTY_FUNCTION__); }));
  if (errcodep != ((void *)0))
    *errcodep = 0;
  if (matcheddnp != ((void *)0))
    *matcheddnp = ((void *)0);
  if (errmsgp != ((void *)0))
    *errmsgp = ((void *)0);
  if (referralsp != ((void *)0))
    *referralsp = ((void *)0);
  if (serverctrls != ((void *)0))
    *serverctrls = ((void *)0);
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_res_mutex);
  lm = r->lm_chain_tail;
  if (lm != ((void *)0) && r->lm_msgid != lm->lm_msgid) {
    lm = r;
    for (lm = r; lm; lm = lm->lm_chain) {
      if (lm->lm_msgtype != ((ber_tag_t)100U) && lm->lm_msgtype != ((ber_tag_t)115U) && lm->lm_msgtype != ((ber_tag_t)121U))
        break;
    }
  }
  if (lm != ((void *)0)) {
    switch (lm->lm_msgtype) {
    case ((ber_tag_t)100U):
    case ((ber_tag_t)115U):
    case ((ber_tag_t)121U):
      lm = ((void *)0);
    break;
    default:
      break;
    }
  }
  if (lm == ((void *)0)) {
    errcode = ld->ld_errno = (-14);
    ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_res_mutex);
    goto done;
  }
  if (ld->ld_error) {
    (ber_memfree_x((ld->ld_error), ((void *)0)));
    ld->ld_error = ((void *)0);
  }
  if (ld->ld_matched) {
    (ber_memfree_x((ld->ld_matched), ((void *)0)));
    ld->ld_matched = ((void *)0);
  }
  if (ld->ld_referrals) {
    (ber_memvfree_x((void * *)(ld->ld_referrals), ((void *)0)));
    ld->ld_referrals = ((void *)0);
  }
  ber = ber_dup(lm->lm_ber);
  if (ld->ldc->ldc_options.ldo_version < 2) {
    tag = ber_scanf(ber, "{iA}", &ld->ld_errno, &ld->ld_error);
  } else {
    ber_len_t len;
    tag = ber_scanf(ber, "{iAA", &ld->ld_errno, &ld->ld_matched, &ld->ld_error);
    if (tag != ((ber_tag_t)-1)) {
      if (ber_peek_tag(ber, &len) == ((ber_tag_t)163U)) {
        tag = ber_scanf(ber, "v", &ld->ld_referrals);
      }
    }
    if (tag != ((ber_tag_t)-1)) {
      if (lm->lm_msgtype == ((ber_tag_t)97U)) {
        if (ber_peek_tag(ber, &len) == ((ber_tag_t)135U)) {
          tag = ber_scanf(ber, "x");
        }
      } else
        if (lm->lm_msgtype == ((ber_tag_t)120U)) {
          if (ber_peek_tag(ber, &len) == ((ber_tag_t)138U)) {
            tag = ber_scanf(ber, "x");
          }
          if (tag != ((ber_tag_t)-1) && ber_peek_tag(ber, &len) == ((ber_tag_t)139U)) {
            tag = ber_scanf(ber, "x");
          }
        }
    }
    if (tag != ((ber_tag_t)-1)) {
      int rc = ldap_pvt_get_controls(ber, serverctrls);
      if (rc != 0) {
        tag = ((ber_tag_t)-1);
      }
    }
    if (tag != ((ber_tag_t)-1)) {
      tag = ber_scanf(ber, "}");
    }
  }
  if (tag == ((ber_tag_t)-1)) {
    ld->ld_errno = errcode = (-4);
  }
  if (ber != ((void *)0)) {
    ber_free(ber, 0);
  }
  if (errcodep != ((void *)0)) {
    *errcodep = ld->ld_errno;
  }
  if (errcode == 0) {
    if (matcheddnp != ((void *)0)) {
      if (ld->ld_matched) {
        *matcheddnp = (ber_strdup_x((ld->ld_matched), ((void *)0)));
      }
    }
    if (errmsgp != ((void *)0)) {
      if (ld->ld_error) {
        *errmsgp = (ber_strdup_x((ld->ld_error), ((void *)0)));
      }
    }
    if (referralsp != ((void *)0)) {
      *referralsp = ldap_value_dup(ld->ld_referrals);
    }
  }
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_res_mutex);
  done:
  if (freeit) {
    ldap_msgfree(r);
  }
  return errcode;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Error
