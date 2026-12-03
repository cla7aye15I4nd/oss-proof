import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Result

open C99

c_tu_begin sourceTU "libraries/libldap/result.c"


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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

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

c_proto extern ber_tag_t ber_get_int(BerElement * ber, ber_int_t * num);

c_proto extern ber_tag_t ber_get_enum(BerElement * ber, ber_int_t * num);

c_proto extern ber_tag_t ber_scanf(BerElement * ber, const char * fmt, ...);

c_proto extern int ber_printf(BerElement * ber, const char * fmt, ...);

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern ber_tag_t ber_get_next(Sockbuf * sb, ber_len_t * len, BerElement * ber);

c_proto extern void ber_reset(BerElement * ber, int was_writing);

c_proto extern int ber_sockbuf_ctrl(Sockbuf * sb, int opt, void * arg);

c_proto extern void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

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

c_proto extern TAvlnode * ldap_tavl_end(TAvlnode * arg0, int direction);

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

c_proto extern int ldap_result(LDAP * ld, int msgid, int all, struct timeval * timeout, LDAPMessage * * result);

c_proto extern int ldap_msgtype(LDAPMessage * lm);

c_proto extern int ldap_msgid(LDAPMessage * lm);

c_proto extern int ldap_msgfree(LDAPMessage * lm);

c_proto extern int ldap_msgdelete(LDAP * ld, int msgid);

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

c_proto extern int ldap_int_bisect_find(ber_int_t * v, ber_len_t n, ber_int_t id, int * idxp);

c_proto extern int ldap_int_bisect_delete(ber_int_t * * vp, ber_len_t * np, int id, int idx);

c_global extern struct ldapoptions ldap_int_global_options;

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_proto extern int ldap_int_select(LDAP * ld, struct timeval * timeout);

c_proto extern int ldap_is_read_ready(LDAP * ld, Sockbuf * sb);

c_proto extern int ldap_is_write_ready(LDAP * ld, Sockbuf * sb);

c_proto extern BerElement * ldap_alloc_ber_with_options(LDAP * ld);

c_proto extern LDAPRequest * ldap_find_request_by_msgid(LDAP * ld, ber_int_t msgid);

c_proto extern void ldap_return_request(LDAP * ld, LDAPRequest * lr, int freeit);

c_proto extern void ldap_free_connection(LDAP * ld, LDAPConn * lc, int force, int unbind);

c_proto extern void ldap_dump_connection(LDAP * ld, LDAPConn * lconns, int all);

c_proto extern void ldap_dump_requests_and_responses(LDAP * ld);

c_proto extern int ldap_chase_referrals(LDAP * ld, LDAPRequest * lr, char * * errstrp, int sref, struct timeval * lend, int * hadrefp);

c_proto extern int ldap_chase_v3referrals(LDAP * ld, LDAPRequest * lr, char * * refs, int sref, struct timeval * lend, char * * referralsp, int * hadrefp);

c_proto extern int ldap_append_referral(LDAP * ld, char * * referralsp, char * s);

c_proto extern int ldap_int_flush_request(LDAP * ld, LDAPRequest * lr);

c_proto extern const char * ldap_int_msgtype2str(ber_tag_t tag);

c_proto static int ldap_abandoned(LDAP * ld, ber_int_t msgid);

c_proto static int ldap_mark_abandoned(LDAP * ld, ber_int_t msgid);

c_proto static int wait4msg(LDAP * ld, ber_int_t msgid, int all, struct timeval * timeout, LDAPMessage * * result);

c_proto static ber_tag_t try_read1msg(LDAP * ld, ber_int_t msgid, int all, LDAPConn * lc, struct timeval * lend, LDAPMessage * * result);

c_proto static ber_tag_t build_result_ber(LDAP * ld, BerElement * * bp, LDAPRequest * lr);

c_proto static void merge_error_info(LDAP * ld, LDAPRequest * parentr, LDAPRequest * lr);

c_proto static LDAPMessage * chkResponseList(LDAP * ld, int msgid, int all);

c_fn int ldap_result(LDAP * ld, int msgid, int all, struct timeval * timeout, LDAPMessage * * result) {
  int rc;
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "result.c", 111, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((result != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (result != ((void *)0)) { } else __assert_fail("result != NULL", "result.c", 112, __PRETTY_FUNCTION__); }));
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_result ld %p msgid %d\x0a", (void *)ld, msgid);
  } while (0);
  if (ld->ld_errno == (-2) || ld->ld_errno == (-1))
    return -1;
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_res_mutex);
  rc = wait4msg(ld, msgid, all, timeout, result);
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_res_mutex);
  return rc;
}

c_fn static LDAPMessage * chkResponseList(LDAP * ld, int msgid, int all) {
  LDAPMessage * lm;
  LDAPMessage * * lastlm;
  LDAPMessage * nextlm;
  int cnt = 0;
  ((void)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_chkResponseList ld %p msgid %d all %d\x0a", (void *)ld, msgid, all);
  } while (0);
  lm = ld->ldc->ldc_responses;
  if (lm && msgid == (-1) && all == 2) {
    ld->ldc->ldc_responses = ((void *)0);
    while (lm->lm_next) {
      lm->lm_chain_tail->lm_chain = lm->lm_next;
      lm->lm_chain_tail = lm->lm_next->lm_chain_tail;
      lm->lm_next = lm->lm_next->lm_next;
    }
    return lm;
  }
  lastlm = &ld->ldc->ldc_responses;
  for (; lm != ((void *)0); lm = nextlm) {
    nextlm = lm->lm_next;
    ++cnt;
    if (ldap_abandoned(ld, lm->lm_msgid) > 0) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "response list msg abandoned, msgid %d message type %s\x0a", lm->lm_msgid, ldap_int_msgtype2str(lm->lm_msgtype));
      } while (0);
      switch (lm->lm_msgtype) {
      case ((ber_tag_t)100U):
      case ((ber_tag_t)115U):
      case ((ber_tag_t)121U):
        break;
      default:
        ldap_mark_abandoned(ld, lm->lm_msgid);
      break;
      }
      *lastlm = nextlm;
      ldap_msgfree(lm);
      continue;
    }
    if (msgid == (-1) || lm->lm_msgid == msgid) {
      LDAPMessage * tmp;
      if (all == 0 || all == 2 || msgid == (0)) {
        break;
      }
      tmp = lm->lm_chain_tail;
      if (tmp->lm_msgtype == ((ber_tag_t)100U) || tmp->lm_msgtype == ((ber_tag_t)115U) || tmp->lm_msgtype == ((ber_tag_t)121U)) {
        tmp = ((void *)0);
      }
      if (tmp == ((void *)0) && msgid != (-1)) {
        lm = ((void *)0);
      }
      if (tmp || msgid != (-1)) {
        break;
      }
    }
    lastlm = &lm->lm_next;
  }
  if (lm != ((void *)0)) {
    if (all == 0 && lm->lm_chain != ((void *)0)) {
      *lastlm = lm->lm_chain;
      lm->lm_chain->lm_next = lm->lm_next;
      lm->lm_chain->lm_chain_tail = (lm->lm_chain_tail != lm) ? lm->lm_chain_tail : lm->lm_chain;
      lm->lm_chain = ((void *)0);
      lm->lm_chain_tail = ((void *)0);
    } else {
      *lastlm = lm->lm_next;
    }
    lm->lm_next = ((void *)0);
  }
  if (lm == ((void *)0)) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_chkResponseList returns ld %p NULL\x0a", (void *)ld);
    } while (0);
  } else {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_chkResponseList returns ld %p msgid %d, type 0x%02lx\x0a", (void *)ld, lm->lm_msgid, (unsigned long)lm->lm_msgtype);
    } while (0);
  }
  return lm;
}

c_fn static int wait4msg(LDAP * ld, ber_int_t msgid, int all, struct timeval * timeout, LDAPMessage * * result) {
  int rc;
  struct timeval tv = { 0, 0 };
  struct timeval tv0 = { 0, 0 };
  struct timeval start_time_tv = { 0, 0 };
  struct timeval * tvp = ((void *)0);
  LDAPConn * lc;
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "result.c", 278, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((result != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (result != ((void *)0)) { } else __assert_fail("result != NULL", "result.c", 279, __PRETTY_FUNCTION__); }));
  ((void)0);
  if (timeout == ((void *)0) && ld->ldc->ldc_options.ldo_tm_api.tv_sec >= 0) {
    tv = ld->ldc->ldc_options.ldo_tm_api;
    timeout = &tv;
  }
  if (timeout == ((void *)0)) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "wait4msg ld %p msgid %d (infinite timeout)\x0a", (void *)ld, msgid);
    } while (0);
  } else {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "wait4msg ld %p msgid %d (timeout %lld usec)\x0a", (void *)ld, msgid, (long long)((long long)timeout->tv_sec * 1000000 + timeout->tv_usec));
    } while (0);
  }
  if (timeout != ((void *)0) && timeout->tv_sec != -1) {
    tv0 = *timeout;
    tv = *timeout;
    tvp = &tv;
    gettimeofday(&start_time_tv, ((void *)0));
  }
  rc = (-2);
  while (rc == (-2)) {
    if ((((&ldap_int_global_options))->ldo_debug) & 1) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "wait4msg continue ld %p msgid %d all %d\x0a", (void *)ld, msgid, all);
      } while (0);
      ldap_dump_connection(ld, ld->ldc->ldc_conns, 1);
      ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
      ldap_dump_requests_and_responses(ld);
      ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
    }
    if ((*result = chkResponseList(ld, msgid, all)) != ((void *)0)) {
      if (all == 1 && (*result)->lm_chain) {
        rc = (*result)->lm_chain_tail->lm_msgtype;
      } else {
        rc = (*result)->lm_msgtype;
      }
    } else {
      int lc_ready = 0;
      ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
      for (lc = ld->ldc->ldc_conns; lc != ((void *)0); lc = lc->lconn_next) {
        if (ber_sockbuf_ctrl(lc->lconn_sb, 8, ((void *)0))) {
          lc_ready = 2;
          break;
        }
      }
      if (!lc_ready) {
        int err;
        rc = ldap_int_select(ld, tvp);
        if (rc == -1) {
          err = (*__errno_location());
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & (1)))
              ldap_log_printf(((void *)0), (1), "ldap_int_select returned -1: errno %d\x0a", err);
          } while (0);
        }
        if (rc == 0 || (rc == -1 && (!((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (1)) ? -1 : 0) || err != 4))) {
          ld->ld_errno = (rc == -1 ? (-1) : (-5));
          ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
          return (rc);
        }
        if (rc == -1) {
          rc = (-2);
        } else {
          lc_ready = 1;
        }
      }
      if (lc_ready) {
        LDAPConn * lnext;
        int serviced = 0;
        rc = (-2);
        ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
        if (ld->ldc->ldc_requests != ((void *)0)) {
          TAvlnode * node = ldap_tavl_end(ld->ldc->ldc_requests, 1);
          LDAPRequest * lr;
          ((void)(sizeof(((node != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (node != ((void *)0)) { } else __assert_fail("node != NULL", "result.c", 381, __PRETTY_FUNCTION__); }));
          lr = node->avl_data;
          if (lr->lr_status == 4 && ldap_is_write_ready(ld, lr->lr_conn->lconn_sb)) {
            serviced = 1;
            ldap_int_flush_request(ld, lr);
          }
        }
        for (lc = ld->ldc->ldc_conns; rc == (-2) && lc != ((void *)0); lc = lnext) {
          if (lc->lconn_status == 3 && ldap_is_read_ready(ld, lc->lconn_sb)) {
            struct timeval lend = start_time_tv;
            lend.tv_usec += tv.tv_usec;
            if (lend.tv_usec >= 1000000) {
              lend.tv_usec -= 1000000;
              lend.tv_sec += 1;
            }
            lend.tv_sec += tv.tv_sec;
            serviced = 1;
            ++lc->lconn_refcnt;
            rc = try_read1msg(ld, msgid, all, lc, &lend, result);
            lnext = lc->lconn_next;
            if (lc->lconn_refcnt <= 1) {
              ldap_free_connection(ld, lc, 0, 1);
            } else {
              .-lc->lconn_refcnt;
            }
          } else {
            lnext = lc->lconn_next;
          }
        }
        ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
        if (!serviced && lc_ready == 1)
          rc = -1;
      }
      ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
    }
    if (all == 2) {
      LDAPMessage * * lp;
      LDAPMessage * lm = ld->ldc->ldc_responses;
      if (lm && msgid == (-1)) {
        *result = lm;
        ld->ldc->ldc_responses = ((void *)0);
        while (lm->lm_next) {
          lm->lm_chain_tail->lm_chain = lm->lm_next;
          lm->lm_chain_tail = lm->lm_next->lm_chain_tail;
          lm->lm_next = lm->lm_next->lm_next;
        }
        rc = lm->lm_msgtype;
        break;
      }
      for (lp = &ld->ldc->ldc_responses; lm; lp = &lm->lm_next, lm = *lp) {
        if (msgid == lm->lm_msgid)
          break;
      }
      if (lm) {
        *lp = lm->lm_next;
        *result = lm;
        rc = lm->lm_msgtype;
      }
    }
    if (rc == (-2) && tvp != ((void *)0)) {
      struct timeval curr_time_tv = { 0, 0 };
      struct timeval delta_time_tv = { 0, 0 };
      gettimeofday(&curr_time_tv, ((void *)0));
      delta_time_tv.tv_sec = curr_time_tv.tv_sec - start_time_tv.tv_sec;
      delta_time_tv.tv_usec = curr_time_tv.tv_usec - start_time_tv.tv_usec;
      if (delta_time_tv.tv_usec < 0) {
        delta_time_tv.tv_sec.-;
        delta_time_tv.tv_usec += 1000000;
      }
      if ((tv0.tv_sec < delta_time_tv.tv_sec) || ((tv0.tv_sec == delta_time_tv.tv_sec) && (tv0.tv_usec < delta_time_tv.tv_usec))) {
        rc = 0;
        ld->ld_errno = (-5);
        break;
      }
      tv0.tv_sec -= delta_time_tv.tv_sec;
      tv0.tv_usec -= delta_time_tv.tv_usec;
      if (tv0.tv_usec < 0) {
        tv0.tv_sec.-;
        tv0.tv_usec += 1000000;
      }
      tv.tv_sec = tv0.tv_sec;
      tv.tv_usec = tv0.tv_usec;
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "wait4msg ld %p %ld s %ld us to go\x0a", (void *)ld, (long)tv.tv_sec, (long)tv.tv_usec);
      } while (0);
      start_time_tv.tv_sec = curr_time_tv.tv_sec;
      start_time_tv.tv_usec = curr_time_tv.tv_usec;
    }
  }
  return (rc);
}

c_fn static ber_tag_t try_read1msg(LDAP * ld, ber_int_t msgid, int all, LDAPConn * lc, struct timeval * lend, LDAPMessage * * result) {
  BerElement * ber;
  LDAPMessage * newmsg;
  LDAPMessage * l;
  LDAPMessage * prev;
  ber_int_t id;
  ber_tag_t tag;
  ber_len_t len;
  int foundit = 0;
  LDAPRequest * lr;
  LDAPRequest * tmplr;
  LDAPRequest dummy_lr = {
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, { 0 }, 0, 0,
    0, 0, 0
  };
  BerElement tmpber;
  int rc;
  int refer_cnt;
  int hadref;
  int simple_request;
  int err;
  ber_int_t lderr = -1;
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "result.c", 535, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((lc != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lc != ((void *)0)) { } else __assert_fail("lc != NULL", "result.c", 536, __PRETTY_FUNCTION__); }));
  ((void)0);
  ((void)0);
  ((void)0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "read1msg: ld %p msgid %d all %d\x0a", (void *)ld, msgid, all);
  } while (0);
  retry:
  if (lc->lconn_ber == ((void *)0)) {
    lc->lconn_ber = ldap_alloc_ber_with_options(ld);
    if (lc->lconn_ber == ((void *)0)) {
      return -1;
    }
  }
  ber = lc->lconn_ber;
  ((void)(sizeof(((((ber)->ber_opts.lbo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ber)->ber_opts.lbo_valid == 2) { } else __assert_fail("LBER_VALID (ber)", "result.c", 555, __PRETTY_FUNCTION__); }));
  ((void)((*__errno_location()) = (0)));
  tag = ber_get_next(lc->lconn_sb, &len, ber);
  switch (tag) {
  case ((ber_tag_t)48U):
    lc->lconn_ber = ((void *)0);
  break;
  default:
    ber_free(ber, 1);
  lc->lconn_ber = ((void *)0);
  case ((ber_tag_t)-1):
    fail:
    err = (*__errno_location());
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (8)))
      ldap_log_printf(((void *)0), (8), "ber_get_next failed, errno=%d.\x0a", err);
  } while (0);
  if (err == 11)
    return (-2);
  if (err == 11)
    return (-2);
  ld->ld_errno = (-1);
  if (!((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (6)) ? -1 : 0)) {
    .-lc->lconn_refcnt;
  }
  lc->lconn_status = 0;
  return -1;
  }
  if (ber_get_int(ber, &id) == ((ber_tag_t)-1)) {
    ber_free(ber, 1);
    ld->ld_errno = (-4);
    return (-1);
  }
  if (id < 0) {
    goto retry_ber;
  }
  if (id > 0) {
    if (ldap_abandoned(ld, id) > 0) {
      tag = ber_peek_tag(ber, &len);
      switch (tag) {
      case ((ber_tag_t)100U):
      case ((ber_tag_t)115U):
      case ((ber_tag_t)121U):
      case ((ber_tag_t)-1):
        break;
      default:
        ldap_mark_abandoned(ld, id);
      break;
      }
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "abandoned/discarded ld %p msgid %d message type %s\x0a", (void *)ld, id, ldap_int_msgtype2str(tag));
      } while (0);
      retry_ber:
      ber_free(ber, 1);
      if (ber_sockbuf_ctrl(lc->lconn_sb, 8, ((void *)0))) {
        goto retry;
      }
      return ((-2));
    }
    lr = ldap_find_request_by_msgid(ld, id);
    if (lr == ((void *)0)) {
      const char * msg = "unknown";
      tag = ber_peek_tag(ber, &len);
      switch (tag) {
      case ((ber_tag_t)-1):
        break;
      default:
        msg = ldap_int_msgtype2str(tag);
      break;
      }
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "no request for response on ld %p msgid %d message type %s (tossing)\x0a", (void *)ld, id, msg);
      } while (0);
      goto retry_ber;
    }
  }
  tag = ber_peek_tag(ber, &len);
  if (tag == ((ber_tag_t)-1)) {
    ld->ld_errno = (-4);
    ber_free(ber, 1);
    if (id > 0) {
      ldap_return_request(ld, lr, 0);
    }
    return (-1);
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "read1msg: ld %p msgid %d message type %s\x0a", (void *)ld, id, ldap_int_msgtype2str(tag));
  } while (0);
  if (id == 0) {
    if (tag != ((ber_tag_t)120U)) {
      goto retry_ber;
    }
    lr = &dummy_lr;
  }
  id = lr->lr_origid;
  refer_cnt = 0;
  hadref = simple_request = 0;
  rc = (-2);
  lr->lr_res_msgtype = tag;
  if (tag == ((ber_tag_t)115U)) {
    if (ld->ldc->ldc_options.ldo_version > 2) {
      if (((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (0)) ? -1 : 0) || lr->lr_parent != ((void *)0)) {
        char * * refs = ((void *)0);
        tmpber = *ber;
        if (ber_scanf(&tmpber, "{v}", &refs) == ((ber_tag_t)-1)) {
          rc = (-4);
        } else {
          refer_cnt = ldap_chase_v3referrals(ld, lr, refs, 1, lend, &lr->lr_res_error, &hadref);
          if (refer_cnt > 0) {
            if (lr->lr_status != 0) {
              lr->lr_status = 2;
              do {
                if (((((&ldap_int_global_options))->ldo_debug) & (1)))
                  ldap_log_printf(((void *)0), (1), "read1msg:  search ref chased, mark request chasing refs, id = %d\x0a", lr->lr_msgid);
              } while (0);
            }
          }
        }
      }
    }
  } else
    if (tag != ((ber_tag_t)100U) && tag != ((ber_tag_t)121U)) {
      char * lr_res_error = ((void *)0);
      tmpber = *ber;
      if (ber_scanf(&tmpber, "{eAA", &lderr, &lr->lr_res_matched, &lr_res_error) != ((ber_tag_t)-1)) {
        if (lr_res_error != ((void *)0)) {
          if (lr->lr_res_error != ((void *)0)) {
            (void)ldap_append_referral(ld, &lr->lr_res_error, lr_res_error);
            (ber_memfree_x(((char *)lr_res_error), ((void *)0)));
          } else {
            lr->lr_res_error = lr_res_error;
          }
          lr_res_error = ((void *)0);
        }
        if (tag != ((ber_tag_t)97U) && lr != &dummy_lr && (((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (0)) ? -1 : 0) || lr->lr_parent != ((void *)0))) {
          char * * refs = ((void *)0);
          ber_len_t len;
          if (ber_peek_tag(&tmpber, &len) == ((ber_tag_t)163U)) {
            if (ld->ldc->ldc_options.ldo_version > 2) {
              if (ber_scanf(&tmpber, "{v}", &refs) == ((ber_tag_t)-1)) {
                rc = (-4);
                lr->lr_status = 0;
                do {
                  if (((((&ldap_int_global_options))->ldo_debug) & (1)))
                    ldap_log_printf(((void *)0), (1), "read1msg: referral decode error, mark request completed, ld %p msgid %d\x0a", (void *)ld, lr->lr_msgid);
                } while (0);
              } else {
                refer_cnt = ldap_chase_v3referrals(ld, lr, refs, 0, lend, &lr->lr_res_error, &hadref);
                lr->lr_status = 0;
                do {
                  if (((((&ldap_int_global_options))->ldo_debug) & (1)))
                    ldap_log_printf(((void *)0), (1), "read1msg: referral %s chased, mark request completed, ld %p msgid %d\x0a", refer_cnt > 0 ? "" : "not", (void *)ld, lr->lr_msgid);
                } while (0);
                if (refer_cnt < 0) {
                  refer_cnt = 0;
                }
              }
            }
          } else {
            switch (lderr) {
            case 0:
            case 6:
            case 5:
              break;
            default:
              if (lr->lr_res_error == ((void *)0)) {
                break;
              }
            if (lr->lr_res_error[0] == '\x00') {
              (ber_memfree_x((lr->lr_res_error), ((void *)0)));
              lr->lr_res_error = ((void *)0);
              break;
            }
            refer_cnt = ldap_chase_referrals(ld, lr, &lr->lr_res_error, -1, lend, &hadref);
            lr->lr_status = 0;
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & (1)))
                ldap_log_printf(((void *)0), (1), "read1msg:  V2 referral chased, mark request completed, id = %d\x0a", lr->lr_msgid);
            } while (0);
            break;
            }
          }
        }
        if (!hadref || lr->lr_res_error == ((void *)0)) {
          lr->lr_res_errno = lderr == 9 ? 0 : lderr;
        } else
          if (ld->ld_errno != 0) {
            lr->lr_res_errno = ld->ld_errno;
          } else {
            lr->lr_res_errno = 9;
          }
      }
      if (lr_res_error) {
        (ber_memfree_x((lr_res_error), ((void *)0)));
      }
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "read1msg: ld %p %d new referrals\x0a", (void *)ld, refer_cnt);
      } while (0);
      if (refer_cnt != 0) {
        ber_free(ber, 1);
        ber = ((void *)0);
        if (refer_cnt < 0) {
          ldap_return_request(ld, lr, 0);
          return (-1);
        }
        lr->lr_res_errno = 0;
        if (lr->lr_res_matched) {
          (ber_memfree_x((lr->lr_res_matched), ((void *)0)));
          lr->lr_res_matched = ((void *)0);
        }
      } else {
        if (lr->lr_outrefcnt <= 0 && lr->lr_parent == ((void *)0)) {
          simple_request = (hadref ? 0 : 1);
        } else {
          ber_free(ber, 1);
          ber = ((void *)0);
        }
        lr->lr_status = 0;
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "read1msg:  mark request completed, ld %p msgid %d\x0a", (void *)ld, lr->lr_msgid);
        } while (0);
        tmplr = lr;
        while (lr->lr_parent != ((void *)0)) {
          merge_error_info(ld, lr->lr_parent, lr);
          lr = lr->lr_parent;
          if (.-lr->lr_outrefcnt > 0) {
            break;
          }
        }
        if (tmplr->lr_parent) {
          ldap_return_request(ld, tmplr, 0);
        }
        tmplr = lr;
        if (tmplr->lr_status == 0) {
          for (tmplr = lr->lr_child; tmplr != ((void *)0); tmplr = tmplr->lr_refnext) {
            if (tmplr->lr_status != 0)
              break;
          }
        }
        if (lr->lr_outrefcnt <= 0 && lr->lr_parent == ((void *)0) && tmplr == ((void *)0)) {
          id = lr->lr_msgid;
          tag = lr->lr_res_msgtype;
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & (1)))
              ldap_log_printf(((void *)0), (1), "request done: ld %p msgid %d\x0a", (void *)ld, id);
          } while (0);
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & (1)))
              ldap_log_printf(((void *)0), (1), "res_errno: %d, res_error: <%s>, res_matched: <%s>\x0a", lr->lr_res_errno, lr->lr_res_error ? lr->lr_res_error : "", lr->lr_res_matched ? lr->lr_res_matched : "");
          } while (0);
          if (!simple_request) {
            ber_free(ber, 1);
            ber = ((void *)0);
            if (build_result_ber(ld, &ber, lr) == ((ber_tag_t)-1)) {
              rc = -1;
            }
          }
          if (lr != &dummy_lr) {
            ldap_return_request(ld, lr, 1);
          } else {
            if (lr->lr_res_matched) {
              (ber_memfree_x((lr->lr_res_matched), ((void *)0)));
            }
            if (lr->lr_res_error) {
              (ber_memfree_x((lr->lr_res_error), ((void *)0)));
            }
          }
          lr = ((void *)0);
        }
        if (lc != ((void *)0) && id != 0 && !((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (6)) ? -1 : 0)) {
          .-lc->lconn_refcnt;
          lc = ((void *)0);
        }
      }
    }
  if (lr != ((void *)0)) {
    if (lr != &dummy_lr) {
      ldap_return_request(ld, lr, 0);
    }
    lr = ((void *)0);
  }
  if (ber == ((void *)0)) {
    return (rc);
  }
  if (id == 0 && msgid > (0)) {
    int is_nod = 0;
    tag = ber_peek_tag(&tmpber, &len);
    if (tag == ((ber_tag_t)138U)) {
      static struct berval bv_nod = { ((sizeof(("1.3.6.1.4.1.1466.20036"))) - 1), (char *)("1.3.6.1.4.1.1466.20036") };
      struct berval resoid = { 0L, ((void *)0) };
      if ((ber_scanf(&tmpber, "m", &resoid) == ((ber_tag_t)-1)) || ((&resoid)->bv_len == 0)) {
        ld->ld_errno = (-4);
        ber_free(ber, 1);
        return -1;
      }
      is_nod = ((&resoid)->bv_len < (&bv_nod)->bv_len ? -1 : ((&resoid)->bv_len > (&bv_nod)->bv_len ? 1 : memcmp((&resoid)->bv_val, (&bv_nod)->bv_val, (&resoid)->bv_len))) == 0;
      tag = ber_peek_tag(&tmpber, &len);
    }
    if (is_nod) {
      if (tag == ((ber_tag_t)139U)) {
        ld->ld_errno = (-4);
        ber_free(ber, 1);
        return -1;
      }
      if (lc != ((void *)0) && !((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (6)) ? -1 : 0)) {
        .-lc->lconn_refcnt;
      }
      ld->ld_errno = lderr;
      ber_free(ber, 1);
      return -1;
    }
  }
  newmsg = (LDAPMessage *)(ber_memcalloc_x((1), ((sizeof(LDAPMessage))), ((void *)0)));
  if (newmsg == ((void *)0)) {
    ld->ld_errno = (-10);
    return (-1);
  }
  newmsg->lm_msgid = (int)id;
  newmsg->lm_msgtype = tag;
  newmsg->lm_ber = ber;
  newmsg->lm_chain_tail = newmsg;
  if (msgid == (-1) || id == msgid) {
    if (msgid == (-1) && all == 2) {
    } else
      if (all == 0 || (newmsg->lm_msgtype != ((ber_tag_t)101U) && newmsg->lm_msgtype != ((ber_tag_t)100U) && newmsg->lm_msgtype != ((ber_tag_t)121U) && newmsg->lm_msgtype != ((ber_tag_t)115U))) {
        *result = newmsg;
        ld->ld_errno = 0;
        return (tag);
      } else
        if (newmsg->lm_msgtype == ((ber_tag_t)101U)) {
          foundit = 1;
        }
  }
  prev = ((void *)0);
  for (l = ld->ldc->ldc_responses; l != ((void *)0); l = l->lm_next) {
    if (l->lm_msgid == newmsg->lm_msgid) {
      break;
    }
    prev = l;
  }
  if (l == ((void *)0)) {
    if (foundit) {
      *result = newmsg;
      goto exit;
    }
    newmsg->lm_next = ld->ldc->ldc_responses;
    ld->ldc->ldc_responses = newmsg;
    goto exit;
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "adding response ld %p msgid %d type %ld:\x0a", (void *)ld, newmsg->lm_msgid, (long)newmsg->lm_msgtype);
  } while (0);
  l->lm_chain_tail->lm_chain = newmsg;
  l->lm_chain_tail = newmsg;
  if (foundit) {
    if (prev == ((void *)0)) {
      ld->ldc->ldc_responses = l->lm_next;
    } else {
      prev->lm_next = l->lm_next;
    }
    *result = l;
  }
  exit:
  if (foundit) {
    ld->ld_errno = 0;
    return (tag);
  }
  if (lc && ber_sockbuf_ctrl(lc->lconn_sb, 8, ((void *)0))) {
    goto retry;
  }
  return ((-2));
}

c_fn static ber_tag_t build_result_ber(LDAP * ld, BerElement * * bp, LDAPRequest * lr) {
  ber_len_t len;
  ber_tag_t tag;
  ber_int_t along;
  BerElement * ber;
  *bp = ((void *)0);
  ber = ldap_alloc_ber_with_options(ld);
  if (ber == ((void *)0)) {
    ld->ld_errno = (-10);
    return ((ber_tag_t)-1);
  }
  if (ber_printf(ber, "{it{ess}}", lr->lr_msgid, lr->lr_res_msgtype, lr->lr_res_errno, lr->lr_res_matched ? lr->lr_res_matched : "", lr->lr_res_error ? lr->lr_res_error : "") == -1) {
    ld->ld_errno = (-3);
    ber_free(ber, 1);
    return (((ber_tag_t)-1));
  }
  ber_reset(ber, 1);
  if (ber_skip_tag(ber, &len) == ((ber_tag_t)-1)) {
    ld->ld_errno = (-4);
    ber_free(ber, 1);
    return (((ber_tag_t)-1));
  }
  if (ber_get_enum(ber, &along) == ((ber_tag_t)-1)) {
    ld->ld_errno = (-4);
    ber_free(ber, 1);
    return (((ber_tag_t)-1));
  }
  tag = ber_peek_tag(ber, &len);
  if (tag == ((ber_tag_t)-1)) {
    ld->ld_errno = (-4);
    ber_free(ber, 1);
    return (((ber_tag_t)-1));
  }
  *bp = ber;
  return tag;
}

c_fn static void merge_error_info(LDAP * ld, LDAPRequest * parentr, LDAPRequest * lr) {
  if (lr->lr_res_errno == 9) {
    parentr->lr_res_errno = lr->lr_res_errno;
    if (lr->lr_res_error != ((void *)0)) {
      (void)ldap_append_referral(ld, &parentr->lr_res_error, lr->lr_res_error);
    }
  } else
    if (lr->lr_res_errno != 0 && parentr->lr_res_errno == 0) {
      parentr->lr_res_errno = lr->lr_res_errno;
      if (parentr->lr_res_error != ((void *)0)) {
        (ber_memfree_x((parentr->lr_res_error), ((void *)0)));
      }
      parentr->lr_res_error = lr->lr_res_error;
      lr->lr_res_error = ((void *)0);
      if ((((32) <= ((lr->lr_res_errno))) && (((lr->lr_res_errno)) <= (36)))) {
        if (parentr->lr_res_matched != ((void *)0)) {
          (ber_memfree_x((parentr->lr_res_matched), ((void *)0)));
        }
        parentr->lr_res_matched = lr->lr_res_matched;
        lr->lr_res_matched = ((void *)0);
      }
    }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "merged parent (id %d) error info:  ", parentr->lr_msgid);
  } while (0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "result errno %d, error <%s>, matched <%s>\x0a", parentr->lr_res_errno, parentr->lr_res_error ? parentr->lr_res_error : "", parentr->lr_res_matched ? parentr->lr_res_matched : "");
  } while (0);
}

c_fn int ldap_msgtype(LDAPMessage * lm) {
  ((void)(sizeof(((lm != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lm != ((void *)0)) { } else __assert_fail("lm != NULL", "result.c", 1343, __PRETTY_FUNCTION__); }));
  return (lm != ((void *)0)) ? (int)lm->lm_msgtype : -1;
}

c_fn int ldap_msgid(LDAPMessage * lm) {
  ((void)(sizeof(((lm != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lm != ((void *)0)) { } else __assert_fail("lm != NULL", "result.c", 1351, __PRETTY_FUNCTION__); }));
  return (lm != ((void *)0)) ? lm->lm_msgid : -1;
}

c_fn const char * ldap_int_msgtype2str(ber_tag_t tag) {
  switch (tag) {
  case ((ber_tag_t)105U):
    return "add";
  case ((ber_tag_t)97U):
    return "bind";
  case ((ber_tag_t)111U):
    return "compare";
  case ((ber_tag_t)107U):
    return "delete";
  case ((ber_tag_t)120U):
    return "extended-result";
  case ((ber_tag_t)121U):
    return "intermediate";
  case ((ber_tag_t)103U):
    return "modify";
  case ((ber_tag_t)109U):
    return "rename";
  case ((ber_tag_t)100U):
    return "search-entry";
  case ((ber_tag_t)115U):
    return "search-reference";
  case ((ber_tag_t)101U):
    return "search-result";
  }
  return "unknown";
}

c_fn int ldap_msgfree(LDAPMessage * lm) {
  LDAPMessage * next;
  int type = 0;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_msgfree\x0a");
  } while (0);
  for (; lm != ((void *)0); lm = next) {
    next = lm->lm_chain;
    type = lm->lm_msgtype;
    ber_free(lm->lm_ber, 1);
    (ber_memfree_x(((char *)lm), ((void *)0)));
  }
  return type;
}

c_fn int ldap_msgdelete(LDAP * ld, int msgid) {
  LDAPMessage * lm;
  LDAPMessage * prev;
  int rc = 0;
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "result.c", 1405, __PRETTY_FUNCTION__); }));
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_msgdelete ld=%p msgid=%d\x0a", (void *)ld, msgid);
  } while (0);
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_res_mutex);
  prev = ((void *)0);
  for (lm = ld->ldc->ldc_responses; lm != ((void *)0); lm = lm->lm_next) {
    if (lm->lm_msgid == msgid) {
      break;
    }
    prev = lm;
  }
  if (lm == ((void *)0)) {
    rc = -1;
  } else {
    if (prev == ((void *)0)) {
      ld->ldc->ldc_responses = lm->lm_next;
    } else {
      prev->lm_next = lm->lm_next;
    }
  }
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_res_mutex);
  if (lm) {
    switch (ldap_msgfree(lm)) {
    case ((ber_tag_t)100U):
    case ((ber_tag_t)115U):
    case ((ber_tag_t)121U):
      rc = -1;
    break;
    default:
      break;
    }
  }
  return rc;
}

c_fn static int ldap_abandoned(LDAP * ld, ber_int_t msgid) {
  int ret;
  int idx;
  ((void)(sizeof(((msgid >= 0) ? 1 : 0))), __c_stmt_expr({ if (msgid >= 0) { } else __assert_fail("msgid >= 0", "result.c", 1457, __PRETTY_FUNCTION__); }));
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_abandon_mutex);
  ret = ldap_int_bisect_find(ld->ldc->ldc_abandoned, ld->ldc->ldc_nabandoned, msgid, &idx);
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_abandon_mutex);
  return ret;
}

c_fn static int ldap_mark_abandoned(LDAP * ld, ber_int_t msgid) {
  int ret;
  int idx;
  ((void)(sizeof(((msgid >= 0) ? 1 : 0))), __c_stmt_expr({ if (msgid >= 0) { } else __assert_fail("msgid >= 0", "result.c", 1473, __PRETTY_FUNCTION__); }));
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_abandon_mutex);
  ret = ldap_int_bisect_find(ld->ldc->ldc_abandoned, ld->ldc->ldc_nabandoned, msgid, &idx);
  if (ret <= 0) {
    ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_abandon_mutex);
    return ret;
  }
  ret = ldap_int_bisect_delete(&ld->ldc->ldc_abandoned, &ld->ldc->ldc_nabandoned, msgid, idx);
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_abandon_mutex);
  return ret;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Result
