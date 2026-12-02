import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Abandon

open C99

c_tu_begin sourceTU "libraries/libldap/abandon.c"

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

c_proto extern int ber_flush2(Sockbuf * sb, BerElement * ber, int freeit);

c_proto extern int ber_sockbuf_ctrl(Sockbuf * sb, int opt, void * arg);

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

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

c_typedef int (*AVL_CMP)(const void *, const void *);

c_proto extern void * ldap_tavl_find(TAvlnode * arg0, const void * arg1, AVL_CMP arg2);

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

c_proto extern int ldap_abandon_ext(LDAP * ld, int msgid, LDAPControl * * serverctrls, LDAPControl * * clientctrls);

c_proto extern int ldap_abandon(LDAP * ld, int msgid);

c_proto extern int ldap_msgdelete(LDAP * ld, int msgid);

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_proto extern int ldap_pvt_discard(struct ldap * ld, ber_int_t msgid);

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

c_proto extern int ldap_int_bisect_insert(ber_int_t * * vp, ber_len_t * np, int id, int idx);

c_proto extern int ldap_int_bisect_delete(ber_int_t * * vp, ber_len_t * np, int id, int idx);

c_global extern struct ldapoptions ldap_int_global_options;

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_proto extern int ldap_int_put_controls(LDAP * ld, LDAPControl *const * ctrls, BerElement * ber);

c_proto extern int ldap_int_client_controls(LDAP * ld, LDAPControl * * ctrlp);

c_proto extern BerElement * ldap_alloc_ber_with_options(LDAP * ld);

c_proto extern int ldap_req_cmp(const void * l, const void * r);

c_proto extern void ldap_free_request(LDAP * ld, LDAPRequest * lr);

c_proto extern void ldap_free_connection(LDAP * ld, LDAPConn * lc, int force, int unbind);

c_proto static int do_abandon(LDAP * ld, ber_int_t origid, LDAPRequest * lr, LDAPControl * * sctrls, int sendabandon);

c_fn int ldap_abandon_ext(LDAP * ld, int msgid, LDAPControl * * sctrls, LDAPControl * * cctrls) {
  int rc;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_abandon_ext %d\x0a", msgid);
  } while (0);
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
  rc = ldap_int_client_controls(ld, cctrls);
  if (rc == 0) {
    rc = do_abandon(ld, msgid, ((void *)0), sctrls, 1);
  }
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
  return rc;
}

c_fn int ldap_abandon(LDAP * ld, int msgid) {
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_abandon %d\x0a", msgid);
  } while (0);
  return ldap_abandon_ext(ld, msgid, ((void *)0), ((void *)0)) == 0 ? 0 : -1;
}

c_fn int ldap_pvt_discard(LDAP * ld, ber_int_t msgid) {
  int rc;
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
  rc = do_abandon(ld, msgid, ((void *)0), ((void *)0), 0);
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
  return rc;
}

c_fn static int do_abandon(LDAP * ld, ber_int_t origid, LDAPRequest * lr, LDAPControl * * sctrls, int sendabandon) {
  BerElement * ber;
  int i;
  int err;
  ber_int_t msgid = origid;
  Sockbuf * sb;
  LDAPRequest needle = {
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, { 0 }, 0, 0,
    0, 0, 0
  };
  needle.lr_msgid = origid;
  if (lr != ((void *)0)) {
    msgid = lr->lr_msgid;
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "do_abandon origid %d, msgid %d\x0a", origid, msgid);
    } while (0);
  } else
    if ((lr = ldap_tavl_find(ld->ldc->ldc_requests, &needle, ldap_req_cmp)) != ((void *)0)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "do_abandon origid %d, msgid %d\x0a", origid, msgid);
      } while (0);
      if (lr->lr_parent != ((void *)0)) {
        ld->ld_errno = (-9);
        return ((-9));
      }
      msgid = lr->lr_msgid;
    }
  if (lr != ((void *)0)) {
    LDAPRequest * * childp = &lr->lr_child;
    needle.lr_msgid = lr->lr_msgid;
    if (lr->lr_status != 1) {
      sendabandon = 0;
    }
    while (*childp) {
      LDAPRequest * child = *childp;
      (void)do_abandon(ld, lr->lr_origid, child, sctrls, sendabandon);
      if (*childp == child) {
        childp = &child->lr_refnext;
      }
    }
  }
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
  err = ldap_msgdelete(ld, msgid);
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
  if (err == 0) {
    ld->ld_errno = 0;
    return 0;
  }
  if (lr != ((void *)0)) {
    lr = ldap_tavl_find(ld->ldc->ldc_requests, &needle, ldap_req_cmp);
  }
  err = 0;
  if (sendabandon) {
    if (ber_sockbuf_ctrl(ld->ldc->ldc_sb, 1, ((void *)0)) == -1) {
      err = -1;
      ld->ld_errno = (-1);
    } else
      if ((ber = ldap_alloc_ber_with_options(ld)) == ((void *)0)) {
        err = -1;
        ld->ld_errno = (-10);
      } else {
        do {
          ldap_pvt_thread_mutex_lock(&(ld)->ldc->ldc_msgid_mutex);
          (i) = ++(ld)->ldc->ldc_msgid;
          ldap_pvt_thread_mutex_unlock(&(ld)->ldc->ldc_msgid_mutex);
        } while (0);
        {
          err = ber_printf(ber, "{iti", i, ((ber_tag_t)80U), msgid);
        }
        if (err == -1) {
          ld->ld_errno = (-3);
        } else {
          if (ldap_int_put_controls(ld, sctrls, ber) != 0) {
            err = -1;
          } else {
            err = ber_printf(ber, "N}");
            if (err == -1) {
              ld->ld_errno = (-3);
            }
          }
        }
        if (err == -1) {
          ber_free(ber, 1);
        } else {
          if (lr != ((void *)0)) {
            ((void)(sizeof(((lr->lr_conn != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lr->lr_conn != ((void *)0)) { } else __assert_fail("lr->lr_conn != NULL", "abandon.c", 262, __PRETTY_FUNCTION__); }));
            sb = lr->lr_conn->lconn_sb;
          } else {
            sb = ld->ldc->ldc_sb;
          }
          if (ber_flush2(sb, ber, ((1) | (2))) != 0) {
            ld->ld_errno = (-1);
            err = -1;
          } else {
            err = 0;
          }
        }
      }
  }
  if (lr != ((void *)0)) {
    LDAPConn * lc;
    int freeconn = 0;
    if (sendabandon || lr->lr_status == 4) {
      freeconn = 1;
      lc = lr->lr_conn;
    }
    if (origid == msgid) {
      ldap_free_request(ld, lr);
    } else {
      lr->lr_abandoned = 1;
    }
    if (freeconn) {
      ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_req_mutex);
      ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_conn_mutex);
      ldap_free_connection(ld, lc, 0, 1);
      ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_conn_mutex);
      ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_req_mutex);
    }
  }
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_abandon_mutex);
  i = 0;
  if (ld->ldc->ldc_nabandoned == 0 || ldap_int_bisect_find(ld->ldc->ldc_abandoned, ld->ldc->ldc_nabandoned, msgid, &i) == 0) {
    ldap_int_bisect_insert(&ld->ldc->ldc_abandoned, &ld->ldc->ldc_nabandoned, msgid, i);
  }
  if (err != -1) {
    ld->ld_errno = 0;
  }
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_abandon_mutex);
  return (ld->ld_errno);
}

c_fn int ldap_int_bisect_find(ber_int_t * v, ber_len_t n, ber_int_t id, int * idxp) {
  int begin;
  int end;
  int rc = 0;
  ((void)(sizeof(((id >= 0) ? 1 : 0))), __c_stmt_expr({ if (id >= 0) { } else __assert_fail("id >= 0", "abandon.c", 343, __PRETTY_FUNCTION__); }));
  begin = 0;
  end = n - 1;
  if (n <= 0 || id < v[begin]) {
    *idxp = 0;
  } else
    if (id > v[end]) {
      *idxp = n;
    } else {
      int pos;
      ber_int_t curid;
      do {
        pos = (begin + end) / 2;
        curid = v[pos];
        if (id < curid) {
          end = pos - 1;
        } else
          if (id > curid) {
            begin = ++pos;
          } else {
            rc = 1;
            break;
          }
      } while (end >= begin);
      *idxp = pos;
    }
  return rc;
}

c_fn int ldap_int_bisect_insert(ber_int_t * * vp, ber_len_t * np, int id, int idx) {
  ber_int_t * v;
  ber_len_t n;
  int i;
  ((void)(sizeof(((vp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (vp != ((void *)0)) { } else __assert_fail("vp != NULL", "abandon.c", 401, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((np != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (np != ((void *)0)) { } else __assert_fail("np != NULL", "abandon.c", 402, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((idx >= 0) ? 1 : 0))), __c_stmt_expr({ if (idx >= 0) { } else __assert_fail("idx >= 0", "abandon.c", 403, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((((unsigned int)idx <= *np) ? 1 : 0))), __c_stmt_expr({ if ((unsigned int)idx <= *np) { } else __assert_fail("(unsigned) idx <= *np", "abandon.c", 404, __PRETTY_FUNCTION__); }));
  n = *np;
  v = ber_memrealloc(*vp, (sizeof(ber_int_t)) * (n + 1));
  if (v == ((void *)0)) {
    return -1;
  }
  *vp = v;
  for (i = n; i > idx; i.-) {
    v[i] = v[i - 1];
  }
  v[idx] = id;
  ++(*np);
  return 0;
}

c_fn int ldap_int_bisect_delete(ber_int_t * * vp, ber_len_t * np, int id, int idx) {
  ber_int_t * v;
  ber_len_t i;
  ber_len_t n;
  ((void)(sizeof(((vp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (vp != ((void *)0)) { } else __assert_fail("vp != NULL", "abandon.c", 441, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((np != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (np != ((void *)0)) { } else __assert_fail("np != NULL", "abandon.c", 442, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((idx >= 0) ? 1 : 0))), __c_stmt_expr({ if (idx >= 0) { } else __assert_fail("idx >= 0", "abandon.c", 443, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((((unsigned int)idx < *np) ? 1 : 0))), __c_stmt_expr({ if ((unsigned int)idx < *np) { } else __assert_fail("(unsigned) idx < *np", "abandon.c", 444, __PRETTY_FUNCTION__); }));
  v = *vp;
  ((void)(sizeof(((v[idx] == id) ? 1 : 0))), __c_stmt_expr({ if (v[idx] == id) { } else __assert_fail("v[ idx ] == id", "abandon.c", 448, __PRETTY_FUNCTION__); }));
  .-(*np);
  n = *np;
  for (i = idx; i < n; i++) {
    v[i] = v[i + 1];
  }
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Abandon
