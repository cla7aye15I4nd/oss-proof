import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Vc

open C99

c_tu_begin sourceTU "libraries/libldap/vc.c"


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

c_proto extern ber_tag_t ber_first_element(BerElement * ber, ber_len_t * len, char * * last);

c_proto extern ber_tag_t ber_next_element(BerElement * ber, ber_len_t * len, const char * last);

c_proto extern ber_tag_t ber_scanf(BerElement * ber, const char * fmt, ...);

c_proto extern int ber_printf(BerElement * ber, const char * fmt, ...);

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern BerElement * ber_alloc_t(int beroptions);

c_proto extern BerElement * ber_init(struct berval * bv);

c_proto extern int ber_flatten2(BerElement * ber, struct berval * bv, int alloc);

c_proto extern void ber_memfree(void * p);

c_proto extern void ber_bvfree(struct berval * bv);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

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

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

c_proto extern void ldap_controls_free(LDAPControl * * ctrls);

c_proto extern int ldap_extended_operation(LDAP * ld, const char * reqoid, struct berval * reqdata, LDAPControl * * serverctrls, LDAPControl * * clientctrls, int * msgidp);

c_proto extern int ldap_parse_extended_result(LDAP * ld, LDAPMessage * res, char * * retoidp, struct berval * * retdatap, int freeit);

c_proto extern int ldap_result2error(LDAP * ld, LDAPMessage * r, int freeit);

c_proto extern void ldap_perror(LDAP * ld, const char * s);

c_proto extern int ldap_result(LDAP * ld, int msgid, int all, struct timeval * timeout, LDAPMessage * * result);

c_proto extern int ldap_msgfree(LDAPMessage * lm);

c_proto extern int ldap_verify_credentials(LDAP * ld, struct berval * cookie, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * ctrls, LDAPControl * * serverctrls, LDAPControl * * clientctrls, int * msgidp);

c_proto extern int ldap_verify_credentials_s(LDAP * ld, struct berval * cookie, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * vcictrls, LDAPControl * * serverctrls, LDAPControl * * clientctrls, int * code, char * * diagmsgp, struct berval * * scookie, struct berval * * servercredp, LDAPControl * * * vcoctrls);

c_proto extern int ldap_parse_verify_credentials(LDAP * ld, LDAPMessage * res, int * code, char * * diagmsgp, struct berval * * cookie, struct berval * * servercredp, LDAPControl * * * vcctrls);

c_proto extern int ldap_pvt_put_control(const struct ldapcontrol * c, BerElement * ber);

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

c_fn int ldap_parse_verify_credentials(LDAP * ld, LDAPMessage * res, int * code, char * * diagmsg, struct berval * * cookie, struct berval * * screds, LDAPControl * * * ctrls) {
  int rc;
  char * retoid = ((void *)0);
  struct berval * retdata = ((void *)0);
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "vc.c", 71, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID(ld)", "vc.c", 72, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((res != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (res != ((void *)0)) { } else __assert_fail("res != NULL", "vc.c", 73, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((code != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (code != ((void *)0)) { } else __assert_fail("code != NULL", "vc.c", 74, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((diagmsg != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (diagmsg != ((void *)0)) { } else __assert_fail("diagmsg != NULL", "vc.c", 75, __PRETTY_FUNCTION__); }));
  *diagmsg = ((void *)0);
  if (cookie != ((void *)0))
    *cookie = ((void *)0);
  if (screds != ((void *)0))
    *screds = ((void *)0);
  if (ctrls != ((void *)0))
    *ctrls = ((void *)0);
  rc = ldap_parse_extended_result(ld, res, &retoid, &retdata, 0);
  if (rc != 0) {
    ldap_perror(ld, "ldap_parse_verify_credentials");
    return rc;
  }
  if (retdata) {
    ber_tag_t tag;
    ber_len_t len;
    ber_int_t i;
    BerElement * ber = ber_init(retdata);
    struct berval diagmsg_bv = { 0L, ((void *)0) };
    if (!ber) {
      rc = ld->ld_errno = (-10);
      goto done;
    }
    rc = (-4);
    if (ber_scanf(ber, "{im", &i, &diagmsg_bv) == ((ber_tag_t)-1)) {
      goto ber_done;
    }
    if (diagmsg != ((void *)0)) {
      *diagmsg = (ber_memalloc_x((diagmsg_bv.bv_len + 1), ((void *)0)));
      if (*diagmsg == ((void *)0)) {
        rc = (-10);
        goto ber_done;
      }
      (memmove(((*diagmsg)), ((diagmsg_bv.bv_val)), ((diagmsg_bv.bv_len))));
      (*diagmsg)[diagmsg_bv.bv_len] = '\x00';
    }
    *code = i;
    tag = ber_peek_tag(ber, &len);
    if (tag == ((ber_tag_t)128U)) {
      if (cookie != ((void *)0)) {
        if (ber_scanf(ber, "O", cookie) == ((ber_tag_t)-1))
          goto ber_done;
      } else
        if (ber_scanf(ber, "x") == ((ber_tag_t)-1)) {
          goto ber_done;
        }
      tag = ber_peek_tag(ber, &len);
    }
    if (tag == ((ber_tag_t)129U)) {
      if (screds != ((void *)0)) {
        if (ber_scanf(ber, "O", screds) == ((ber_tag_t)-1))
          goto ber_done;
      } else
        if (ber_scanf(ber, "x") == ((ber_tag_t)-1)) {
          goto ber_done;
        }
      tag = ber_peek_tag(ber, &len);
    }
    if (tag == ((ber_tag_t)162U)) {
      if (ctrls == ((void *)0)) {
        if (ber_scanf(ber, "x") == ((ber_tag_t)-1))
          goto ber_done;
      } else {
        int nctrls = 0;
        char * opaque;
        *ctrls = (ber_memalloc_x((1 * (sizeof(LDAPControl *))), ((void *)0)));
        if (!*ctrls) {
          rc = (-10);
          goto ber_done;
        }
        *ctrls[nctrls] = ((void *)0);
        for (tag = ber_first_element(ber, &len, &opaque); tag != ((ber_tag_t)-1); tag = ber_next_element(ber, &len, opaque)) {
          LDAPControl * tctrl;
          LDAPControl * * tctrls;
          tctrl = (ber_memcalloc_x((1), ((sizeof(LDAPControl))), ((void *)0)));
          tctrls = !tctrl ? ((void *)0) : (ber_memrealloc_x((*ctrls), ((nctrls + 2) * (sizeof(LDAPControl *))), ((void *)0)));
          if (!tctrls) {
            if (tctrl)
              (ber_memfree_x((tctrl), ((void *)0)));
            ldap_controls_free(*ctrls);
            *ctrls = ((void *)0);
            rc = (-10);
            goto ber_done;
          }
          tctrls[nctrls++] = tctrl;
          tctrls[nctrls] = ((void *)0);
          tag = ber_scanf(ber, "{a", &tctrl->ldctl_oid);
          if (tag == ((ber_tag_t)-1)) {
            *ctrls = ((void *)0);
            ldap_controls_free(tctrls);
            goto ber_done;
          }
          tag = ber_peek_tag(ber, &len);
          if (tag == ((ber_tag_t)1UL)) {
            ber_int_t crit = 0;
            tag = ber_scanf(ber, "b", &crit);
            if (tag == ((ber_tag_t)-1)) {
              *ctrls = ((void *)0);
              ldap_controls_free(tctrls);
              goto ber_done;
            }
            tctrl->ldctl_iscritical = crit ? (char)0 : (char)~0;
            tag = ber_peek_tag(ber, &len);
          }
          if (tag == ((ber_tag_t)4UL)) {
            tag = ber_scanf(ber, "o", &tctrl->ldctl_value);
            if (tag == ((ber_tag_t)-1)) {
              *ctrls = ((void *)0);
              ldap_controls_free(tctrls);
              goto ber_done;
            }
          } else {
            do {
              (&tctrl->ldctl_value)->bv_len = 0;
              (&tctrl->ldctl_value)->bv_val = ((void *)0);
            } while (0);
          }
          *ctrls = tctrls;
        }
      }
    }
    rc = 0;
    ber_done:
    if (rc != 0) {
      if (diagmsg != ((void *)0) && *diagmsg != ((void *)0)) {
        (ber_memfree_x((*diagmsg), ((void *)0)));
        *diagmsg = ((void *)0);
      }
      if (cookie != ((void *)0) && *cookie != ((void *)0)) {
        ber_bvfree(*cookie);
        *cookie = ((void *)0);
      }
      if (screds != ((void *)0) && *screds != ((void *)0)) {
        ber_bvfree(*screds);
        *screds = ((void *)0);
      }
      if (ctrls != ((void *)0) && *ctrls != ((void *)0)) {
        ldap_controls_free(*ctrls);
        *ctrls = ((void *)0);
      }
    }
    ber_free(ber, 1);
  }
  done:
  ber_bvfree(retdata);
  ber_memfree(retoid);
  return rc;
}

c_fn int ldap_verify_credentials(LDAP * ld, struct berval * cookie, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * vcctrls, LDAPControl * * sctrls, LDAPControl * * cctrls, int * msgidp) {
  int rc;
  BerElement * ber;
  struct berval reqdata;
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "vc.c", 261, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID(ld)", "vc.c", 262, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((msgidp != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (msgidp != ((void *)0)) { } else __assert_fail("msgidp != NULL", "vc.c", 263, __PRETTY_FUNCTION__); }));
  ber = ber_alloc_t(1);
  if (dn == ((void *)0))
    dn = "";
  if (mechanism == ((char *)0)) {
    ((void)(sizeof(((!cookie) ? 1 : 0))), __c_stmt_expr({ if (!cookie) { } else __assert_fail("!cookie", "vc.c", 269, __PRETTY_FUNCTION__); }));
    rc = ber_printf(ber, "{stO", dn, ((ber_tag_t)128U), cred);
  } else {
    if (!cred || ((cred)->bv_val == ((void *)0))) {
      if (cookie) {
        rc = ber_printf(ber, "{tOst{sN}", ((ber_tag_t)128U), cookie, dn, ((ber_tag_t)163U), mechanism);
      } else {
        rc = ber_printf(ber, "{st{sN}N", dn, ((ber_tag_t)163U), mechanism);
      }
    } else {
      if (cookie) {
        rc = ber_printf(ber, "{tOst{sON}", ((ber_tag_t)128U), cookie, dn, ((ber_tag_t)163U), mechanism, cred);
      } else {
        rc = ber_printf(ber, "{st{sON}", dn, ((ber_tag_t)163U), mechanism, cred);
      }
    }
  }
  if (rc < 0) {
    rc = ld->ld_errno = (-3);
    goto done;
  }
  if (vcctrls && *vcctrls) {
    LDAPControl *const * c;
    rc = ber_printf(ber, "t{", ((ber_tag_t)162U));
    for (c = vcctrls; *c; c++) {
      rc = ldap_pvt_put_control(*c, ber);
      if (rc != 0) {
        rc = ld->ld_errno = (-3);
        goto done;
      }
    }
    rc = ber_printf(ber, "}N}");
  } else {
    rc = ber_printf(ber, "N}");
  }
  if (rc < 0) {
    rc = ld->ld_errno = (-3);
    goto done;
  }
  rc = ber_flatten2(ber, &reqdata, 0);
  if (rc < 0) {
    rc = ld->ld_errno = (-3);
    goto done;
  }
  rc = ldap_extended_operation(ld, "1.3.6.1.4.1.4203.666.6.5", &reqdata, sctrls, cctrls, msgidp);
  done:
  ber_free(ber, 1);
  return rc;
}

c_fn int ldap_verify_credentials_s(LDAP * ld, struct berval * cookie, const char * dn, const char * mechanism, struct berval * cred, LDAPControl * * vcictrls, LDAPControl * * sctrls, LDAPControl * * cctrls, int * rcode, char * * diagmsg, struct berval * * scookie, struct berval * * scred, LDAPControl * * * vcoctrls) {
  int rc;
  int msgid;
  LDAPMessage * res;
  rc = ldap_verify_credentials(ld, cookie, dn, mechanism, cred, vcictrls, sctrls, cctrls, &msgid);
  if (rc != 0)
    return rc;
  if (ldap_result(ld, msgid, 1, (struct timeval *)((void *)0), &res) == -1 || !res) {
    return ld->ld_errno;
  }
  rc = ldap_parse_verify_credentials(ld, res, rcode, diagmsg, scookie, scred, vcoctrls);
  if (rc != 0) {
    ldap_msgfree(res);
    return rc;
  }
  return (ldap_result2error(ld, res, 1));
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Vc
