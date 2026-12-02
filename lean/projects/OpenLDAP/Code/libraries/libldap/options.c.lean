import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Options

open C99

c_tu_begin sourceTU "libraries/libldap/options.c"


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

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto extern int ber_sockbuf_ctrl(Sockbuf * sb, int opt, void * arg);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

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

c_struct ldapapiinfo {
  int ldapai_info_version;
  int ldapai_api_version;
  int ldapai_protocol_version;
  char * * ldapai_extensions;
  char * ldapai_vendor_name;
  int ldapai_vendor_version;
};

c_struct ldap_apifeature_info {
  int ldapaif_info_version;
  char * ldapaif_name;
  int ldapaif_version;
};

c_typedef struct ldap_apifeature_info LDAPAPIFeatureInfo;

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

c_proto extern int ldap_get_option(LDAP * ld, int option, void * outvalue);

c_proto extern int ldap_set_option(LDAP * ld, int option, const void * invalue);

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_proto extern int ldap_set_rebind_proc(LDAP * ld, LDAP_REBIND_PROC * rebind_proc, void * params);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_proto extern int ldap_set_nextref_proc(LDAP * ld, LDAP_NEXTREF_PROC * nextref_proc, void * params);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

c_proto extern int ldap_set_urllist_proc(LDAP * ld, LDAP_URLLIST_PROC * urllist_proc, void * params);

c_proto extern void ldap_controls_free(LDAPControl * * ctrls);

c_proto extern LDAPControl * * ldap_controls_dup(LDAPControl *const * controls);

c_proto extern int ldap_url_parselist_ext(struct ldap_url_desc * * ludlist, const char * url, const char * sep, unsigned int flags);

c_proto extern char * ldap_url_list2urls(struct ldap_url_desc * ludlist);

c_proto extern void ldap_free_urllist(struct ldap_url_desc * ludlist);

c_proto extern void ldap_charray_free(char * * a);

c_proto extern char * * ldap_str2charray(const char * str, const char * brkstr);

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_proto extern int ldap_pvt_tls_get_option(struct ldap * ld, int option, void * arg);

c_proto extern int ldap_pvt_tls_set_option(struct ldap * ld, int option, void * arg);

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

c_typedef struct ldapsourceip ldapsourceip;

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

c_proto extern void ldap_int_initialize(struct ldapoptions * arg0, int * arg1);

c_proto extern int ldap_int_timeval_dup(struct timeval * * dest, const struct timeval * tm);

c_proto extern int ldap_validate_and_fill_sourceip(char * * source_ip_lst, ldapsourceip * temp_source_ip);

c_proto extern LDAPURLDesc * ldap_url_duplist(LDAPURLDesc * ludlist);

c_proto extern int ldap_url_parsehosts(LDAPURLDesc * * ludlist, const char * hosts, int port);

c_proto extern char * ldap_url_list2hosts(LDAPURLDesc * ludlist);

c_proto extern char * * ldap_value_dup(char *const * vals);

c_global static const LDAPAPIFeatureInfo features[7] = { { (1), "X_OPENLDAP", 0 }, { (1), "THREAD_SAFE", 1 }, { (1), "SESSION_THREAD_SAFE", 1 }, { (1), "OPERATION_THREAD_SAFE", 1 }, { (1), "X_OPENLDAP_REENTRANT", 1 }, { (1), "X_OPENLDAP_THREAD_SAFE", 1 }, { 0, ((void *)0), 0 } };

c_fn int ldap_get_option(LDAP * ld, int option, void * outvalue) {
  struct ldapoptions * lo;
  int rc = (-1);
  lo = (&ldap_int_global_options);
  if (((void *)0) == lo) {
    return (-10);
  }
  if (lo->ldo_valid != 1) {
    ldap_int_initialize(lo, ((void *)0));
    if (lo->ldo_valid != 1)
      return (-2);
  }
  if (ld != ((void *)0)) {
    if (!((ld)->ldc->ldc_options.ldo_valid == 2)) {
      return (-1);
    }
    lo = &ld->ldc->ldc_options;
  }
  if (outvalue == ((void *)0)) {
    return (-1);
  }
  ldap_pvt_thread_mutex_lock(&lo->ldo_mutex);
  switch (option) {
  case 0:
    {
      struct ldapapiinfo * info = (struct ldapapiinfo *)outvalue;
      if (info == ((void *)0)) {
        break;
      }
      if (info->ldapai_info_version != (1)) {
        info->ldapai_info_version = (1);
        break;
      }
      info->ldapai_api_version = 3001;
      info->ldapai_protocol_version = 3;
      if (features[0].ldapaif_name == ((void *)0)) {
        info->ldapai_extensions = ((void *)0);
      } else {
        int i;
        info->ldapai_extensions = (ber_memalloc_x(((sizeof(char *)) * (sizeof((features))) / (sizeof(LDAPAPIFeatureInfo))), ((void *)0)));
        if (info->ldapai_extensions == ((void *)0)) {
          rc = (-10);
          break;
        }
        for (i = 0; features[i].ldapaif_name != ((void *)0); i++) {
          info->ldapai_extensions[i] = (ber_strdup_x((features[i].ldapaif_name), ((void *)0)));
          if (info->ldapai_extensions[i] == ((void *)0)) {
            rc = (-10);
            break;
          }
        }
        if (features[i].ldapaif_name != ((void *)0)) {
          break;
        }
        info->ldapai_extensions[i] = ((void *)0);
      }
      info->ldapai_vendor_name = (ber_strdup_x(("OpenLDAP"), ((void *)0)));
      info->ldapai_vendor_version = 0;
      rc = 0;
      break;
    }
  break;
  case 1:
    if (ld == ((void *)0) || ld->ldc->ldc_sb == ((void *)0)) {
      break;
    }
  ber_sockbuf_ctrl(ld->ldc->ldc_sb, 1, outvalue);
  rc = 0;
  break;
  case 20488:
    if (ld == ((void *)0))
      break;
  *(Sockbuf * *)outvalue = ld->ldc->ldc_sb;
  rc = 0;
  break;
  case 20482:
    if (lo->ldo_tm_api.tv_sec < 0) {
      *(void * *)outvalue = ((void *)0);
    } else
      if (ldap_int_timeval_dup(outvalue, &lo->ldo_tm_api) != 0) {
        break;
      }
  rc = 0;
  break;
  case 20485:
    if (lo->ldo_tm_net.tv_sec < 0) {
      *(void * *)outvalue = ((void *)0);
    } else
      if (ldap_int_timeval_dup(outvalue, &lo->ldo_tm_net) != 0) {
        break;
      }
  rc = 0;
  break;
  case 2:
    *(int *)outvalue = lo->ldo_deref;
  rc = 0;
  break;
  case 20483:
    *(int *)outvalue = lo->ldo_refhoplimit;
  rc = 0;
  break;
  case 3:
    *(int *)outvalue = lo->ldo_sizelimit;
  rc = 0;
  break;
  case 4:
    *(int *)outvalue = lo->ldo_timelimit;
  rc = 0;
  break;
  case 8:
    *(int *)outvalue = (int)((lo)->ldo_booleans & ((unsigned long)1 << (0)) ? -1 : 0);
  rc = 0;
  break;
  case 9:
    *(int *)outvalue = (int)((lo)->ldo_booleans & ((unsigned long)1 << (1)) ? -1 : 0);
  rc = 0;
  break;
  case 17:
    *(int *)outvalue = lo->ldo_version;
  rc = 0;
  break;
  case 18:
    *(LDAPControl * * *)outvalue = ldap_controls_dup(lo->ldo_sctrls);
  rc = 0;
  break;
  case 19:
    *(LDAPControl * * *)outvalue = ldap_controls_dup(lo->ldo_cctrls);
  rc = 0;
  break;
  case 48:
    *(char * *)outvalue = ldap_url_list2hosts(lo->ldo_defludp);
  rc = 0;
  break;
  case 20500:
    if (lo->ldo_local_ip_addrs.local_ip_addrs == ((void *)0)) {
      *(void * *)outvalue = ((void *)0);
    } else {
      *(char * *)outvalue = (ber_strdup_x((lo->ldo_local_ip_addrs.local_ip_addrs), ((void *)0)));
    }
  rc = 0;
  break;
  case 20486:
    *(char * *)outvalue = ldap_url_list2urls(lo->ldo_defludp);
  rc = 0;
  break;
  case 20489:
    if (lo->ldo_defbase == ((void *)0)) {
      *(char * *)outvalue = ((void *)0);
    } else {
      *(char * *)outvalue = (ber_strdup_x((lo->ldo_defbase), ((void *)0)));
    }
  rc = 0;
  break;
  case 20496:
    *(int *)outvalue = (int)((lo)->ldo_booleans & ((unsigned long)1 << (4)) ? -1 : 0);
  rc = 0;
  break;
  case 20497:
    {
      ldaplist * * ll = &lo->ldo_conn_cbs;
      for (; *ll; ll = &(*ll)->ll_next) {
        if ((*ll)->ll_data == outvalue) {
          ldaplist * lc = *ll;
          *ll = lc->ll_next;
          (ber_memfree_x((lc), ((void *)0)));
          break;
        }
      }
    }
  rc = 0;
  break;
  case 49:
    if (ld == ((void *)0)) {
      break;
    }
  *(int *)outvalue = ld->ld_errno;
  rc = 0;
  break;
  case 50:
    if (ld == ((void *)0)) {
      break;
    }
  if (ld->ld_error == ((void *)0)) {
    *(char * *)outvalue = ((void *)0);
  } else {
    *(char * *)outvalue = (ber_strdup_x((ld->ld_error), ((void *)0)));
  }
  rc = 0;
  break;
  case 51:
    if (ld == ((void *)0)) {
      break;
    }
  if (ld->ld_matched == ((void *)0)) {
    *(char * *)outvalue = ((void *)0);
  } else {
    *(char * *)outvalue = (ber_strdup_x((ld->ld_matched), ((void *)0)));
  }
  rc = 0;
  break;
  case 20487:
    if (ld == ((void *)0)) {
      break;
    }
  if (ld->ld_referrals == ((void *)0)) {
    *(char * * *)outvalue = ((void *)0);
  } else {
    *(char * * *)outvalue = ldap_value_dup(ld->ld_referrals);
  }
  rc = 0;
  break;
  case 21:
    {
      LDAPAPIFeatureInfo * info = (LDAPAPIFeatureInfo *)outvalue;
      int i;
      if (info == ((void *)0))
        break;
      if (info->ldapaif_info_version != (1)) {
        info->ldapaif_info_version = (1);
        break;
      }
      if (info->ldapaif_name == ((void *)0))
        break;
      for (i = 0; features[i].ldapaif_name != ((void *)0); i++) {
        if (!strcmp(info->ldapaif_name, features[i].ldapaif_name)) {
          info->ldapaif_version = features[i].ldapaif_version;
          rc = 0;
          break;
        }
      }
    }
  break;
  case 20481:
    *(int *)outvalue = lo->ldo_debug;
  rc = 0;
  break;
  case 20498:
    if (ld == ((void *)0)) {
      break;
    }
  ldap_pvt_thread_mutex_lock(&ld->ldc->ldc_mutex);
  *(int *)outvalue = ld->ldc->ldc_refcnt;
  ldap_pvt_thread_mutex_unlock(&ld->ldc->ldc_mutex);
  rc = 0;
  break;
  case 20499:
    *(int *)outvalue = (int)((lo)->ldo_booleans & ((unsigned long)1 << (6)) ? -1 : 0);
  rc = 0;
  break;
  case 25344:
    *(int *)outvalue = lo->ldo_keepalive_idle;
  rc = 0;
  break;
  case 25345:
    *(int *)outvalue = lo->ldo_keepalive_probes;
  rc = 0;
  break;
  case 25346:
    *(int *)outvalue = lo->ldo_keepalive_interval;
  rc = 0;
  break;
  case 20501:
    *(unsigned int *)outvalue = lo->ldo_tcp_user_timeout;
  rc = 0;
  break;
  default:
    if (ldap_pvt_tls_get_option(ld, option, outvalue) == 0) {
      rc = 0;
      break;
    }
  break;
  }
  ldap_pvt_thread_mutex_unlock(&lo->ldo_mutex);
  return (rc);
}

c_fn int ldap_set_option(LDAP * ld, int option, const void * invalue) {
  struct ldapoptions * lo;
  int * dbglvl = ((void *)0);
  int rc = (-1);
  lo = (&ldap_int_global_options);
  if (lo == ((void *)0)) {
    return (-10);
  }
  if (option == 20481) {
    dbglvl = (int *)invalue;
  }
  if (lo->ldo_valid != 1) {
    ldap_int_initialize(lo, dbglvl);
    if (lo->ldo_valid != 1)
      return (-2);
  }
  if (ld != ((void *)0)) {
    ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "options.c", 484, __PRETTY_FUNCTION__); }));
    if (!((ld)->ldc->ldc_options.ldo_valid == 2)) {
      return (-1);
    }
    lo = &ld->ldc->ldc_options;
  }
  ldap_pvt_thread_mutex_lock(&lo->ldo_mutex);
  switch (option) {
  case 8:
    if (invalue == ((void *)0)) {
      ((lo)->ldo_booleans &= ~((unsigned long)1 << (0)));
    } else {
      ((lo)->ldo_booleans |= ((unsigned long)1 << (0)));
    }
  rc = 0;
  break;
  case 9:
    if (invalue == ((void *)0)) {
      ((lo)->ldo_booleans &= ~((unsigned long)1 << (1)));
    } else {
      ((lo)->ldo_booleans |= ((unsigned long)1 << (1)));
    }
  rc = 0;
  break;
  case 20496:
    if (invalue == ((void *)0)) {
      ((lo)->ldo_booleans &= ~((unsigned long)1 << (4)));
    } else {
      ((lo)->ldo_booleans |= ((unsigned long)1 << (4)));
    }
  rc = 0;
  break;
  case 20499:
    if (invalue == ((void *)0)) {
      ((lo)->ldo_booleans &= ~((unsigned long)1 << (6)));
    } else {
      ((lo)->ldo_booleans |= ((unsigned long)1 << (6)));
    }
  rc = 0;
  break;
  case 18:
    {
      LDAPControl *const * controls = (LDAPControl *const *)invalue;
      if (lo->ldo_sctrls)
        ldap_controls_free(lo->ldo_sctrls);
      if (controls == ((void *)0) || *controls == ((void *)0)) {
        lo->ldo_sctrls = ((void *)0);
        rc = 0;
        break;
      }
      lo->ldo_sctrls = ldap_controls_dup(controls);
      if (lo->ldo_sctrls == ((void *)0)) {
        break;
      }
    }
  rc = 0;
  break;
  case 19:
    {
      LDAPControl *const * controls = (LDAPControl *const *)invalue;
      if (lo->ldo_cctrls)
        ldap_controls_free(lo->ldo_cctrls);
      if (controls == ((void *)0) || *controls == ((void *)0)) {
        lo->ldo_cctrls = ((void *)0);
        rc = 0;
        break;
      }
      lo->ldo_cctrls = ldap_controls_dup(controls);
      if (lo->ldo_cctrls == ((void *)0)) {
        break;
      }
    }
  rc = 0;
  break;
  case 48:
    {
      const char * host = (const char *)invalue;
      LDAPURLDesc * ludlist = ((void *)0);
      rc = 0;
      if (host != ((void *)0)) {
        rc = ldap_url_parsehosts(&ludlist, host, lo->ldo_defport ? lo->ldo_defport : 389);
      } else
        if (ld == ((void *)0)) {
          rc = ldap_url_parselist_ext(&ludlist, "ldap://localhost/", ((void *)0), (1U) | (2U));
        } else {
          ludlist = ldap_url_duplist(ldap_int_global_options.ldo_defludp);
          if (ludlist == ((void *)0))
            rc = (-10);
        }
      if (rc == 0) {
        if (lo->ldo_defludp != ((void *)0))
          ldap_free_urllist(lo->ldo_defludp);
        lo->ldo_defludp = ludlist;
      }
      break;
    }
  case 20500:
    {
      const char * source_ip = (const char *)invalue;
      char * * source_ip_lst = ((void *)0);
      ldapsourceip temp_source_ip;
      memset(&temp_source_ip, 0, (sizeof(ldapsourceip)));
      rc = 0;
      if (source_ip == ((void *)0)) {
        if (ld->ldc->ldc_options.ldo_local_ip_addrs.local_ip_addrs) {
          (ber_memfree_x((ld->ldc->ldc_options.ldo_local_ip_addrs.local_ip_addrs), ((void *)0)));
          memset(&ld->ldc->ldc_options.ldo_local_ip_addrs, 0, (sizeof(ldapsourceip)));
        }
      } else {
        source_ip_lst = ldap_str2charray(source_ip, " ");
        if (source_ip_lst == ((void *)0))
          rc = (-10);
        if (rc == 0) {
          rc = ldap_validate_and_fill_sourceip(source_ip_lst, &temp_source_ip);
          ldap_charray_free(source_ip_lst);
        }
        if (rc == 0) {
          if (lo->ldo_local_ip_addrs.local_ip_addrs != ((void *)0)) {
            (ber_memfree_x((lo->ldo_local_ip_addrs.local_ip_addrs), ((void *)0)));
            lo->ldo_local_ip_addrs.local_ip_addrs = ((void *)0);
          }
          lo->ldo_local_ip_addrs = temp_source_ip;
          lo->ldo_local_ip_addrs.local_ip_addrs = (ber_strdup_x((source_ip), ((void *)0)));
        }
      }
      break;
    }
  case 20486:
    {
      const char * urls = (const char *)invalue;
      LDAPURLDesc * ludlist = ((void *)0);
      rc = 0;
      if (urls != ((void *)0)) {
        rc = ldap_url_parselist_ext(&ludlist, urls, ((void *)0), (1U) | (2U));
      } else
        if (ld == ((void *)0)) {
          rc = ldap_url_parselist_ext(&ludlist, "ldap://localhost/", ((void *)0), (1U) | (2U));
        } else {
          ludlist = ldap_url_duplist(ldap_int_global_options.ldo_defludp);
          if (ludlist == ((void *)0))
            rc = 1;
        }
      switch (rc) {
      case 0:
        rc = 0;
      break;
      case 1:
        rc = (-10);
      break;
      case 2:
      case 3:
      case 4:
      case 5:
      case 6:
      case 7:
      case 8:
      case 9:
      case 10:
        rc = (-9);
      break;
      }
      if (rc == 0) {
        if (lo->ldo_defludp != ((void *)0))
          ldap_free_urllist(lo->ldo_defludp);
        lo->ldo_defludp = ludlist;
      }
      break;
    }
  case 20489:
    {
      const char * newbase = (const char *)invalue;
      char * defbase = ((void *)0);
      if (newbase != ((void *)0)) {
        defbase = (ber_strdup_x((newbase), ((void *)0)));
        if (defbase == ((void *)0)) {
          rc = (-10);
          break;
        }
      } else
        if (ld != ((void *)0) && ldap_int_global_options.ldo_defbase != ((void *)0)) {
          defbase = (ber_strdup_x((ldap_int_global_options.ldo_defbase), ((void *)0)));
          if (defbase == ((void *)0)) {
            rc = (-10);
            break;
          }
        }
      if (lo->ldo_defbase != ((void *)0))
        (ber_memfree_x((lo->ldo_defbase), ((void *)0)));
      lo->ldo_defbase = defbase;
    }
  rc = 0;
  break;
  case 50:
    {
      const char * err = (const char *)invalue;
      if (ld == ((void *)0)) {
        break;
      }
      if (ld->ld_error) {
        (ber_memfree_x((ld->ld_error), ((void *)0)));
        ld->ld_error = ((void *)0);
      }
      if (err) {
        ld->ld_error = (ber_strdup_x((err), ((void *)0)));
      }
    }
  rc = 0;
  break;
  case 51:
    {
      const char * matched = (const char *)invalue;
      if (ld == ((void *)0)) {
        break;
      }
      if (ld->ld_matched) {
        (ber_memfree_x((ld->ld_matched), ((void *)0)));
        ld->ld_matched = ((void *)0);
      }
      if (matched) {
        ld->ld_matched = (ber_strdup_x((matched), ((void *)0)));
      }
    }
  rc = 0;
  break;
  case 20487:
    {
      char *const * referrals = (char *const *)invalue;
      if (ld == ((void *)0)) {
        break;
      }
      if (ld->ld_referrals) {
        (ber_memvfree_x((void * *)(ld->ld_referrals), ((void *)0)));
      }
      if (referrals) {
        ld->ld_referrals = ldap_value_dup(referrals);
      }
    }
  rc = 0;
  break;
  case 5144909:
    {
      lo->ldo_rebind_proc = (LDAP_REBIND_PROC *)invalue;
    }
  rc = 0;
  break;
  case 5144910:
    {
      lo->ldo_rebind_params = (void *)invalue;
    }
  rc = 0;
  break;
  case 5144925:
    {
      lo->ldo_nextref_proc = (LDAP_NEXTREF_PROC *)invalue;
    }
  rc = 0;
  break;
  case 5144926:
    {
      lo->ldo_nextref_params = (void *)invalue;
    }
  rc = 0;
  break;
  case 5144941:
    {
      lo->ldo_urllist_proc = (LDAP_URLLIST_PROC *)invalue;
    }
  rc = 0;
  break;
  case 5144942:
    {
      lo->ldo_urllist_params = (void *)invalue;
    }
  rc = 0;
  break;
  case 0:
  case 1:
  case 20488:
  case 21:
    break;
  case 2:
  case 20483:
  case 3:
  case 4:
  case 17:
  case 49:
  case 20481:
  case 20482:
  case 20485:
  case 20497:
  case 25344:
  case 25345:
  case 25346:
  case 20501:
    if (invalue == ((void *)0)) {
      ldap_pvt_thread_mutex_unlock(&lo->ldo_mutex);
      return ((-1));
    }
  break;
  default:
    if (ldap_pvt_tls_set_option(ld, option, (void *)invalue) == 0) {
      ldap_pvt_thread_mutex_unlock(&lo->ldo_mutex);
      return (0);
    }
  break;
  }
  switch (option) {
  case 2:
    lo->ldo_deref = *(const int *)invalue;
  rc = 0;
  break;
  case 20483:
    lo->ldo_refhoplimit = *(const int *)invalue;
  rc = 0;
  break;
  case 3:
    lo->ldo_sizelimit = *(const int *)invalue;
  rc = 0;
  break;
  case 4:
    lo->ldo_timelimit = *(const int *)invalue;
  rc = 0;
  break;
  case 20482:
    {
      const struct timeval * tv = (const struct timeval *)invalue;
      lo->ldo_tm_api = *tv;
    }
  rc = 0;
  break;
  case 20485:
    {
      const struct timeval * tv = (const struct timeval *)invalue;
      lo->ldo_tm_net = *tv;
    }
  rc = 0;
  break;
  case 17:
    {
      int vers = *(const int *)invalue;
      if (vers < 2 || vers > 3) {
        break;
      }
      lo->ldo_version = vers;
    }
  rc = 0;
  break;
  case 49:
    {
      int err = *(const int *)invalue;
      if (ld == ((void *)0)) {
        break;
      }
      ld->ld_errno = err;
    }
  rc = 0;
  break;
  case 20481:
    lo->ldo_debug = *(const int *)invalue;
  rc = 0;
  break;
  case 20497:
    {
      ldaplist * ll;
      ll = (ber_memalloc_x(((sizeof((*ll)))), ((void *)0)));
      if (ll == ((void *)0)) {
        rc = (-10);
        break;
      }
      ll->ll_data = (void *)invalue;
      ll->ll_next = lo->ldo_conn_cbs;
      lo->ldo_conn_cbs = ll;
    }
  rc = 0;
  break;
  case 25344:
    lo->ldo_keepalive_idle = *(const int *)invalue;
  rc = 0;
  break;
  case 25345:
    lo->ldo_keepalive_probes = *(const int *)invalue;
  rc = 0;
  break;
  case 25346:
    lo->ldo_keepalive_interval = *(const int *)invalue;
  rc = 0;
  break;
  case 20501:
    lo->ldo_tcp_user_timeout = *(const unsigned int *)invalue;
  rc = 0;
  break;
  }
  ldap_pvt_thread_mutex_unlock(&lo->ldo_mutex);
  return (rc);
}

c_fn int ldap_set_rebind_proc(LDAP * ld, LDAP_REBIND_PROC * proc, void * params) {
  int rc;
  rc = ldap_set_option(ld, 5144909, (void *)proc);
  if (rc != 0)
    return rc;
  rc = ldap_set_option(ld, 5144910, (void *)params);
  return rc;
}

c_fn int ldap_set_nextref_proc(LDAP * ld, LDAP_NEXTREF_PROC * proc, void * params) {
  int rc;
  rc = ldap_set_option(ld, 5144925, (void *)proc);
  if (rc != 0)
    return rc;
  rc = ldap_set_option(ld, 5144926, (void *)params);
  return rc;
}

c_fn int ldap_set_urllist_proc(LDAP * ld, LDAP_URLLIST_PROC * proc, void * params) {
  int rc;
  rc = ldap_set_option(ld, 5144941, (void *)proc);
  if (rc != 0)
    return rc;
  rc = ldap_set_option(ld, 5144942, (void *)params);
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Options
