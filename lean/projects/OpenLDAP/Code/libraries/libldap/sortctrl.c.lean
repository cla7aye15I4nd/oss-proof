import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Sortctrl

open C99

c_tu_begin sourceTU "libraries/libldap/sortctrl.c"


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

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strcspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strcspn(const char * __s, const char * __reject);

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

c_proto extern int ber_printf(BerElement * ber, const char * fmt, ...);

c_proto extern void ber_free(BerElement * ber, int freebuf);

c_proto extern BerElement * ber_init(struct berval * bv);

c_proto extern int ber_flatten2(BerElement * ber, struct berval * bv, int alloc);

c_proto extern void * ber_memcalloc(ber_len_t n, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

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

c_proto extern int ldap_control_create(const char * requestOID, int iscritical, struct berval * value, int dupval, LDAPControl * * ctrlp);

c_struct ldapsortkey {
  char * attributeType;
  char * orderingRule;
  int reverseOrder;
};

c_typedef struct ldapsortkey LDAPSortKey;

c_proto extern int ldap_create_sort_keylist(LDAPSortKey * * * sortKeyList, char * keyString);

c_proto extern void ldap_free_sort_keylist(LDAPSortKey * * sortkeylist);

c_proto extern int ldap_create_sort_control_value(LDAP * ld, LDAPSortKey * * keyList, struct berval * value);

c_proto extern int ldap_create_sort_control(LDAP * ld, LDAPSortKey * * keyList, int iscritical, LDAPControl * * ctrlp);

c_proto extern int ldap_parse_sortresponse_control(LDAP * ld, LDAPControl * ctrl, ber_int_t * result, char * * attribute);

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

c_proto extern BerElement * ldap_alloc_ber_with_options(LDAP * ld);

c_fn static int countKeys(char * keyString) {
  char * p = keyString;
  int count = 0;
  for (; ; ) {
    while (((*p) == ' ' || (*p) == '\x09' || (*p) == '\x0a'))
      p++;
    if (*p == '\x00')
      return count;
    count++;
    while (!((*p) == ' ' || (*p) == '\x09' || (*p) == '\x0a'))
      if (*p++ == '\x00')
        return count;
  }
}

c_fn static int readNextKey(char * * pNextKey, LDAPSortKey * * key) {
  char * p = *pNextKey;
  int rev = 0;
  char * attrStart;
  int attrLen;
  char * oidStart = ((void *)0);
  int oidLen = 0;
  while (((*p) == ' ' || (*p) == '\x09' || (*p) == '\x0a'))
    p++;
  if (*p == '-') {
    rev = 1;
    p++;
  }
  attrStart = p;
  attrLen = strcspn(p, " \x09:");
  p += attrLen;
  if (attrLen == 0)
    return (-9);
  if (*p == ':') {
    oidStart = ++p;
    oidLen = strcspn(p, " \x09");
    p += oidLen;
  }
  *pNextKey = p;
  *key = (ber_memalloc_x(((sizeof(LDAPSortKey))), ((void *)0)));
  if (*key == ((void *)0))
    return (-10);
  (*key)->attributeType = (ber_memalloc_x((attrLen + 1), ((void *)0)));
  if ((*key)->attributeType == ((void *)0)) {
    (ber_memfree_x((*key), ((void *)0)));
    return (-10);
  }
  strncpy((*key)->attributeType, attrStart, attrLen);
  (*key)->attributeType[attrLen] = 0;
  if (oidLen) {
    (*key)->orderingRule = (ber_memalloc_x((oidLen + 1), ((void *)0)));
    if ((*key)->orderingRule == ((void *)0)) {
      (ber_memfree_x(((*key)->attributeType), ((void *)0)));
      (ber_memfree_x((*key), ((void *)0)));
      return (-10);
    }
    strncpy((*key)->orderingRule, oidStart, oidLen);
    (*key)->orderingRule[oidLen] = 0;
  } else {
    (*key)->orderingRule = ((void *)0);
  }
  (*key)->reverseOrder = rev;
  return 0;
}

c_fn int ldap_create_sort_keylist(LDAPSortKey * * * sortKeyList, char * keyString) {
  int numKeys;
  int rc;
  int i;
  char * nextKey;
  LDAPSortKey * * keyList = ((void *)0);
  ((void)(sizeof(((sortKeyList != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sortKeyList != ((void *)0)) { } else __assert_fail("sortKeyList != NULL", "sortctrl.c", 191, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((keyString != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (keyString != ((void *)0)) { } else __assert_fail("keyString != NULL", "sortctrl.c", 192, __PRETTY_FUNCTION__); }));
  *sortKeyList = ((void *)0);
  if ((numKeys = countKeys(keyString)) == 0) {
    return (-9);
  }
  keyList = (LDAPSortKey * *)ber_memcalloc((numKeys + 1), ((sizeof(LDAPSortKey *))));
  if (keyList == ((void *)0))
    return (-10);
  nextKey = keyString;
  for (i = 0; i < numKeys; i++) {
    rc = readNextKey(&nextKey, &keyList[i]);
    if (rc != 0) {
      ldap_free_sort_keylist(keyList);
      return rc;
    }
  }
  *sortKeyList = keyList;
  return 0;
}

c_fn void ldap_free_sort_keylist(LDAPSortKey * * keyList) {
  int i;
  LDAPSortKey * nextKeyp;
  if (keyList == ((void *)0))
    return;
  i = 0;
  while (0 != (nextKeyp = keyList[i++])) {
    if (nextKeyp->attributeType) {
      ber_memfree((nextKeyp->attributeType));
    }
    if (nextKeyp->orderingRule != ((void *)0)) {
      ber_memfree((nextKeyp->orderingRule));
    }
    ber_memfree((nextKeyp));
  }
  ber_memfree((keyList));
}

c_fn int ldap_create_sort_control_value(LDAP * ld, LDAPSortKey * * keyList, struct berval * value) {
  int i;
  BerElement * ber = ((void *)0);
  ber_tag_t tag;
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "sortctrl.c", 296, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "sortctrl.c", 297, __PRETTY_FUNCTION__); }));
  if (ld == ((void *)0))
    return (-9);
  if (keyList == ((void *)0) || value == ((void *)0)) {
    ld->ld_errno = (-9);
    return (-9);
  }
  value->bv_val = ((void *)0);
  value->bv_len = 0;
  ld->ld_errno = 0;
  ber = ldap_alloc_ber_with_options(ld);
  if (ber == ((void *)0)) {
    ld->ld_errno = (-10);
    return ld->ld_errno;
  }
  tag = ber_printf(ber, "{");
  if (tag == ((ber_tag_t)-1)) {
    goto error_return;
  }
  for (i = 0; keyList[i] != ((void *)0); i++) {
    tag = ber_printf(ber, "{s", keyList[i]->attributeType);
    if (tag == ((ber_tag_t)-1)) {
      goto error_return;
    }
    if (keyList[i]->orderingRule != ((void *)0)) {
      tag = ber_printf(ber, "ts", 128L, keyList[i]->orderingRule);
      if (tag == ((ber_tag_t)-1)) {
        goto error_return;
      }
    }
    if (keyList[i]->reverseOrder) {
      tag = ber_printf(ber, "tb", 129L, keyList[i]->reverseOrder);
      if (tag == ((ber_tag_t)-1)) {
        goto error_return;
      }
    }
    tag = ber_printf(ber, "N}");
    if (tag == ((ber_tag_t)-1)) {
      goto error_return;
    }
  }
  tag = ber_printf(ber, "N}");
  if (tag == ((ber_tag_t)-1)) {
    goto error_return;
  }
  if (ber_flatten2(ber, value, 1) == -1) {
    ld->ld_errno = (-10);
  }
  if (0) {
    error_return:
    ;
    ld->ld_errno = (-3);
  }
  if (ber != ((void *)0)) {
    ber_free(ber, 1);
  }
  return ld->ld_errno;
}

c_fn int ldap_create_sort_control(LDAP * ld, LDAPSortKey * * keyList, int isCritical, LDAPControl * * ctrlp) {
  struct berval value;
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "sortctrl.c", 413, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "sortctrl.c", 414, __PRETTY_FUNCTION__); }));
  if (ld == ((void *)0)) {
    return (-9);
  }
  if (ctrlp == ((void *)0)) {
    ld->ld_errno = (-9);
    return ld->ld_errno;
  }
  ld->ld_errno = ldap_create_sort_control_value(ld, keyList, &value);
  if (ld->ld_errno == 0) {
    ld->ld_errno = ldap_control_create("1.2.840.113556.1.4.473", isCritical, &value, 0, ctrlp);
    if (ld->ld_errno != 0) {
      (ber_memfree_x((value.bv_val), ((void *)0)));
    }
  }
  return ld->ld_errno;
}

c_fn int ldap_parse_sortresponse_control(LDAP * ld, LDAPControl * ctrl, ber_int_t * returnCode, char * * attribute) {
  BerElement * ber;
  ber_tag_t tag;
  ber_tag_t berTag;
  ber_len_t berLen;
  ((void)(sizeof(((ld != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ld != ((void *)0)) { } else __assert_fail("ld != NULL", "sortctrl.c", 496, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((((ld)->ldc->ldc_options.ldo_valid == 2)) ? 1 : 0))), __c_stmt_expr({ if ((ld)->ldc->ldc_options.ldo_valid == 2) { } else __assert_fail("LDAP_VALID( ld )", "sortctrl.c", 497, __PRETTY_FUNCTION__); }));
  if (ld == ((void *)0)) {
    return (-9);
  }
  if (ctrl == ((void *)0)) {
    ld->ld_errno = (-9);
    return (ld->ld_errno);
  }
  if (attribute) {
    *attribute = ((void *)0);
  }
  if (strcmp("1.2.840.113556.1.4.474", ctrl->ldctl_oid) != 0) {
    ld->ld_errno = (-13);
    return (ld->ld_errno);
  }
  if (ctrl->ldctl_value.bv_val == ((void *)0)) {
    ld->ld_errno = (-4);
    return (ld->ld_errno);
  }
  ber = ber_init(&ctrl->ldctl_value);
  if (ber == ((void *)0)) {
    ld->ld_errno = (-10);
    return (ld->ld_errno);
  }
  tag = ber_scanf(ber, "{e", returnCode);
  if (tag == ((ber_tag_t)-1)) {
    ber_free(ber, 1);
    ld->ld_errno = (-4);
    return (ld->ld_errno);
  }
  if (attribute && (128L == ber_peek_tag(ber, &berLen))) {
    tag = ber_scanf(ber, "ta", &berTag, attribute);
    if (tag == ((ber_tag_t)-1)) {
      ber_free(ber, 1);
      ld->ld_errno = (-4);
      return (ld->ld_errno);
    }
  }
  ber_free(ber, 1);
  ld->ld_errno = 0;
  return (ld->ld_errno);
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Sortctrl
