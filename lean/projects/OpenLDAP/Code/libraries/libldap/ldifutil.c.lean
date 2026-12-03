import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.Ldifutil

open C99

c_tu_begin sourceTU "libraries/libldap/ldifutil.c"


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

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern int strcasecmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcasecmp(const char * __s1, const char * __s2);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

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

c_proto extern void * ber_memalloc(ber_len_t s);

c_proto extern void * ber_memrealloc(void * p, ber_len_t s);

c_proto extern void ber_memfree(void * p);

c_proto extern struct berval * ber_dupbv(struct berval * dst, struct berval * src);

c_proto extern char * ber_strdup(const char * arg0);

c_proto extern int ber_pvt_log_printf(int errlvl, int loglvl, const char * fmt, ...);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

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

c_fwd union mod_vals_u;

c_union mod_vals_u {
  char * * modv_strvals;
  struct berval * * modv_bvals;
};

c_struct ldapmod {
  int mod_op;
  char * mod_type;
  union mod_vals_u mod_vals;
};

c_typedef struct ldapmod LDAPMod;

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

c_proto extern char * ldap_err2string(int err);

c_fwd struct ldif_op_cmp_s;

c_fwd struct ldif_op_ext_s;

c_fwd struct ldif_op_rename_s;

c_fwd union ldif_ops_u;

c_struct ldif_op_rename_s {
  struct berval lr_newrdn;
  struct berval lr_newsuperior;
  int lr_deleteoldrdn;
};

c_struct ldif_op_ext_s {
  struct berval lr_extop_oid;
  struct berval lr_extop_data;
};

c_struct ldif_op_cmp_s {
  struct berval lr_cmp_attr;
  struct berval lr_cmp_bvalue;
};

c_union ldif_ops_u {
  LDAPMod * * lr_mods;
  struct ldif_op_rename_s ldif_op_rename;
  struct ldif_op_ext_s ldif_op_ext;
  struct ldif_op_cmp_s ldif_op_cmp;
};

c_struct ldifrecord {
  ber_tag_t lr_op;
  struct berval lr_dn;
  LDAPControl * * lr_ctrls;
  union ldif_ops_u ldif_ops;
  void * lr_ctx;
  int lr_lines;
  LDAPMod * lr_lm;
  unsigned char * lr_mops;
  char * lr_freeval;
  struct berval * lr_vals;
  struct berval * lr_btype;
};

c_typedef struct ldifrecord LDIFRecord;

c_proto extern void ldap_ldif_record_done(LDIFRecord * lr);

c_proto extern int ldap_parse_ldif_record(struct berval * rbuf, unsigned long linenum, LDIFRecord * lr, const char * errstr, unsigned int flags);

c_fwd struct ldap;

c_fwd struct ldapmsg;

c_proto extern int ldap_parse_ldif_record_x(struct berval * rbuf, unsigned long linenum, struct ldifrecord * lr, const char * errstr, unsigned int flags, void * ctx);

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

c_global extern int ldif_debug;

c_proto extern int ldif_parse_line2(char * line, struct berval * type, struct berval * value, int * freeval);

c_proto extern char * ldif_getline(char * * next);

c_proto extern int ldif_countlines(const char * line);

c_global static struct berval BV_VERSION = { ((sizeof(("version"))) - 1), (char *)("version") };

c_global static struct berval BV_DN = { ((sizeof(("dn"))) - 1), (char *)("dn") };

c_global static struct berval BV_CONTROL = { ((sizeof(("control"))) - 1), (char *)("control") };

c_global static struct berval BV_CHANGETYPE = { ((sizeof(("changetype"))) - 1), (char *)("changetype") };

c_global static struct berval BV_ADDCT = { ((sizeof(("add"))) - 1), (char *)("add") };

c_global static struct berval BV_MODIFYCT = { ((sizeof(("modify"))) - 1), (char *)("modify") };

c_global static struct berval BV_DELETECT = { ((sizeof(("delete"))) - 1), (char *)("delete") };

c_global static struct berval BV_MODRDNCT = { ((sizeof(("modrdn"))) - 1), (char *)("modrdn") };

c_global static struct berval BV_MODDNCT = { ((sizeof(("moddn"))) - 1), (char *)("moddn") };

c_global static struct berval BV_RENAMECT = { ((sizeof(("rename"))) - 1), (char *)("rename") };

c_global static struct berval BV_MODOPADD = { ((sizeof(("add"))) - 1), (char *)("add") };

c_global static struct berval BV_MODOPREPLACE = { ((sizeof(("replace"))) - 1), (char *)("replace") };

c_global static struct berval BV_MODOPDELETE = { ((sizeof(("delete"))) - 1), (char *)("delete") };

c_global static struct berval BV_MODOPINCREMENT = { ((sizeof(("increment"))) - 1), (char *)("increment") };

c_global static struct berval BV_NEWRDN = { ((sizeof(("newrdn"))) - 1), (char *)("newrdn") };

c_global static struct berval BV_DELETEOLDRDN = { ((sizeof(("deleteoldrdn"))) - 1), (char *)("deleteoldrdn") };

c_global static struct berval BV_NEWSUP = { ((sizeof(("newsuperior"))) - 1), (char *)("newsuperior") };

c_proto static int parse_ldif_control(struct berval * bval, LDAPControl * * * ppctrls);

c_fn void ldap_ldif_record_done(LDIFRecord * lr) {
  int i;
  if (lr->lr_ctrls != ((void *)0)) {
    ldap_controls_free(lr->lr_ctrls);
  }
  if (lr->lr_lm != ((void *)0)) {
    ber_memfree_x(lr->lr_lm, lr->lr_ctx);
  }
  if (lr->lr_mops != ((void *)0)) {
    ber_memfree_x(lr->lr_mops, lr->lr_ctx);
  }
  for (i = lr->lr_lines - 1; i >= 0; i.-)
    if (lr->lr_freeval[i])
      ber_memfree_x(lr->lr_vals[i].bv_val, lr->lr_ctx);
  ber_memfree_x(lr->lr_btype, lr->lr_ctx);
  memset(lr, 0, (sizeof(LDIFRecord)));
}

c_fn int ldap_parse_ldif_record_x(struct berval * rbuf, unsigned long linenum, LDIFRecord * lr, const char * errstr, unsigned int flags, void * ctx) {
  char * line;
  char * dn;
  int rc;
  int modop;
  int expect_modop;
  int expect_sep;
  int ldapadd;
  int new_entry;
  int delete_entry;
  int got_all;
  int no_dn;
  LDAPMod * * pmods;
  int version;
  LDAPControl * * pctrls;
  int i;
  int j;
  int k;
  int idn;
  int nmods;
  struct berval * * bvl;
  struct berval bv;
  ((void)(sizeof(((lr != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (lr != ((void *)0)) { } else __assert_fail("lr != NULL", "ldifutil.c", 119, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rbuf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (rbuf != ((void *)0)) { } else __assert_fail("rbuf != NULL", "ldifutil.c", 120, __PRETTY_FUNCTION__); }));
  memset(lr, 0, (sizeof(LDIFRecord)));
  lr->lr_ctx = ctx;
  ldapadd = flags & 1;
  no_dn = flags & 16;
  expect_modop = flags & 8;
  new_entry = ldapadd;
  rc = got_all = delete_entry = modop = 0;
  expect_sep = 0;
  version = 0;
  pmods = ((void *)0);
  pctrls = ((void *)0);
  dn = ((void *)0);
  lr->lr_lines = ldif_countlines(rbuf->bv_val) + 1;
  lr->lr_btype = ber_memcalloc_x(1, (lr->lr_lines + 1) * 2 * (sizeof(struct berval)) + lr->lr_lines, ctx);
  if (!lr->lr_btype)
    return (-10);
  lr->lr_vals = lr->lr_btype + lr->lr_lines + 1;
  lr->lr_freeval = (char *)(lr->lr_vals + lr->lr_lines + 1);
  i = -1;
  while (rc == 0 && (line = ldif_getline(&rbuf->bv_val)) != ((void *)0)) {
    int freev;
    if (*line == '\x0a' || *line == '\x00') {
      break;
    }
    ++i;
    if (line[0] == '-' && !line[1]) {
      do {
        (lr->lr_btype + i)->bv_len = 0;
        (lr->lr_btype + i)->bv_val = ((void *)0);
      } while (0);
      lr->lr_freeval[i] = 0;
      continue;
    }
    if ((rc = ldif_parse_line2(line, lr->lr_btype + i, lr->lr_vals + i, &freev)) < 0) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "%s: invalid format (line %lu) entry: \"%s\"\x0a", errstr, linenum + i, dn == ((void *)0) ? "" : dn);
      } while (0);
      rc = (-9);
      goto leave;
    }
    lr->lr_freeval[i] = freev;
    if (dn == ((void *)0) && !no_dn) {
      if (linenum + i == 1 && ((lr->lr_btype + i)->bv_len == (&BV_VERSION)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_VERSION)->bv_val))) {
        static const struct berval version1 = { 1, "1" };
        if (lr->lr_vals[i].bv_len != version1.bv_len || strncmp(lr->lr_vals[i].bv_val, version1.bv_val, version1.bv_len) != 0) {
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
              ldap_log_printf(((void *)0), ((-1)), "%s: invalid version %s, line %lu (ignored)\x0a", errstr, lr->lr_vals[i].bv_val, linenum);
          } while (0);
        }
        version++;
      } else
        if (((lr->lr_btype + i)->bv_len == (&BV_DN)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_DN)->bv_val))) {
          lr->lr_dn = lr->lr_vals[i];
          dn = lr->lr_dn.bv_val;
          idn = i;
        }
    }
  }
  if (!dn && !no_dn) {
    rc = 0;
    goto leave;
  }
  lr->lr_lines = i + 1;
  if (lr->lr_lines == 0) {
    rc = 0;
    goto leave;
  }
  if (version && lr->lr_lines == 1) {
    rc = 0;
    goto leave;
  }
  if (no_dn) {
    i = 0;
  } else {
    if (!dn)
      dn = "(no DN)";
    i = idn + 1;
    if (((lr->lr_btype + i)->bv_len == (&BV_CONTROL)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_CONTROL)->bv_val))) {
      if (!(flags & 4)) {
        rc = parse_ldif_control(lr->lr_vals + i, &pctrls);
        lr->lr_ctrls = pctrls;
        if (rc != 0) {
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
              ldap_log_printf(((void *)0), ((-1)), "%s: Error processing %s line, line %lu: %s\x0a", errstr, BV_CONTROL.bv_val, linenum + i, ldap_err2string(rc));
          } while (0);
        }
      }
      i++;
      if (i >= lr->lr_lines) {
        short_input:
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "%s: Expecting more input after %s line, line %lu\x0a", errstr, lr->lr_btype[i - 1].bv_val, linenum + i);
        } while (0);
        rc = (-9);
        goto leave;
      }
    }
  }
  if (((lr->lr_btype + i)->bv_len == (&BV_CHANGETYPE)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_CHANGETYPE)->bv_val))) {
    int icnt;
    for (icnt = lr->lr_vals[i].bv_len; .-icnt > 0; ) {
      if (!((*__ctype_b_loc())[(int)(((unsigned char)lr->lr_vals[i].bv_val[icnt]))] & (unsigned short)_ISspace)) {
        break;
      }
    }
    if (++icnt != lr->lr_vals[i].bv_len) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "%s: illegal trailing space after \"%s: %s\" (line %lu, entry \"%s\")\x0a", errstr, BV_CHANGETYPE.bv_val, lr->lr_vals[i].bv_val, linenum + i, dn);
      } while (0);
      rc = (-9);
      goto leave;
    }
    if (flags & 2) {
      if (!(((lr->lr_vals + i)->bv_len == (&BV_ADDCT)->bv_len && 0 == strcasecmp((lr->lr_vals + i)->bv_val, (&BV_ADDCT)->bv_val)))) {
        ber_pvt_log_printf((-1), ldif_debug, "%s: skipping LDIF record beginning at line %lu: changetype '%.*s' found but entries only was requested\x0a", errstr, linenum, (int)lr->lr_vals[i].bv_len, (const char *)lr->lr_vals[i].bv_val);
        goto leave;
      }
    }
    if (((lr->lr_vals + i)->bv_len == (&BV_MODIFYCT)->bv_len && 0 == strcasecmp((lr->lr_vals + i)->bv_val, (&BV_MODIFYCT)->bv_val))) {
      new_entry = 0;
      expect_modop = 1;
    } else
      if (((lr->lr_vals + i)->bv_len == (&BV_ADDCT)->bv_len && 0 == strcasecmp((lr->lr_vals + i)->bv_val, (&BV_ADDCT)->bv_val))) {
        new_entry = 1;
        modop = (0);
      } else
        if (((lr->lr_vals + i)->bv_len == (&BV_MODRDNCT)->bv_len && 0 == strcasecmp((lr->lr_vals + i)->bv_val, (&BV_MODRDNCT)->bv_val)) || ((lr->lr_vals + i)->bv_len == (&BV_MODDNCT)->bv_len && 0 == strcasecmp((lr->lr_vals + i)->bv_val, (&BV_MODDNCT)->bv_val)) || ((lr->lr_vals + i)->bv_len == (&BV_RENAMECT)->bv_len && 0 == strcasecmp((lr->lr_vals + i)->bv_val, (&BV_RENAMECT)->bv_val))) {
          i++;
          if (i >= lr->lr_lines)
            goto short_input;
          if (!((lr->lr_btype + i)->bv_len == (&BV_NEWRDN)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_NEWRDN)->bv_val))) {
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                ldap_log_printf(((void *)0), ((-1)), "%s: expecting \"%s:\" but saw \"%s:\" (line %lu, entry \"%s\")\x0a", errstr, BV_NEWRDN.bv_val, lr->lr_btype[i].bv_val, linenum + i, dn);
            } while (0);
            rc = (-9);
            goto leave;
          }
          lr->ldif_ops.ldif_op_rename.lr_newrdn = lr->lr_vals[i];
          i++;
          if (i >= lr->lr_lines)
            goto short_input;
          if (!((lr->lr_btype + i)->bv_len == (&BV_DELETEOLDRDN)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_DELETEOLDRDN)->bv_val))) {
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                ldap_log_printf(((void *)0), ((-1)), "%s: expecting \"%s:\" but saw \"%s:\" (line %lu, entry \"%s\")\x0a", errstr, BV_DELETEOLDRDN.bv_val, lr->lr_btype[i].bv_val, linenum + i, dn);
            } while (0);
            rc = (-9);
            goto leave;
          }
          lr->ldif_ops.ldif_op_rename.lr_deleteoldrdn = (lr->lr_vals[i].bv_val[0] == '0') ? 0 : 1;
          i++;
          if (i < lr->lr_lines) {
            if (!((lr->lr_btype + i)->bv_len == (&BV_NEWSUP)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_NEWSUP)->bv_val))) {
              do {
                if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                  ldap_log_printf(((void *)0), ((-1)), "%s: expecting \"%s:\" but saw \"%s:\" (line %lu, entry \"%s\")\x0a", errstr, BV_NEWSUP.bv_val, lr->lr_btype[i].bv_val, linenum + i, dn);
              } while (0);
              rc = (-9);
              goto leave;
            }
            lr->ldif_ops.ldif_op_rename.lr_newsuperior = lr->lr_vals[i];
            i++;
          }
          got_all = 1;
        } else
          if (((lr->lr_vals + i)->bv_len == (&BV_DELETECT)->bv_len && 0 == strcasecmp((lr->lr_vals + i)->bv_val, (&BV_DELETECT)->bv_val))) {
            got_all = delete_entry = 1;
          } else {
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                ldap_log_printf(((void *)0), ((-1)), "%s: unknown %s \"%s\" (line %lu, entry \"%s\")\x0a", errstr, BV_CHANGETYPE.bv_val, lr->lr_vals[i].bv_val, linenum + i, dn);
            } while (0);
            rc = (-9);
            goto leave;
          }
    i++;
  } else
    if (ldapadd) {
      new_entry = 1;
      modop = (0);
    } else {
      if (flags & 2) {
        ber_pvt_log_printf((-1), ldif_debug, "%s: skipping LDIF record beginning at line %lu: no changetype found but entries only was requested and the default setting for missing changetype is modify\x0a", errstr, linenum);
        goto leave;
      }
      expect_modop = 1;
    }
  if (got_all) {
    if (i < lr->lr_lines) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
          ldap_log_printf(((void *)0), ((-1)), "%s: extra lines at end (line %lu, entry \"%s\")\x0a", errstr, linenum + i, dn);
      } while (0);
      rc = (-9);
      goto leave;
    }
    goto doit;
  }
  nmods = lr->lr_lines - i;
  idn = i;
  if (new_entry) {
    int fv;
    for (; i < lr->lr_lines; i++) {
      if ((lr->lr_btype + i)->bv_len == 0) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "%s: missing attributeDescription (line %lu, entry \"%s\")\x0a", errstr, linenum + i, dn);
        } while (0);
        rc = (-9);
        goto leave;
      }
      for (j = i + 1; j < lr->lr_lines; j++) {
        if ((lr->lr_btype + j)->bv_len == 0) {
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
              ldap_log_printf(((void *)0), ((-1)), "%s: missing attributeDescription (line %lu, entry \"%s\")\x0a", errstr, linenum + j, dn);
          } while (0);
          rc = (-9);
          goto leave;
        }
        if (((lr->lr_btype + i)->bv_len == (lr->lr_btype + j)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (lr->lr_btype + j)->bv_val))) {
          nmods.-;
          if (j != i + 1) {
            bv = lr->lr_vals[j];
            fv = lr->lr_freeval[j];
            for (k = j; k > i; k.-) {
              lr->lr_btype[k] = lr->lr_btype[k - 1];
              lr->lr_vals[k] = lr->lr_vals[k - 1];
              lr->lr_freeval[k] = lr->lr_freeval[k - 1];
            }
            k++;
            lr->lr_btype[k] = lr->lr_btype[i];
            lr->lr_vals[k] = bv;
            lr->lr_freeval[k] = fv;
          }
          i++;
        }
      }
    }
    lr->lr_lm = ber_memalloc_x(nmods * (sizeof(LDAPMod)) + (nmods + 1) * (sizeof(LDAPMod *)) + (lr->lr_lines + nmods - idn) * (sizeof(struct berval *)), ctx);
    if (lr->lr_lm == ((void *)0)) {
      rc = (-10);
      goto leave;
    }
    pmods = (LDAPMod * *)(lr->lr_lm + nmods);
    bvl = (struct berval * *)(pmods + nmods + 1);
    j = 0;
    k = -1;
    do {
      (&bv)->bv_len = 0;
      (&bv)->bv_val = ((void *)0);
    } while (0);
    for (i = idn; i < lr->lr_lines; i++) {
      if (((lr->lr_btype + i)->bv_len == (&BV_DN)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_DN)->bv_val))) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "%s: attributeDescription \"%s\": (possible missing newline after line %lu, entry \"%s\"?)\x0a", errstr, lr->lr_btype[i].bv_val, linenum + i - 1, dn);
        } while (0);
      }
      if (!((lr->lr_btype + i)->bv_len == (&bv)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&bv)->bv_val))) {
        bvl[k++] = ((void *)0);
        bv = lr->lr_btype[i];
        lr->lr_lm[j].mod_op = (0) | (128);
        lr->lr_lm[j].mod_type = bv.bv_val;
        lr->lr_lm[j].mod_vals.modv_bvals = bvl + k;
        pmods[j] = lr->lr_lm + j;
        j++;
      }
      bvl[k++] = lr->lr_vals + i;
    }
    bvl[k] = ((void *)0);
    pmods[j] = ((void *)0);
    goto doit;
  }
  lr->lr_mops = ber_memalloc_x(lr->lr_lines + 1, ctx);
  if (lr->lr_mops == ((void *)0)) {
    rc = (-10);
    goto leave;
  }
  lr->lr_mops[lr->lr_lines] = 127;
  if (i > 0)
    lr->lr_mops[i - 1] = 127;
  for (; i < lr->lr_lines; i++) {
    if (expect_modop) {
      int icnt;
      for (icnt = lr->lr_vals[i].bv_len; .-icnt > 0; ) {
        if (!((*__ctype_b_loc())[(int)(((unsigned char)lr->lr_vals[i].bv_val[icnt]))] & (unsigned short)_ISspace))
          break;
      }
      if (++icnt != lr->lr_vals[i].bv_len) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
            ldap_log_printf(((void *)0), ((-1)), "%s: illegal trailing space after \"%s: %s\" (line %lu, entry \"%s\")\x0a", errstr, lr->lr_btype[i].bv_val, lr->lr_vals[i].bv_val, linenum + i, dn);
        } while (0);
        rc = (-9);
        goto leave;
      }
      expect_modop = 0;
      expect_sep = 1;
      if (((lr->lr_btype + i)->bv_len == (&BV_MODOPADD)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_MODOPADD)->bv_val))) {
        modop = (0);
        lr->lr_mops[i] = 127;
        nmods.-;
      } else
        if (((lr->lr_btype + i)->bv_len == (&BV_MODOPREPLACE)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_MODOPREPLACE)->bv_val))) {
          modop = (2);
          lr->lr_mops[i] = modop | (128);
          lr->lr_btype[i] = lr->lr_vals[i];
        } else
          if (((lr->lr_btype + i)->bv_len == (&BV_MODOPDELETE)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_MODOPDELETE)->bv_val))) {
            modop = (1);
            lr->lr_mops[i] = modop | (128);
            lr->lr_btype[i] = lr->lr_vals[i];
          } else
            if (((lr->lr_btype + i)->bv_len == (&BV_MODOPINCREMENT)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&BV_MODOPINCREMENT)->bv_val))) {
              modop = (3);
              lr->lr_mops[i] = 127;
              nmods.-;
            } else {
              do {
                if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
                  ldap_log_printf(((void *)0), ((-1)), "%s: modify operation type is missing at line %lu, entry \"%s\"\x0a", errstr, linenum + i, dn);
              } while (0);
              rc = (-9);
              goto leave;
            }
      bv = lr->lr_vals[i];
    } else
      if (expect_sep && ((lr->lr_btype + i)->bv_len == 0)) {
        lr->lr_mops[i] = 127;
        expect_sep = 0;
        expect_modop = 1;
        nmods.-;
      } else {
        if (!((lr->lr_btype + i)->bv_len == (&bv)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&bv)->bv_val))) {
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & ((-1))))
              ldap_log_printf(((void *)0), ((-1)), "%s: wrong attributeType at line %lu, entry \"%s\"\x0a", errstr, linenum + i, dn);
          } while (0);
          rc = (-9);
          goto leave;
        }
        lr->lr_mops[i] = modop;
        if ((lr->lr_mops[i - 1] & (128)) && ((lr->lr_btype + i)->bv_len == (lr->lr_btype + i - 1)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (lr->lr_btype + i - 1)->bv_val))) {
          lr->lr_mops[i - 1] = 127;
          nmods.-;
        }
      }
  }
  lr->lr_lm = ber_memalloc_x(nmods * (sizeof(LDAPMod)) + (nmods + 1) * (sizeof(LDAPMod *)) + (lr->lr_lines + nmods - idn) * (sizeof(struct berval *)), ctx);
  if (lr->lr_lm == ((void *)0)) {
    rc = (-10);
    goto leave;
  }
  pmods = (LDAPMod * *)(lr->lr_lm + nmods);
  bvl = (struct berval * *)(pmods + nmods + 1);
  j = 0;
  k = -1;
  do {
    (&bv)->bv_len = 0;
    (&bv)->bv_val = ((void *)0);
  } while (0);
  if (idn > 0)
    lr->lr_mops[idn - 1] = 127;
  for (i = idn; i < lr->lr_lines; i++) {
    if (lr->lr_mops[i] == 127)
      continue;
    if (i == idn || lr->lr_mops[i] != lr->lr_mops[i - 1] || !((lr->lr_btype + i)->bv_len == (&bv)->bv_len && 0 == strcasecmp((lr->lr_btype + i)->bv_val, (&bv)->bv_val))) {
      bvl[k++] = ((void *)0);
      bv = lr->lr_btype[i];
      lr->lr_lm[j].mod_op = lr->lr_mops[i] | (128);
      lr->lr_lm[j].mod_type = bv.bv_val;
      if (lr->lr_mops[i] & (128)) {
        lr->lr_lm[j].mod_vals.modv_bvals = ((void *)0);
      } else {
        lr->lr_lm[j].mod_vals.modv_bvals = bvl + k;
      }
      pmods[j] = lr->lr_lm + j;
      j++;
    }
    bvl[k++] = lr->lr_vals + i;
  }
  bvl[k] = ((void *)0);
  pmods[j] = ((void *)0);
  doit:
  lr->lr_ctrls = pctrls;
  if (delete_entry) {
    lr->lr_op = ((ber_tag_t)74U);
  } else
    if (lr->ldif_ops.ldif_op_rename.lr_newrdn.bv_val != ((void *)0)) {
      lr->lr_op = ((ber_tag_t)108U);
    } else {
      lr->ldif_ops.lr_mods = pmods;
      if (new_entry) {
        lr->lr_op = ((ber_tag_t)104U);
      } else {
        lr->lr_op = ((ber_tag_t)102U);
      }
    }
  leave:
  if (rc != 0) {
    ldap_ldif_record_done(lr);
  }
  return (rc);
}

c_fn int ldap_parse_ldif_record(struct berval * rbuf, unsigned long linenum, LDIFRecord * lr, const char * errstr, unsigned int flags) {
  return ldap_parse_ldif_record_x(rbuf, linenum, lr, errstr, flags, ((void *)0));
}

c_fn static int parse_ldif_control(struct berval * bval, LDAPControl * * * ppctrls) {
  char * oid = ((void *)0);
  int criticality = 0;
  int i;
  int rc = 0;
  char * s;
  char * oidStart;
  LDAPControl * newctrl = ((void *)0);
  LDAPControl * * pctrls = ((void *)0);
  struct berval type;
  struct berval bv = { 0L, ((void *)0) };
  int freeval = 0;
  if (ppctrls)
    pctrls = *ppctrls;
  s = bval->bv_val;
  if (*s == 0)
    return ((-9));
  oidStart = s;
  while (((*__ctype_b_loc())[(int)(((unsigned char)*s))] & (unsigned short)_ISdigit) || *s == '.') {
    s++;
  }
  if (s == oidStart) {
    return ((-9));
  }
  if (*s) {
    if (!((*__ctype_b_loc())[(int)(((unsigned char)*s))] & (unsigned short)_ISspace)) {
      return ((-9));
    }
    *s++ = 0;
  }
  oid = ber_strdup(oidStart);
  if (oid == ((void *)0))
    return ((-10));
  while (*s && ((*__ctype_b_loc())[(int)(((unsigned char)*s))] & (unsigned short)_ISspace)) {
    s++;
  }
  if (strncasecmp(s, "true", 4) == 0) {
    criticality = 1;
    s += 4;
  } else
    if (strncasecmp(s, "false", 5) == 0) {
      criticality = 0;
      s += 5;
    }
  while (*s && ((*__ctype_b_loc())[(int)(((unsigned char)*s))] & (unsigned short)_ISspace)) {
    s++;
  }
  if (*s) {
    if (*s != ':') {
      rc = (-9);
      goto cleanup;
    }
    s.-;
    *s = 'a';
    rc = ldif_parse_line2(s, &type, &bv, &freeval);
    if (rc < 0) {
      rc = (-9);
      goto cleanup;
    }
  }
  newctrl = (LDAPControl *)ber_memalloc((sizeof(LDAPControl)));
  if (newctrl == ((void *)0)) {
    rc = (-10);
    goto cleanup;
  }
  newctrl->ldctl_oid = oid;
  oid = ((void *)0);
  newctrl->ldctl_iscritical = criticality;
  if (freeval)
    newctrl->ldctl_value = bv;
  else
    ber_dupbv(&newctrl->ldctl_value, &bv);
  i = 0;
  if (pctrls) {
    while (pctrls[i]) {
      i++;
    }
  }
  pctrls = (LDAPControl * *)ber_memrealloc(pctrls, (i + 2) * ((sizeof(LDAPControl *))));
  if (pctrls == ((void *)0)) {
    rc = (-10);
    goto cleanup;
  }
  pctrls[i] = newctrl;
  newctrl = ((void *)0);
  pctrls[i + 1] = ((void *)0);
  *ppctrls = pctrls;
  cleanup:
  if (newctrl) {
    if (newctrl->ldctl_oid)
      ber_memfree(newctrl->ldctl_oid);
    if (newctrl->ldctl_value.bv_val) {
      ber_memfree(newctrl->ldctl_value.bv_val);
    }
    ber_memfree(newctrl);
  }
  if (oid)
    ber_memfree(oid);
  return (rc);
}

c_tu_end sourceTU

end OpenLDAP.Libldap.Ldifutil
