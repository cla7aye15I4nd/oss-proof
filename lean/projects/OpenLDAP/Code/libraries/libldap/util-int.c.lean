import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.UtilInt

open C99

c_tu_begin sourceTU "libraries/libldap/util-int.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef int __clockid_t;

c_typedef long __syscall_slong_t;

c_typedef unsigned int __socklen_t;

c_typedef __clockid_t clockid_t;

c_typedef __time_t time_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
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

c_typedef __socklen_t socklen_t;

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_pp "struct __attribute__((may_alias)) sockaddr_storage;"
c_struct sockaddr_storage {
  sa_family_t ss_family;
  char __ss_padding[118];
  unsigned long __ss_align;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strcpy(char *restrict, const char *restrict) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strcpy(char * __dest, const char * __src);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "extern const char * inet_ntop(int, const void *restrict, char *restrict, socklen_t) __attribute__((nothrow));"
c_proto extern const char * inet_ntop(int __af, const void * __cp, char * __buf, socklen_t __len);

c_struct hostent {
  char * h_name;
  char * * h_aliases;
  int h_addrtype;
  int h_length;
  char * * h_addr_list;
};

c_proto extern int gethostbyaddr_r(const void * __addr, __socklen_t __len, int __type, struct hostent * __result_buf, char * __buf, size_t __buflen, struct hostent * * __result, int * __h_errnop);

c_proto extern int gethostbyname_r(const char * __name, struct hostent * __result_buf, char * __buf, size_t __buflen, struct hostent * * __result, int * __h_errnop);

c_struct addrinfo {
  int ai_flags;
  int ai_family;
  int ai_socktype;
  int ai_protocol;
  socklen_t ai_addrlen;
  struct sockaddr * ai_addr;
  char * ai_canonname;
  struct addrinfo * ai_next;
};

c_proto extern int getaddrinfo(const char * __name, const char * __service, const struct addrinfo * __req, struct addrinfo * * __pai);

c_pp "extern void freeaddrinfo(struct addrinfo *) __attribute__((nothrow));"
c_proto extern void freeaddrinfo(struct addrinfo * __ai);

c_pp "extern const char * gai_strerror(int) __attribute__((nothrow));"
c_proto extern const char * gai_strerror(int __ecode);

c_proto extern int getnameinfo(const struct sockaddr * __sa, socklen_t __salen, char * __host, socklen_t __hostlen, char * __serv, socklen_t __servlen, int __flags);

c_pp "extern int sprintf(char *restrict, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int sprintf(char * __s, const char * __format, ...);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_union Sockaddr {
  struct sockaddr sa_addr;
  struct sockaddr_in sa_in_addr;
  struct sockaddr_storage sa_storage;
  struct sockaddr_in6 sa_in6_addr;
  struct sockaddr_un sa_un_addr;
};

c_typedef union Sockaddr Sockaddr;

c_struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long tm_gmtoff;
  const char * tm_zone;
};

c_pp "extern struct tm * gmtime_r(const time_t *restrict, struct tm *restrict) __attribute__((nothrow));"
c_proto extern struct tm * gmtime_r(const time_t * __timer, struct tm * __tp);

c_pp "extern char * ctime_r(const time_t *restrict, char *restrict) __attribute__((nothrow));"
c_proto extern char * ctime_r(const time_t * __timer, char * __buf);

c_pp "extern int clock_gettime(clockid_t, struct timespec *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int clock_gettime(clockid_t __clock_id, struct timespec * __tp);

c_pp "extern int gethostname(char *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gethostname(char * __name, size_t __len);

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

c_proto extern void * ber_memrealloc_x(void * p, ber_len_t s, void * ctx);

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

c_struct lutil_tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_nsec;
  int tm_usub;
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

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

c_proto extern char * ldap_pvt_ctime(const time_t * tp, char * buf);

c_proto extern void ldap_pvt_gettime(struct lutil_tm * arg0);

c_proto extern size_t ldap_pvt_csnstr(char * buf, size_t len, unsigned int replica, unsigned int mod);

c_proto extern char * ldap_pvt_get_fqdn(char * arg0);

c_proto extern int ldap_pvt_gethostbyname_a(const char * name, struct hostent * resbuf, char * * buf, struct hostent * * result, int * herrno_ptr);

c_proto extern int ldap_pvt_gethostbyaddr_a(const char * addr, int len, int type, struct hostent * resbuf, char * * buf, struct hostent * * result, int * herrno_ptr);

c_proto extern int ldap_pvt_get_hname(const struct sockaddr * sa, int salen, char * name, int namelen, char * * herr);

c_proto extern void ldap_pvt_sockaddrstr(union Sockaddr * sa, struct berval * arg1);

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

c_global extern ldap_pvt_thread_mutex_t ldap_int_resolv_mutex;

c_global extern ldap_pvt_thread_mutex_t ldap_int_hostname_mutex;

c_global extern struct ldapoptions ldap_int_global_options;

c_proto extern void ldap_int_utils_init(void);

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_global ldap_pvt_thread_mutex_t ldap_int_resolv_mutex;

c_global ldap_pvt_thread_mutex_t ldap_int_hostname_mutex;

c_global static ldap_pvt_thread_mutex_t ldap_int_gettime_mutex;

c_fn char * ldap_pvt_ctime(const time_t * tp, char * buf) {
  return ctime_r(tp, buf);
}

c_global static int _ldap_pvt_gt_subs;

c_global static struct timespec _ldap_pvt_gt_prevTv;

c_fn void ldap_pvt_gettime(struct lutil_tm * ltm) {
  struct tm tm;
  time_t t;
  struct timespec tv;
  clock_gettime(0, &tv);
  t = tv.tv_sec;
  ldap_pvt_thread_mutex_lock(&ldap_int_gettime_mutex);
  if (tv.tv_sec < _ldap_pvt_gt_prevTv.tv_sec || (tv.tv_sec == _ldap_pvt_gt_prevTv.tv_sec && tv.tv_nsec / 1000 <= _ldap_pvt_gt_prevTv.tv_nsec / 1000)) {
    _ldap_pvt_gt_subs++;
  } else {
    _ldap_pvt_gt_subs = 0;
    _ldap_pvt_gt_prevTv = tv;
  }
  ldap_pvt_thread_mutex_unlock(&ldap_int_gettime_mutex);
  ltm->tm_usub = _ldap_pvt_gt_subs;
  gmtime_r((&t), (&tm));
  ltm->tm_sec = tm.tm_sec;
  ltm->tm_min = tm.tm_min;
  ltm->tm_hour = tm.tm_hour;
  ltm->tm_mday = tm.tm_mday;
  ltm->tm_mon = tm.tm_mon;
  ltm->tm_year = tm.tm_year;
  ltm->tm_nsec = tv.tv_nsec;
}

c_fn size_t ldap_pvt_csnstr(char * buf, size_t len, unsigned int replica, unsigned int mod) {
  struct lutil_tm tm;
  int n;
  ldap_pvt_gettime(&tm);
  n = snprintf(buf, len, "%4d%02d%02d%02d%02d%02d.%06dZ#%06x#%03x#%06x", tm.tm_year + 1900, tm.tm_mon + 1, tm.tm_mday, tm.tm_hour, tm.tm_min, tm.tm_sec, tm.tm_nsec / 1000, tm.tm_usub, replica, mod);
  if (n < 0)
    return 0;
  return ((size_t)n < len) ? n : 0;
}

c_proto static char * safe_realloc(char * * buf, int len);

c_fn int ldap_pvt_gethostbyname_a(const char * name, struct hostent * resbuf, char * * buf, struct hostent * * result, int * herrno_ptr) {
  int r = -1;
  int buflen = (1024 - 32);
  *buf = ((void *)0);
  for (; buflen < (32 * 1024 - 32); ) {
    if (safe_realloc(buf, buflen) == ((void *)0))
      return r;
    while ((r = gethostbyname_r(name, resbuf, *buf, buflen, result, herrno_ptr)) == 34) {
      buflen *= 2;
      if (safe_realloc(buf, buflen) == ((void *)0))
        return -1;
    }
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_pvt_gethostbyname_a: host=%s, r=%d\x0a", name, r);
    } while (0);
    if ((r < 0) && (*herrno_ptr == -1) && ((*__errno_location()) == 34)) {
      buflen *= 2;
      continue;
    }
    return r;
  }
  return -1;
}

c_fn int ldap_pvt_get_hname(const struct sockaddr * sa, int len, char * name, int namelen, char * * err) {
  int rc;
  ldap_pvt_thread_mutex_lock(&ldap_int_resolv_mutex);
  rc = getnameinfo(sa, len, name, namelen, ((void *)0), 0, 0);
  ldap_pvt_thread_mutex_unlock(&ldap_int_resolv_mutex);
  if (rc)
    *err = (char *)(gai_strerror((rc)));
  return rc;
}

c_fn int ldap_pvt_gethostbyaddr_a(const char * addr, int len, int type, struct hostent * resbuf, char * * buf, struct hostent * * result, int * herrno_ptr) {
  int r = -1;
  int buflen = (1024 - 32);
  *buf = ((void *)0);
  for (; buflen < (32 * 1024 - 32); ) {
    if (safe_realloc(buf, buflen) == ((void *)0))
      return r;
    r = gethostbyaddr_r(addr, len, type, resbuf, *buf, buflen, result, herrno_ptr);
    if ((r < 0) && (*herrno_ptr == -1) && ((*__errno_location()) == 34)) {
      buflen *= 2;
      continue;
    }
    return r;
  }
  return -1;
}

c_fn void ldap_int_utils_init(void) {
  static int done = 0;
  if (done)
    return;
  done = 1;
  ldap_pvt_thread_mutex_init(&ldap_int_resolv_mutex);
  ldap_pvt_thread_mutex_init(&ldap_int_hostname_mutex);
  ldap_pvt_thread_mutex_init(&ldap_int_gettime_mutex);
}

c_fn static char * safe_realloc(char * * buf, int len) {
  char * tmpbuf;
  tmpbuf = (ber_memrealloc_x((*buf), (len), ((void *)0)));
  if (tmpbuf) {
    *buf = tmpbuf;
  }
  return tmpbuf;
}

c_fn char * ldap_pvt_get_fqdn(char * name) {
  struct addrinfo hints;
  struct addrinfo * res;
  int rc;
  char * fqdn;
  char hostbuf[65];
  if (name == ((void *)0)) {
    if (gethostname(hostbuf, 64) == 0) {
      hostbuf[64] = '\x00';
      name = hostbuf;
    } else {
      name = "localhost";
    }
  }
  memset(&hints, 0, (sizeof((hints))));
  hints.ai_family = 0;
  hints.ai_flags = 2;
  ldap_pvt_thread_mutex_lock(&ldap_int_resolv_mutex);
  rc = getaddrinfo(name, ((void *)0), &hints, &res);
  ldap_pvt_thread_mutex_unlock(&ldap_int_resolv_mutex);
  if (rc == 0 && res->ai_canonname) {
    fqdn = (ber_strdup_x((res->ai_canonname), ((void *)0)));
  } else {
    fqdn = (ber_strdup_x((name), ((void *)0)));
  }
  if (rc == 0)
    freeaddrinfo(res);
  return fqdn;
}

c_fn void ldap_pvt_sockaddrstr(Sockaddr * sa, struct berval * addrbuf) {
  char * addr;
  switch (sa->sa_addr.sa_family) {
  case 1:
    addrbuf->bv_len = snprintf(addrbuf->bv_val, addrbuf->bv_len, "PATH=%s", sa->sa_un_addr.sun_path);
  break;
  case 10:
    strcpy(addrbuf->bv_val, "IP=");
  if ((__c_stmt_expr({ const struct in6_addr * __a = (const struct in6_addr *)(&sa->sa_in6_addr.sin6_addr); __a->__in6_u.__u6_addr32[0] == 0 && __a->__in6_u.__u6_addr32[1] == 0 && __a->__in6_u.__u6_addr32[2] == __bswap_32(65535); }))) {
    addr = (char *)inet_ntop(2, ((struct in_addr *)&sa->sa_in6_addr.sin6_addr.__in6_u.__u6_addr8[12]), addrbuf->bv_val + 3, addrbuf->bv_len - 3);
    if (!addr)
      addr = "unknown";
    if (addr != addrbuf->bv_val + 3) {
      addrbuf->bv_len = sprintf(addrbuf->bv_val + 3, "%s:%d", addr, (unsigned int)__bswap_16(sa->sa_in6_addr.sin6_port)) + 3;
    } else {
      int len = strlen(addr);
      addrbuf->bv_len = sprintf(addr + len, ":%d", (unsigned int)__bswap_16(sa->sa_in6_addr.sin6_port)) + len + 3;
    }
  } else {
    addr = (char *)inet_ntop(10, &sa->sa_in6_addr.sin6_addr, addrbuf->bv_val + 4, addrbuf->bv_len - 4);
    if (!addr)
      addr = "unknown";
    if (addr != addrbuf->bv_val + 4) {
      addrbuf->bv_len = sprintf(addrbuf->bv_val + 3, "[%s]:%d", addr, (unsigned int)__bswap_16(sa->sa_in6_addr.sin6_port)) + 3;
    } else {
      int len = strlen(addr);
      addrbuf->bv_val[3] = '[';
      addrbuf->bv_len = sprintf(addr + len, "]:%d", (unsigned int)__bswap_16(sa->sa_in6_addr.sin6_port)) + len + 4;
    }
  }
  break;
  case 2:
    strcpy(addrbuf->bv_val, "IP=");
  addr = (char *)inet_ntop(2, &sa->sa_in_addr.sin_addr, addrbuf->bv_val + 3, addrbuf->bv_len - 3);
  if (!addr)
    addr = "unknown";
  if (addr != addrbuf->bv_val + 3) {
    addrbuf->bv_len = sprintf(addrbuf->bv_val + 3, "%s:%d", addr, (unsigned int)__bswap_16(sa->sa_in_addr.sin_port)) + 3;
  } else {
    int len = strlen(addr);
    addrbuf->bv_len = sprintf(addr + len, ":%d", (unsigned int)__bswap_16(sa->sa_in_addr.sin_port)) + len + 3;
  }
  break;
  default:
    addrbuf->bv_val[0] = '\x00';
  }
}

c_tu_end sourceTU

end OpenLDAP.Libldap.UtilInt
