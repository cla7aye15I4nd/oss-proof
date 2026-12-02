import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Libldap.OsIp

open C99

c_tu_begin sourceTU "libraries/libldap/os-ip.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_typedef __ssize_t ssize_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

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

c_typedef unsigned long nfds_t;

c_struct pollfd {
  int fd;
  short events;
  short revents;
};

c_proto extern int poll(struct pollfd * __fds, nfds_t __nfds, int __timeout);

c_typedef __socklen_t socklen_t;

c_enum __socket_type {
  SOCK_STREAM = 1,
  SOCK_DGRAM = 2,
  SOCK_RAW = 3,
  SOCK_RDM = 4,
  SOCK_SEQPACKET = 5,
  SOCK_DCCP = 6,
  SOCK_PACKET = 10,
  SOCK_CLOEXEC = 524288,
  SOCK_NONBLOCK = 2048
};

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

c_enum { SHUT_RD = 0, SHUT_WR, SHUT_RDWR };

c_pp "extern int socket(int, int, int) __attribute__((nothrow));"
c_proto extern int socket(int __domain, int __type, int __protocol);

c_pp "extern int bind(int, const struct sockaddr *, socklen_t) __attribute__((nothrow));"
c_proto extern int bind(int __fd, const struct sockaddr * __addr, socklen_t __len);

c_proto extern int connect(int __fd, const struct sockaddr * __addr, socklen_t __len);

c_pp "extern int getpeername(int, struct sockaddr *restrict, socklen_t *restrict) __attribute__((nothrow));"
c_proto extern int getpeername(int __fd, struct sockaddr * __addr, socklen_t * __len);

c_pp "extern int setsockopt(int, int, int, const void *, socklen_t) __attribute__((nothrow));"
c_proto extern int setsockopt(int __fd, int __level, int __optname, const void * __optval, socklen_t __optlen);

c_pp "extern int shutdown(int, int) __attribute__((nothrow));"
c_proto extern int shutdown(int __fd, int __how);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strerror_r(int, char *, size_t) __asm__(\"__xpg_strerror_r\") __attribute__((nothrow, nonnull(2)));"
c_proto extern int strerror_r(int __errnum, char * __buf, size_t __buflen);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_enum {
  IPPROTO_IP = 0,
  IPPROTO_ICMP = 1,
  IPPROTO_IGMP = 2,
  IPPROTO_IPIP = 4,
  IPPROTO_TCP = 6,
  IPPROTO_EGP = 8,
  IPPROTO_PUP = 12,
  IPPROTO_UDP = 17,
  IPPROTO_IDP = 22,
  IPPROTO_TP = 29,
  IPPROTO_DCCP = 33,
  IPPROTO_IPV6 = 41,
  IPPROTO_RSVP = 46,
  IPPROTO_GRE = 47,
  IPPROTO_ESP = 50,
  IPPROTO_AH = 51,
  IPPROTO_MTP = 92,
  IPPROTO_BEETPH = 94,
  IPPROTO_ENCAP = 98,
  IPPROTO_PIM = 103,
  IPPROTO_COMP = 108,
  IPPROTO_L2TP = 115,
  IPPROTO_SCTP = 132,
  IPPROTO_UDPLITE = 136,
  IPPROTO_MPLS = 137,
  IPPROTO_ETHERNET = 143,
  IPPROTO_RAW = 255,
  IPPROTO_SMC = 256,
  IPPROTO_MPTCP = 262,
  IPPROTO_MAX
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

c_pp "extern int inet_pton(int, const char *restrict, void *restrict) __attribute__((nothrow));"
c_proto extern int inet_pton(int __af, const char * __cp, void * __buf);

c_pp "extern const char * inet_ntop(int, const void *restrict, char *restrict, socklen_t) __attribute__((nothrow));"
c_proto extern const char * inet_ntop(int __af, const void * __cp, char * __buf, socklen_t __len);

c_pp "extern int inet_aton(const char *, struct in_addr *) __attribute__((nothrow));"
c_proto extern int inet_aton(const char * __cp, struct in_addr * __inp);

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

c_proto extern int close(int __fd);

c_proto extern ssize_t read(int __fd, void * __buf, size_t __nbytes);

c_proto extern int fcntl(int __fd, int __cmd, ...);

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

c_proto extern int ber_pvt_socket_set_nonblock(ber_socket_t sd, int nb);

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void * ber_memcalloc_x(ber_len_t n, ber_len_t s, void * ctx);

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

c_fwd struct ldap_conncb;

c_typedef_fn int ldap_conn_add_f(LDAP *, Sockbuf *, LDAPURLDesc *, struct sockaddr *, struct ldap_conncb *);

c_typedef_fn void ldap_conn_del_f(LDAP *, Sockbuf *, struct ldap_conncb *);

c_struct ldap_conncb {
  ldap_conn_add_f * lc_add;
  ldap_conn_del_f * lc_del;
  void * lc_arg;
};

c_typedef struct ldap_conncb ldap_conncb;

c_typedef_fn int LDAP_REBIND_PROC(LDAP *, const char *, ber_tag_t, ber_int_t, void *);

c_typedef_fn int LDAP_NEXTREF_PROC(LDAP *, char * * *, int *, void *);

c_typedef_fn int LDAP_URLLIST_PROC(LDAP *, LDAPURLDesc * *, LDAPURLDesc * *, void *);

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

c_global extern ldap_pvt_thread_mutex_t ldap_int_resolv_mutex;

c_global extern struct ldapoptions ldap_int_global_options;

c_proto extern int ldap_log_printf(LDAP * ld, int level, const char * fmt, ...);

c_proto extern int ldap_int_timeval_dup(struct timeval * * dest, const struct timeval * tm);

c_proto extern int ldap_connect_to_host(LDAP * ld, Sockbuf * sb, int proto, LDAPURLDesc * srv, int async);

c_proto extern int ldap_int_poll(LDAP * ld, ber_socket_t s, struct timeval * tvp, int wr);

c_proto extern int ldap_int_select(LDAP * ld, struct timeval * timeout);

c_proto extern void * ldap_new_select_info(void);

c_proto extern void ldap_free_select_info(void * sip);

c_proto extern void ldap_mark_select_write(LDAP * ld, Sockbuf * sb);

c_proto extern void ldap_mark_select_read(LDAP * ld, Sockbuf * sb);

c_proto extern void ldap_mark_select_clear(LDAP * ld, Sockbuf * sb);

c_proto extern void ldap_clear_select_write(LDAP * ld, Sockbuf * sb);

c_proto extern int ldap_is_read_ready(LDAP * ld, Sockbuf * sb);

c_proto extern int ldap_is_write_ready(LDAP * ld, Sockbuf * sb);

c_proto extern int ldap_validate_and_fill_sourceip(char * * source_ip_lst, ldapsourceip * temp_source_ip);

c_proto extern int ldap_int_connect_cbs(LDAP * ld, Sockbuf * sb, ber_socket_t * s, LDAPURLDesc * srv, struct sockaddr * addr);

c_global int ldap_int_inet4or6 = 0;

c_fn static void ldap_pvt_set_errno(int err) {
  ((void)((*__errno_location()) = (err)));
}

c_fn int ldap_int_timeval_dup(struct timeval * * dest, const struct timeval * src) {
  struct timeval * new;
  ((void)(sizeof(((dest != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (dest != ((void *)0)) { } else __assert_fail("dest != NULL", "os-ip.c", 64, __PRETTY_FUNCTION__); }));
  if (src == ((void *)0)) {
    *dest = ((void *)0);
    return 0;
  }
  new = (struct timeval *)(ber_memalloc_x(((sizeof(struct timeval))), ((void *)0)));
  if (new == ((void *)0)) {
    *dest = ((void *)0);
    return 1;
  }
  (memmove((((char *)new)), (((const char *)src)), (((sizeof(struct timeval))))));
  *dest = new;
  return 0;
}

c_fn static int ldap_pvt_ndelay_on(LDAP * ld, int fd) {
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_ndelay_on: %d\x0a", fd);
  } while (0);
  return ber_pvt_socket_set_nonblock(fd, 1);
}

c_fn static int ldap_pvt_ndelay_off(LDAP * ld, int fd) {
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_ndelay_off: %d\x0a", fd);
  } while (0);
  return ber_pvt_socket_set_nonblock(fd, 0);
}

c_fn static ber_socket_t ldap_int_socket(LDAP * ld, int family, int type) {
  ber_socket_t s = socket(family, type, 0);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_new_socket: %d\x0a", s);
  } while (0);
  fcntl(s, 2, 1);
  return (s);
}

c_fn static int ldap_pvt_close_socket(LDAP * ld, int s) {
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_close_socket: %d\x0a", s);
  } while (0);
  return (shutdown(s, SHUT_RDWR), close(s));
}

c_fn static int ldap_int_prepare_socket(LDAP * ld, int s, int proto) {
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_prepare_socket: %d\x0a", s);
  } while (0);
  if (proto == 1) {
    int dummy = 1;
    if (setsockopt(s, 1, 9, (char *)&dummy, (sizeof((dummy)))) == (-1)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_prepare_socket: setsockopt(%d, SO_KEEPALIVE) failed (ignored).\x0a", s);
      } while (0);
    }
    if (ld->ldc->ldc_options.ldo_keepalive_idle > 0) {
      if (setsockopt(s, IPPROTO_TCP, 4, (void *)&ld->ldc->ldc_options.ldo_keepalive_idle, (sizeof((ld->ldc->ldc_options.ldo_keepalive_idle)))) == (-1)) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_prepare_socket: setsockopt(%d, TCP_KEEPIDLE) failed (ignored).\x0a", s);
        } while (0);
      }
    }
    if (ld->ldc->ldc_options.ldo_keepalive_probes > 0) {
      if (setsockopt(s, IPPROTO_TCP, 6, (void *)&ld->ldc->ldc_options.ldo_keepalive_probes, (sizeof((ld->ldc->ldc_options.ldo_keepalive_probes)))) == (-1)) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_prepare_socket: setsockopt(%d, TCP_KEEPCNT) failed (ignored).\x0a", s);
        } while (0);
      }
    }
    if (ld->ldc->ldc_options.ldo_keepalive_interval > 0) {
      if (setsockopt(s, IPPROTO_TCP, 5, (void *)&ld->ldc->ldc_options.ldo_keepalive_interval, (sizeof((ld->ldc->ldc_options.ldo_keepalive_interval)))) == (-1)) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_prepare_socket: setsockopt(%d, TCP_KEEPINTVL) failed (ignored).\x0a", s);
        } while (0);
      }
    }
    if (setsockopt(s, IPPROTO_TCP, 1, (char *)&dummy, (sizeof((dummy)))) == (-1)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_prepare_socket: setsockopt(%d, TCP_NODELAY) failed (ignored).\x0a", s);
      } while (0);
    }
    if (ld->ldc->ldc_options.ldo_tcp_user_timeout > 0) {
      if (setsockopt(s, IPPROTO_TCP, 18, (void *)&ld->ldc->ldc_options.ldo_tcp_user_timeout, (sizeof((ld->ldc->ldc_options.ldo_tcp_user_timeout)))) == (-1)) {
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_prepare_socket: setsockopt(%d, TCP_USER_TIMEOUT) failed (ignored).\x0a", s);
        } while (0);
      }
    }
  }
  return 0;
}

c_fn static int ldap_pvt_is_socket_ready(LDAP * ld, int s) {
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_is_sock_ready: %d\x0a", s);
  } while (0);
  {
    struct sockaddr_storage sin;
    char ch;
    socklen_t dummy = (sizeof((sin)));
    if (getpeername(s, (struct sockaddr *)&sin, &dummy) == (-1)) {
      (void)!read(s, &ch, 1);
      do {
        char ebuf[128];
        int saved_errno = (*__errno_location());
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_is_socket_ready: error on socket %d: errno: %d (%s)\x0a", s, saved_errno, (strerror_r((saved_errno), (ebuf), ((sizeof((ebuf))))) == 0 ? (ebuf) : "Unknown error"));
        } while (0);
      } while (0);
      return -1;
    }
    return 0;
  }
  return -1;
}

c_fn int ldap_int_poll(LDAP * ld, ber_socket_t s, struct timeval * tvp, int wr) {
  int rc;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_int_poll: fd: %d tm: %lld\x0a", s, (long long)(tvp ? tvp->tv_sec : -1L));
  } while (0);
  {
    struct pollfd fd;
    int timeout = (-1);
    short event = wr ? (4 | (8 | 16)) : (1 | 2 | (8 | 16));
    fd.fd = s;
    fd.events = event;
    if (tvp != ((void *)0)) {
      timeout = (((tvp)->tv_sec * 1000) + ((tvp)->tv_usec / 1000));
    }
    do {
      fd.revents = 0;
      rc = poll(&fd, 1, timeout);
    } while (rc == (-1) && (*__errno_location()) == 4 && ((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (1)) ? -1 : 0));
    if (rc == (-1)) {
      return rc;
    }
    if (timeout == 0 && rc == 0) {
      return -2;
    }
    if (fd.revents & event) {
      if (ldap_pvt_is_socket_ready(ld, s) == -1) {
        return -1;
      }
      if (!((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (4)) ? -1 : 0) && ldap_pvt_ndelay_off(ld, s) == -1) {
        return -1;
      }
      return 0;
    }
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_int_poll: timed out\x0a");
  } while (0);
  ldap_pvt_set_errno(110);
  return -1;
}

c_fn static int ldap_pvt_connect(LDAP * ld, ber_socket_t s, struct sockaddr * sin, socklen_t addrlen, int async) {
  int rc;
  int err;
  struct timeval tv;
  struct timeval * opt_tv = ((void *)0);
  if (ld->ldc->ldc_options.ldo_tm_net.tv_sec >= 0) {
    tv = ld->ldc->ldc_options.ldo_tm_net;
    opt_tv = &tv;
  }
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_pvt_connect: fd: %d tm: %lld async: %d\x0a", s, (long long)(opt_tv ? tv.tv_sec : -1L), async);
  } while (0);
  if (opt_tv && ldap_pvt_ndelay_on(ld, s) == -1)
    return (-1);
  do {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "attempting to connect: \x0a");
    } while (0);
    if (connect(s, sin, addrlen) != (-1)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "connect success\x0a");
      } while (0);
      if (!async && opt_tv && ldap_pvt_ndelay_off(ld, s) == -1)
        return (-1);
      return (0);
    }
    err = (*__errno_location());
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "connect errno: %d\x0a", err);
    } while (0);
  } while (err == 4 && ((&ld->ldc->ldc_options)->ldo_booleans & ((unsigned long)1 << (1)) ? -1 : 0));
  if (err != 115 && err != 11) {
    return (-1);
  }
  if (async) {
    return (-2);
  }
  rc = ldap_int_poll(ld, s, opt_tv, 1);
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_pvt_connect: %d\x0a", rc);
  } while (0);
  return rc;
}

c_fn int ldap_validate_and_fill_sourceip(char * * source_ip_lst, ldapsourceip * temp_source_ip) {
  int i = 0;
  int rc = (-9);
  for (i = 0; source_ip_lst[i] != ((void *)0); i++) {
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_validate_and_fill_sourceip(%s)\x0a", source_ip_lst[i]);
    } while (0);
    if (!temp_source_ip->has_ipv4) {
      if (inet_aton(source_ip_lst[i], &temp_source_ip->ip4_addr)) {
        temp_source_ip->has_ipv4 = 1;
        rc = 0;
        continue;
      }
    }
    if (!temp_source_ip->has_ipv6) {
      if (inet_pton(10, source_ip_lst[i], &temp_source_ip->ip6_addr)) {
        temp_source_ip->has_ipv6 = 1;
        rc = 0;
        continue;
      }
    }
    memset(temp_source_ip, 0, (sizeof((*(temp_source_ip)))));
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_validate_and_fill_sourceip: validation failed for (%s)\x0a", source_ip_lst[i]);
    } while (0);
    break;
  }
  return rc;
}

c_fn int ldap_int_connect_cbs(LDAP * ld, Sockbuf * sb, ber_socket_t * s, LDAPURLDesc * srv, struct sockaddr * addr) {
  struct ldapoptions * lo;
  ldaplist * ll;
  ldap_conncb * cb;
  int rc;
  ber_sockbuf_ctrl(sb, 2, s);
  lo = &ld->ldc->ldc_options;
  for (ll = lo->ldo_conn_cbs; ll; ll = ll->ll_next) {
    cb = ll->ll_data;
    rc = cb->lc_add(ld, sb, srv, addr, cb);
    if (rc) {
      ldaplist * l2;
      for (l2 = lo->ldo_conn_cbs; l2 != ll; l2 = l2->ll_next) {
        cb = l2->ll_data;
        cb->lc_del(ld, sb, cb);
      }
      ber_sockbuf_ctrl(sb, 1, s);
      return rc;
    }
  }
  lo = (&ldap_int_global_options);
  for (ll = lo->ldo_conn_cbs; ll; ll = ll->ll_next) {
    cb = ll->ll_data;
    rc = cb->lc_add(ld, sb, srv, addr, cb);
    if (rc) {
      ldaplist * l2;
      for (l2 = lo->ldo_conn_cbs; l2 != ll; l2 = l2->ll_next) {
        cb = l2->ll_data;
        cb->lc_del(ld, sb, cb);
      }
      lo = &ld->ldc->ldc_options;
      for (l2 = lo->ldo_conn_cbs; l2; l2 = l2->ll_next) {
        cb = l2->ll_data;
        cb->lc_del(ld, sb, cb);
      }
      ber_sockbuf_ctrl(sb, 1, s);
      return rc;
    }
  }
  return 0;
}

c_fn int ldap_connect_to_host(LDAP * ld, Sockbuf * sb, int proto, LDAPURLDesc * srv, int async) {
  int rc;
  int socktype;
  int port;
  ber_socket_t s = (-1);
  char * host;
  char serv[7];
  int err;
  struct addrinfo hints;
  struct addrinfo * res;
  struct addrinfo * sai;
  if (srv->lud_host == ((void *)0) || *srv->lud_host == 0) {
    host = "localhost";
  } else {
    host = srv->lud_host;
  }
  port = srv->lud_port;
  if (!port) {
    if (strcmp(srv->lud_scheme, "ldaps") == 0) {
      port = 636;
    } else {
      port = 389;
    }
  }
  switch (proto) {
  case 1:
    socktype = SOCK_STREAM;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: TCP %s:%d\x0a", host, port);
  } while (0);
  break;
  case 2:
    socktype = SOCK_DGRAM;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: UDP %s:%d\x0a", host, port);
  } while (0);
  break;
  default:
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: unknown proto: %d\x0a", proto);
    } while (0);
  ld->ld_errno = (-19);
  return -1;
  }
  memset(&hints, '\x00', (sizeof((hints))));
  hints.ai_family = ldap_int_inet4or6;
  hints.ai_socktype = socktype;
  snprintf(serv, (sizeof(serv)), "%d", port);
  ldap_pvt_thread_mutex_lock(&ldap_int_resolv_mutex);
  err = getaddrinfo(host, serv, &hints, &res);
  ldap_pvt_thread_mutex_unlock(&ldap_int_resolv_mutex);
  if (err != 0) {
    if (ld->ld_error)
      (ber_memfree_x((ld->ld_error), ((void *)0)));
    ld->ld_error = (ber_strdup_x(((gai_strerror((err)))), ((void *)0)));
    do {
      if (((((&ldap_int_global_options))->ldo_debug) & (1)))
        ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: getaddrinfo failed: %s\x0a", ld->ld_error);
    } while (0);
    ld->ld_errno = (-19);
    return -1;
  }
  rc = -1;
  for (sai = res; sai != ((void *)0); sai = sai->ai_next) {
    unsigned short bind_success = 1;
    if (sai->ai_addr == ((void *)0)) {
      do {
        if (((((&ldap_int_global_options))->ldo_debug) & (1)))
          ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: getaddrinfo ai_addr is NULL?\x0a");
      } while (0);
      continue;
    }
    s = ldap_int_socket(ld, sai->ai_family, socktype);
    if (s == (-1)) {
      continue;
    }
    if (ldap_int_prepare_socket(ld, s, proto) == -1) {
      ldap_pvt_close_socket(ld, s);
      break;
    }
    switch (sai->ai_family) {
    case 10:
      {
        char addr[46];
        inet_ntop(10, &((struct sockaddr_in6 *)sai->ai_addr)->sin6_addr, addr, (sizeof(addr)));
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: Trying %s %s\x0a", addr, serv);
        } while (0);
        if (ld->ldc->ldc_options.ldo_local_ip_addrs.has_ipv6) {
          struct sockaddr_in6 ip6addr;
          char bind_addr[46];
          ip6addr.sin6_family = 10;
          ip6addr.sin6_port = 0;
          ip6addr.sin6_addr = ld->ldc->ldc_options.ldo_local_ip_addrs.ip6_addr;
          inet_ntop(10, &(ip6addr.sin6_addr), bind_addr, (sizeof(bind_addr)));
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & (1)))
              ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: From source address %s\x0a", bind_addr);
          } while (0);
          if (bind(s, (struct sockaddr *)&ip6addr, (sizeof(ip6addr))) != 0) {
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & (1)))
                ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: Failed to bind source address %s\x0a", bind_addr);
            } while (0);
            bind_success = 0;
          }
        }
      }
    break;
    case 2:
      {
        char addr[16];
        inet_ntop(2, &((struct sockaddr_in *)sai->ai_addr)->sin_addr, addr, (sizeof(addr)));
        do {
          if (((((&ldap_int_global_options))->ldo_debug) & (1)))
            ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: Trying %s:%s\x0a", addr, serv);
        } while (0);
        if (ld->ldc->ldc_options.ldo_local_ip_addrs.has_ipv4) {
          struct sockaddr_in ip4addr;
          char bind_addr[16];
          ip4addr.sin_family = 2;
          ip4addr.sin_port = 0;
          ip4addr.sin_addr = ld->ldc->ldc_options.ldo_local_ip_addrs.ip4_addr;
          inet_ntop(2, &(ip4addr.sin_addr), bind_addr, (sizeof(bind_addr)));
          do {
            if (((((&ldap_int_global_options))->ldo_debug) & (1)))
              ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: From source address %s\x0a", bind_addr);
          } while (0);
          if (bind(s, (struct sockaddr *)&ip4addr, (sizeof(ip4addr))) != 0) {
            do {
              if (((((&ldap_int_global_options))->ldo_debug) & (1)))
                ldap_log_printf(((void *)0), (1), "ldap_connect_to_host: Failed to bind source address %s\x0a", bind_addr);
            } while (0);
            bind_success = 0;
          }
        }
      }
    break;
    }
    if (bind_success) {
      rc = ldap_pvt_connect(ld, s, sai->ai_addr, sai->ai_addrlen, async);
      if (rc == 0 || rc == -2) {
        err = ldap_int_connect_cbs(ld, sb, &s, srv, sai->ai_addr);
        if (err)
          rc = err;
        else
          break;
      }
    }
    ldap_pvt_close_socket(ld, s);
  }
  freeaddrinfo(res);
  return rc;
}

c_struct selectinfo {
  int si_maxfd;
  struct pollfd si_fds[1024];
};

c_fn void ldap_mark_select_write(LDAP * ld, Sockbuf * sb) {
  struct selectinfo * sip;
  ber_socket_t sd;
  sip = (struct selectinfo *)ld->ldc->ldc_selectinfo;
  ber_sockbuf_ctrl(sb, 1, &sd);
  {
    int empty = -1;
    int i;
    for (i = 0; i < sip->si_maxfd; i++) {
      if (sip->si_fds[i].fd == sd) {
        sip->si_fds[i].events |= (4 | (8 | 16));
        return;
      }
      if (empty == -1 && sip->si_fds[i].fd == -1) {
        empty = i;
      }
    }
    if (empty == -1) {
      if (sip->si_maxfd >= 1024) {
        return;
      }
      empty = sip->si_maxfd++;
    }
    sip->si_fds[empty].fd = sd;
    sip->si_fds[empty].events = (4 | (8 | 16));
  }
}

c_fn void ldap_mark_select_read(LDAP * ld, Sockbuf * sb) {
  struct selectinfo * sip;
  ber_socket_t sd;
  sip = (struct selectinfo *)ld->ldc->ldc_selectinfo;
  ber_sockbuf_ctrl(sb, 1, &sd);
  {
    int empty = -1;
    int i;
    for (i = 0; i < sip->si_maxfd; i++) {
      if (sip->si_fds[i].fd == sd) {
        sip->si_fds[i].events |= (1 | 2 | (8 | 16));
        return;
      }
      if (empty == -1 && sip->si_fds[i].fd == -1) {
        empty = i;
      }
    }
    if (empty == -1) {
      if (sip->si_maxfd >= 1024) {
        return;
      }
      empty = sip->si_maxfd++;
    }
    sip->si_fds[empty].fd = sd;
    sip->si_fds[empty].events = (1 | 2 | (8 | 16));
  }
}

c_fn void ldap_mark_select_clear(LDAP * ld, Sockbuf * sb) {
  struct selectinfo * sip;
  ber_socket_t sd;
  sip = (struct selectinfo *)ld->ldc->ldc_selectinfo;
  ber_sockbuf_ctrl(sb, 1, &sd);
  {
    int i;
    for (i = 0; i < sip->si_maxfd; i++) {
      if (sip->si_fds[i].fd == sd) {
        sip->si_fds[i].fd = -1;
      }
    }
  }
}

c_fn void ldap_clear_select_write(LDAP * ld, Sockbuf * sb) {
  struct selectinfo * sip;
  ber_socket_t sd;
  sip = (struct selectinfo *)ld->ldc->ldc_selectinfo;
  ber_sockbuf_ctrl(sb, 1, &sd);
  {
    int i;
    for (i = 0; i < sip->si_maxfd; i++) {
      if (sip->si_fds[i].fd == sd) {
        sip->si_fds[i].events &= ~(4 | (8 | 16));
      }
    }
  }
}

c_fn int ldap_is_write_ready(LDAP * ld, Sockbuf * sb) {
  struct selectinfo * sip;
  ber_socket_t sd;
  sip = (struct selectinfo *)ld->ldc->ldc_selectinfo;
  ber_sockbuf_ctrl(sb, 1, &sd);
  {
    int i;
    for (i = 0; i < sip->si_maxfd; i++) {
      if (sip->si_fds[i].fd == sd) {
        return sip->si_fds[i].revents & (4 | (8 | 16));
      }
    }
    return 0;
  }
}

c_fn int ldap_is_read_ready(LDAP * ld, Sockbuf * sb) {
  struct selectinfo * sip;
  ber_socket_t sd;
  sip = (struct selectinfo *)ld->ldc->ldc_selectinfo;
  if (ber_sockbuf_ctrl(sb, 8, ((void *)0)))
    return 1;
  ber_sockbuf_ctrl(sb, 1, &sd);
  {
    int i;
    for (i = 0; i < sip->si_maxfd; i++) {
      if (sip->si_fds[i].fd == sd) {
        return sip->si_fds[i].revents & (1 | 2 | (8 | 16));
      }
    }
    return 0;
  }
}

c_fn void * ldap_new_select_info(void) {
  struct selectinfo * sip;
  sip = (struct selectinfo *)(ber_memcalloc_x((1), ((sizeof(struct selectinfo))), ((void *)0)));
  if (sip == ((void *)0))
    return ((void *)0);
  return ((void *)sip);
}

c_fn void ldap_free_select_info(void * sip) {
  (ber_memfree_x((sip), ((void *)0)));
}

c_fn int ldap_int_select(LDAP * ld, struct timeval * timeout) {
  int rc;
  struct selectinfo * sip;
  do {
    if (((((&ldap_int_global_options))->ldo_debug) & (1)))
      ldap_log_printf(((void *)0), (1), "ldap_int_select\x0a");
  } while (0);
  sip = (struct selectinfo *)ld->ldc->ldc_selectinfo;
  ((void)(sizeof(((sip != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (sip != ((void *)0)) { } else __assert_fail("sip != NULL", "os-ip.c", 1268, __PRETTY_FUNCTION__); }));
  {
    int to = timeout ? (((timeout)->tv_sec * 1000) + ((timeout)->tv_usec / 1000)) : (-1);
    rc = poll(sip->si_fds, sip->si_maxfd, to);
  }
  return rc;
}

c_tu_end sourceTU

end OpenLDAP.Libldap.OsIp
