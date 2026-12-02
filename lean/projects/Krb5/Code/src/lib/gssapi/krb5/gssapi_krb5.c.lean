import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiKrb5.GssapiKrb5

open C99

c_tu_begin sourceTU "src/lib/gssapi/krb5/gssapi_krb5.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef __int32_t int32_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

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

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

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

c_struct iovec {
  void * iov_base;
  size_t iov_len;
};

c_typedef __socklen_t socklen_t;

c_typedef char k5_os_nothread_mutex;

c_fn static inline int k5_os_nothread_mutex_finish_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_init(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_destroy(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_lock(k5_os_nothread_mutex * m) {
  return 0;
}

c_fn static inline int k5_os_nothread_mutex_unlock(k5_os_nothread_mutex * m) {
  return 0;
}

c_typedef pthread_mutex_t k5_os_mutex;

c_proto int k5_os_mutex_init(k5_os_mutex * m);

c_proto int k5_os_mutex_destroy(k5_os_mutex * m);

c_proto int k5_os_mutex_lock(k5_os_mutex * m);

c_proto int k5_os_mutex_unlock(k5_os_mutex * m);

c_typedef k5_os_mutex k5_mutex_t;

c_fn static inline int k5_mutex_init(k5_mutex_t * m) {
  return k5_os_mutex_init(m);
}

c_fn static inline int k5_mutex_finish_init(k5_mutex_t * m) {
  return (0);
}

c_fn static inline void k5_mutex_lock(k5_mutex_t * m) {
  int r = k5_os_mutex_lock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_lock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
}

c_typedef enum { K5_KEY_COM_ERR, K5_KEY_GSS_KRB5_SET_CCACHE_OLD_NAME, K5_KEY_GSS_KRB5_CCACHE_NAME, K5_KEY_GSS_KRB5_ERROR_MESSAGE, K5_KEY_GSS_SPNEGO_STATUS, K5_KEY_MAX } k5_key_t;

c_proto extern int krb5int_key_register(k5_key_t arg0, void (*arg1)(void *));

c_proto extern void * krb5int_getspecific(k5_key_t arg0);

c_proto extern int krb5int_setspecific(k5_key_t arg0, void * arg1);

c_proto extern int krb5int_key_delete(k5_key_t arg0);

c_struct c2lean_cast_1 {
  uint16_t i;
} c_packed;

c_fn static inline void store_16_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (__bswap_16(val)));
}

c_struct c2lean_cast_2 {
  uint32_t i;
} c_packed;

c_fn static inline void store_32_be(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (__bswap_32(val)));
}

c_struct c2lean_cast_3 {
  uint64_t i;
} c_packed;

c_fn static inline void store_64_be(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (__bswap_64(val)));
}

c_fn static inline unsigned short load_16_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_16((((const struct c2lean_cast_1 *)(p))->i));
}

c_fn static inline unsigned int load_32_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_32((((const struct c2lean_cast_2 *)(p))->i));
}

c_fn static inline uint64_t load_64_be(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return __bswap_64((((const struct c2lean_cast_3 *)(p))->i));
}

c_fn static inline void store_16_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_1 *)(p))->i = (val));
}

c_fn static inline void store_32_le(unsigned int val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_2 *)(p))->i = (val));
}

c_fn static inline void store_64_le(uint64_t val, void * vp) {
  unsigned char * p = (unsigned char *)vp;
  (((struct c2lean_cast_3 *)(p))->i = (val));
}

c_fn static inline unsigned short load_16_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_1 *)(p))->i);
}

c_fn static inline unsigned int load_32_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_2 *)(p))->i);
}

c_fn static inline uint64_t load_64_le(const void * cvp) {
  const unsigned char * p = (const unsigned char *)cvp;
  return (((const struct c2lean_cast_3 *)(p))->i);
}

c_fn static inline void store_16_n(unsigned int val, void * vp) {
  uint16_t n = val;
  memcpy(vp, &n, 2);
}

c_fn static inline void store_32_n(unsigned int val, void * vp) {
  uint32_t n = val;
  memcpy(vp, &n, 4);
}

c_fn static inline void store_64_n(uint64_t val, void * vp) {
  uint64_t n = val;
  memcpy(vp, &n, 8);
}

c_fn static inline unsigned short load_16_n(const void * p) {
  uint16_t n;
  memcpy(&n, p, 2);
  return n;
}

c_fn static inline unsigned int load_32_n(const void * p) {
  uint32_t n;
  memcpy(&n, p, 4);
  return n;
}

c_fn static inline uint64_t load_64_n(const void * p) {
  uint64_t n;
  memcpy(&n, p, 8);
  return n;
}

c_fn static inline uint64_t k5_htonll(uint64_t val) {
  return __bswap_64(val);
}

c_fn static inline uint64_t k5_ntohll(uint64_t val) {
  return k5_htonll(val);
}

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_kvno;

c_typedef krb5_int32 krb5_addrtype;

c_typedef krb5_int32 krb5_enctype;

c_typedef krb5_int32 krb5_cksumtype;

c_typedef krb5_int32 krb5_authdatatype;

c_typedef krb5_int32 krb5_flags;

c_typedef krb5_int32 krb5_timestamp;

c_typedef krb5_int32 krb5_deltat;

c_typedef krb5_int32 krb5_error_code;

c_typedef krb5_error_code krb5_magic;

c_struct _krb5_data {
  krb5_magic magic;
  unsigned int length;
  char * data;
};

c_typedef struct _krb5_data krb5_data;

c_typedef void * krb5_pointer;

c_struct krb5_principal_data {
  krb5_magic magic;
  krb5_data realm;
  krb5_data * data;
  krb5_int32 length;
  krb5_int32 type;
};

c_typedef struct krb5_principal_data krb5_principal_data;

c_typedef krb5_principal_data * krb5_principal;

c_typedef const krb5_principal_data * krb5_const_principal;

c_struct _krb5_address {
  krb5_magic magic;
  krb5_addrtype addrtype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_address krb5_address;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_fwd struct _krb5_auth_context;

c_typedef struct _krb5_auth_context * krb5_auth_context;

c_struct _krb5_keyblock {
  krb5_magic magic;
  krb5_enctype enctype;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_keyblock krb5_keyblock;

c_fwd struct krb5_key_st;

c_typedef struct krb5_key_st * krb5_key;

c_struct _krb5_enc_data {
  krb5_magic magic;
  krb5_enctype enctype;
  krb5_kvno kvno;
  krb5_data ciphertext;
};

c_typedef struct _krb5_enc_data krb5_enc_data;

c_struct _krb5_ticket_times {
  krb5_timestamp authtime;
  krb5_timestamp starttime;
  krb5_timestamp endtime;
  krb5_timestamp renew_till;
};

c_typedef struct _krb5_ticket_times krb5_ticket_times;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_struct _krb5_transited {
  krb5_magic magic;
  krb5_octet tr_type;
  krb5_data tr_contents;
};

c_typedef struct _krb5_transited krb5_transited;

c_struct _krb5_enc_tkt_part {
  krb5_magic magic;
  krb5_flags flags;
  krb5_keyblock * session;
  krb5_principal client;
  krb5_transited transited;
  krb5_ticket_times times;
  krb5_address * * caddrs;
  krb5_authdata * * authorization_data;
};

c_typedef struct _krb5_enc_tkt_part krb5_enc_tkt_part;

c_struct _krb5_ticket {
  krb5_magic magic;
  krb5_principal server;
  krb5_enc_data enc_part;
  krb5_enc_tkt_part * enc_part2;
};

c_typedef struct _krb5_ticket krb5_ticket;

c_struct _krb5_ap_req {
  krb5_magic magic;
  krb5_flags ap_options;
  krb5_ticket * ticket;
  krb5_enc_data authenticator;
};

c_typedef struct _krb5_ap_req krb5_ap_req;

c_fwd struct _krb5_ccache;

c_typedef struct _krb5_ccache * krb5_ccache;

c_fwd struct krb5_rc_st;

c_typedef struct krb5_rc_st * krb5_rcache;

c_typedef krb5_pointer krb5_kt_cursor;

c_struct krb5_keytab_entry_st {
  krb5_magic magic;
  krb5_principal principal;
  krb5_timestamp timestamp;
  krb5_kvno vno;
  krb5_keyblock key;
};

c_typedef struct krb5_keytab_entry_st krb5_keytab_entry;

c_fwd struct _krb5_kt;

c_typedef struct _krb5_kt * krb5_keytab;

c_proto void krb5_free_context(krb5_context context);

c_proto const char * krb5_cc_default_name(krb5_context context);

c_proto krb5_error_code krb5_cc_set_default_name(krb5_context context, const char * name);

c_proto krb5_error_code krb5_aname_to_localname(krb5_context context, krb5_const_principal aname, int lnsize_in, char * lname);

c_proto krb5_boolean krb5_kuserok(krb5_context context, krb5_principal principal, const char * luser);

c_typedef krb5_int32 krb5_prompt_type;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef long errcode_t;

c_struct error_table {
  const char *const * msgs;
  long base;
  unsigned int n_msgs;
};

c_proto extern errcode_t add_error_table(const struct error_table * arg0);

c_proto extern errcode_t remove_error_table(const struct error_table * arg0);

c_typedef struct _profile_t * profile_t;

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

c_enum {
  MSG_OOB = 1,
  MSG_PEEK = 2,
  MSG_DONTROUTE = 4,
  MSG_TRYHARD = 4,
  MSG_CTRUNC = 8,
  MSG_PROXY = 16,
  MSG_TRUNC = 32,
  MSG_DONTWAIT = 64,
  MSG_EOR = 128,
  MSG_WAITALL = 256,
  MSG_FIN = 512,
  MSG_SYN = 1024,
  MSG_CONFIRM = 2048,
  MSG_RST = 4096,
  MSG_ERRQUEUE = 8192,
  MSG_NOSIGNAL = 16384,
  MSG_MORE = 32768,
  MSG_WAITFORONE = 65536,
  MSG_BATCH = 262144,
  MSG_SOCK_DEVMEM = 33554432,
  MSG_ZEROCOPY = 67108864,
  MSG_FASTOPEN = 536870912,
  MSG_CMSG_CLOEXEC = 1073741824
};

c_struct msghdr {
  void * msg_name;
  socklen_t msg_namelen;
  struct iovec * msg_iov;
  size_t msg_iovlen;
  void * msg_control;
  size_t msg_controllen;
  int msg_flags;
};

c_typedef union {
  const struct sockaddr * restrict __sockaddr__;
  const struct sockaddr_at * restrict __sockaddr_at__;
  const struct sockaddr_ax25 * restrict __sockaddr_ax25__;
  const struct sockaddr_dl * restrict __sockaddr_dl__;
  const struct sockaddr_eon * restrict __sockaddr_eon__;
  const struct sockaddr_in * restrict __sockaddr_in__;
  const struct sockaddr_in6 * restrict __sockaddr_in6__;
  const struct sockaddr_inarp * restrict __sockaddr_inarp__;
  const struct sockaddr_ipx * restrict __sockaddr_ipx__;
  const struct sockaddr_iso * restrict __sockaddr_iso__;
  const struct sockaddr_ns * restrict __sockaddr_ns__;
  const struct sockaddr_un * restrict __sockaddr_un__;
  const struct sockaddr_x25 * restrict __sockaddr_x25__;
} __CONST_SOCKADDR_ARG;

c_proto extern int connect(int __fd, __CONST_SOCKADDR_ARG __addr, socklen_t __len);

c_proto extern ssize_t sendmsg(int __fd, const struct msghdr * __message, int __flags);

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

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_typedef struct iovec sg_buf;

c_fn static inline int socket_connect(int fd, const struct sockaddr * addr, socklen_t addrlen) {
  int st;
  st = connect(fd, (__CONST_SOCKADDR_ARG){ .__sockaddr__ = addr }, addrlen);
  if (st == -1)
    return st;
  return st;
}

c_fn static inline ssize_t socket_sendmsg(int fd, sg_buf * iov, int iovcnt) {
  struct msghdr msg;
  int flags = 0;
  flags |= MSG_NOSIGNAL;
  memset(&msg, 0, (sizeof((msg))));
  msg.msg_iov = iov;
  msg.msg_iovlen = iovcnt;
  return sendmsg(fd, &msg, flags);
}

c_fn static inline const struct sockaddr_in * sa2sin(const struct sockaddr * sa) {
  return (const struct sockaddr_in *)(void *)sa;
}

c_fn static inline const struct sockaddr_in6 * sa2sin6(const struct sockaddr * sa) {
  return (const struct sockaddr_in6 *)(void *)sa;
}

c_fn static inline struct sockaddr * ss2sa(struct sockaddr_storage * ss) {
  return (struct sockaddr *)ss;
}

c_fn static inline struct sockaddr_in * ss2sin(struct sockaddr_storage * ss) {
  return (struct sockaddr_in *)ss;
}

c_fn static inline struct sockaddr_in6 * ss2sin6(struct sockaddr_storage * ss) {
  return (struct sockaddr_in6 *)ss;
}

c_fn static inline const struct sockaddr_un * sa2sun(const struct sockaddr * sa) {
  return (const struct sockaddr_un *)(void *)sa;
}

c_fn static inline struct sockaddr_un * ss2sun(struct sockaddr_storage * ss) {
  return (struct sockaddr_un *)ss;
}

c_fn static inline void sa_setport(struct sockaddr * sa, uint16_t port) {
  if (sa->sa_family == 2)
    ((struct sockaddr_in *)sa2sin(sa))->sin_port = __bswap_16(port);
  else
    if (sa->sa_family == 10)
      ((struct sockaddr_in6 *)sa2sin6(sa))->sin6_port = __bswap_16(port);
}

c_fn static inline uint16_t sa_getport(const struct sockaddr * sa) {
  if (sa->sa_family == 2)
    return __bswap_16(sa2sin(sa)->sin_port);
  else
    if (sa->sa_family == 10)
      return __bswap_16(sa2sin6(sa)->sin6_port);
    else
      return 0;
}

c_fn static inline int sa_is_inet(const struct sockaddr * sa) {
  return sa->sa_family == 2 || sa->sa_family == 10;
}

c_fn static inline int sa_is_wildcard(const struct sockaddr * sa) {
  if (sa->sa_family == 10)
    return (__c_stmt_expr({ const struct in6_addr * __a = (const struct in6_addr *)(&sa2sin6(sa)->sin6_addr); __a->__in6_u.__u6_addr32[0] == 0 && __a->__in6_u.__u6_addr32[1] == 0 && __a->__in6_u.__u6_addr32[2] == 0 && __a->__in6_u.__u6_addr32[3] == 0; }));
  else
    if (sa->sa_family == 2)
      return sa2sin(sa)->sin_addr.s_addr == ((in_addr_t)0);
  return 0;
}

c_fn static inline socklen_t sa_socklen(const struct sockaddr * sa) {
  if (sa->sa_family == 10)
    return (sizeof(struct sockaddr_in6));
  else
    if (sa->sa_family == 2)
      return (sizeof(struct sockaddr_in));
    else
      if (sa->sa_family == 1)
        return (sizeof(struct sockaddr_un));
      else
        abort();
}

c_fn static inline _Bool sa_equal(const struct sockaddr * a, const struct sockaddr * b) {
  if (a == ((void *)0) || b == ((void *)0) || a->sa_family != b->sa_family)
    return 0;
  if (a->sa_family == 2) {
    const struct sockaddr_in * x = sa2sin(a);
    const struct sockaddr_in * y = sa2sin(b);
    if (x->sin_port != y->sin_port)
      return 0;
    return memcmp(&x->sin_addr, &y->sin_addr, (sizeof((x->sin_addr)))) == 0;
  } else
    if (a->sa_family == 10) {
      const struct sockaddr_in6 * x = sa2sin6(a);
      const struct sockaddr_in6 * y = sa2sin6(b);
      if (x->sin6_port != y->sin6_port)
        return 0;
      return memcmp(&x->sin6_addr, &y->sin6_addr, (sizeof((x->sin6_addr)))) == 0;
    } else
      if (a->sa_family == 1) {
        const struct sockaddr_un * x = sa2sun(a);
        const struct sockaddr_un * y = sa2sun(b);
        return strcmp(x->sun_path, y->sun_path) == 0;
      }
  return 0;
}

c_struct errinfo {
  long code;
  char * msg;
};

c_enum k5buftype { K5BUF_ERROR, K5BUF_FIXED, K5BUF_DYNAMIC, K5BUF_DYNAMIC_ZAP };

c_struct k5buf {
  enum k5buftype buftype;
  void * data;
  size_t space;
  size_t len;
};

c_proto void k5_buf_add_len(struct k5buf * buf, const void * data, size_t len);

c_proto void * k5_buf_get_space(struct k5buf * buf, size_t len);

c_proto int k5_buf_status(struct k5buf * buf);

c_fn static inline void k5_buf_add_byte(struct k5buf * buf, uint8_t val) {
  k5_buf_add_len(buf, &val, 1);
}

c_fn static inline void k5_buf_add_uint16_be(struct k5buf * buf, uint16_t val) {
  void * p = k5_buf_get_space(buf, 2);
  if (p != ((void *)0))
    store_16_be(val, p);
}

c_fn static inline void k5_buf_add_uint16_le(struct k5buf * buf, uint16_t val) {
  void * p = k5_buf_get_space(buf, 2);
  if (p != ((void *)0))
    store_16_le(val, p);
}

c_fn static inline void k5_buf_add_uint32_be(struct k5buf * buf, uint32_t val) {
  void * p = k5_buf_get_space(buf, 4);
  if (p != ((void *)0))
    store_32_be(val, p);
}

c_fn static inline void k5_buf_add_uint32_le(struct k5buf * buf, uint32_t val) {
  void * p = k5_buf_get_space(buf, 4);
  if (p != ((void *)0))
    store_32_le(val, p);
}

c_fn static inline void k5_buf_add_uint64_be(struct k5buf * buf, uint64_t val) {
  void * p = k5_buf_get_space(buf, 8);
  if (p != ((void *)0))
    store_64_be(val, p);
}

c_fn static inline void k5_buf_add_uint64_le(struct k5buf * buf, uint64_t val) {
  void * p = k5_buf_get_space(buf, 8);
  if (p != ((void *)0))
    store_64_le(val, p);
}

c_struct derived_key {
  krb5_data constant;
  krb5_key dkey;
  struct derived_key * next;
};

c_struct krb5_key_st {
  krb5_keyblock keyblock;
  int refcount;
  struct derived_key * derived;
  void * cache;
};

c_fn static inline void zapfree(void * ptr, size_t len) {
  if (ptr != ((void *)0)) {
    explicit_bzero(ptr, len);
    free(ptr);
  }
}

c_fn static inline void zapfreestr(void * str) {
  if (str != ((void *)0)) {
    explicit_bzero(str, strlen((char *)str));
    free(str);
  }
}

c_fn static inline void zapfreedata(krb5_data * data) {
  if (data != ((void *)0)) {
    zapfree(data->data, data->length);
    free(data);
  }
}

c_struct _krb5_os_context {
  krb5_magic magic;
  krb5_int32 time_offset;
  krb5_int32 usec_offset;
  krb5_int32 os_flags;
  char * default_ccname;
};

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_typedef krb5_error_code (*authdata_client_plugin_init_proc)(krb5_context, void * *);

c_fwd struct _krb5_authdata_context;

c_typedef void (*authdata_client_plugin_flags_proc)(krb5_context, void *, krb5_authdatatype, krb5_flags *);

c_typedef void (*authdata_client_plugin_fini_proc)(krb5_context, void *);

c_typedef krb5_error_code (*authdata_client_request_init_proc)(krb5_context, struct _krb5_authdata_context *, void *, void * *);

c_typedef void (*authdata_client_request_fini_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *);

c_typedef krb5_error_code (*authdata_client_import_authdata_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_authdata * *, krb5_boolean, krb5_const_principal);

c_typedef krb5_error_code (*authdata_client_export_authdata_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_flags, krb5_authdata * * *);

c_typedef krb5_error_code (*authdata_client_get_attribute_types_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_data * *);

c_typedef krb5_error_code (*authdata_client_get_attribute_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, const krb5_data *, krb5_boolean *, krb5_boolean *, krb5_data *, krb5_data *, int *);

c_typedef krb5_error_code (*authdata_client_set_attribute_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_boolean, const krb5_data *, const krb5_data *);

c_typedef krb5_error_code (*authdata_client_delete_attribute_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, const krb5_data *);

c_typedef krb5_error_code (*authdata_client_export_internal_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_boolean, void * *);

c_typedef void (*authdata_client_free_internal_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, void *);

c_typedef krb5_error_code (*authdata_client_verify_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, const krb5_auth_context *, const krb5_keyblock *, const krb5_ap_req *);

c_typedef krb5_error_code (*authdata_client_size_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, size_t *);

c_typedef krb5_error_code (*authdata_client_externalize_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_octet * *, size_t *);

c_typedef krb5_error_code (*authdata_client_internalize_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, krb5_octet * *, size_t *);

c_typedef krb5_error_code (*authdata_client_copy_proc)(krb5_context, struct _krb5_authdata_context *, void *, void *, void *, void *);

c_struct krb5plugin_authdata_client_ftable_v0 {
  const char * name;
  krb5_authdatatype * ad_type_list;
  authdata_client_plugin_init_proc init;
  authdata_client_plugin_fini_proc fini;
  authdata_client_plugin_flags_proc flags;
  authdata_client_request_init_proc request_init;
  authdata_client_request_fini_proc request_fini;
  authdata_client_get_attribute_types_proc get_attribute_types;
  authdata_client_get_attribute_proc get_attribute;
  authdata_client_set_attribute_proc set_attribute;
  authdata_client_delete_attribute_proc delete_attribute;
  authdata_client_export_authdata_proc export_authdata;
  authdata_client_import_authdata_proc import_authdata;
  authdata_client_export_internal_proc export_internal;
  authdata_client_free_internal_proc free_internal;
  authdata_client_verify_proc verify;
  authdata_client_size_proc size;
  authdata_client_externalize_proc externalize;
  authdata_client_internalize_proc internalize;
  authdata_client_copy_proc copy;
};

c_typedef struct krb5plugin_authdata_client_ftable_v0 krb5plugin_authdata_client_ftable_v0;

c_fwd struct _krb5_authdata_context_module;

c_struct _krb5_authdata_context_module {
  krb5_authdatatype ad_type;
  void * plugin_context;
  authdata_client_plugin_fini_proc client_fini;
  krb5_flags flags;
  krb5plugin_authdata_client_ftable_v0 * ftable;
  authdata_client_request_init_proc client_req_init;
  authdata_client_request_fini_proc client_req_fini;
  const char * name;
  void * request_context;
  void * * request_context_pp;
};

c_struct _krb5_authdata_context {
  krb5_magic magic;
  int n_modules;
  struct _krb5_authdata_context_module * modules;
  struct plugin_dir_handle plugins;
};

c_typedef struct _krb5_authdata_context * krb5_authdata_context;

c_fwd struct plugin_mapping;

c_struct plugin_interface {
  struct plugin_mapping * * modules;
  krb5_boolean configured;
};

c_enum dns_canonhost { CANONHOST_FALSE = 0, CANONHOST_TRUE = 1, CANONHOST_FALLBACK = 2 };

c_fwd struct _kdb5_dal_handle;

c_typedef struct _kdb5_dal_handle kdb5_dal_handle;

c_fwd struct _kdb_log_context;

c_fwd struct krb5_preauth_context_st;

c_typedef struct krb5_preauth_context_st * krb5_preauth_context;

c_fwd struct ccselect_module_handle;

c_fwd struct localauth_module_handle;

c_fwd struct hostrealm_module_handle;

c_fwd struct k5_tls_vtable_st;

c_struct _krb5_context {
  krb5_magic magic;
  krb5_enctype * tgs_etypes;
  struct _krb5_os_context os_context;
  char * default_realm;
  profile_t profile;
  kdb5_dal_handle * dal_handle;
  krb5_deltat clockskew;
  krb5_deltat req_timeout;
  krb5_flags kdc_default_options;
  krb5_flags library_options;
  krb5_boolean profile_secure;
  int fcc_default_format;
  krb5_prompt_type * prompt_types;
  int udp_pref_limit;
  krb5_boolean use_conf_ktypes;
  struct plugin_dir_handle libkrb5_plugins;
  krb5_preauth_context preauth_context;
  struct ccselect_module_handle * * ccselect_handles;
  struct localauth_module_handle * * localauth_handles;
  struct hostrealm_module_handle * * hostrealm_handles;
  struct k5_tls_vtable_st * tls;
  struct errinfo err;
  char * err_fmt;
  struct _kdb_log_context * kdblog_context;
  krb5_boolean allow_weak_crypto;
  krb5_boolean allow_des3;
  krb5_boolean allow_rc4;
  krb5_boolean ignore_acceptor_hostname;
  krb5_boolean enforce_ok_as_delegate;
  enum dns_canonhost dns_canonicalize_hostname;
  krb5_trace_callback trace_callback;
  void * trace_callback_data;
  krb5_pre_send_fn kdc_send_hook;
  void * kdc_send_hook_data;
  krb5_post_recv_fn kdc_recv_hook;
  void * kdc_recv_hook_data;
  struct plugin_interface plugins[13];
  char * plugin_base_dir;
};

c_struct _krb5_kt_ops {
  krb5_magic magic;
  char * prefix;
  krb5_error_code (*resolve)(krb5_context, const char *, krb5_keytab *);
  krb5_error_code (*get_name)(krb5_context, krb5_keytab, char *, unsigned int);
  krb5_error_code (*close)(krb5_context, krb5_keytab);
  krb5_error_code (*get)(krb5_context, krb5_keytab, krb5_const_principal, krb5_kvno, krb5_enctype, krb5_keytab_entry *);
  krb5_error_code (*start_seq_get)(krb5_context, krb5_keytab, krb5_kt_cursor *);
  krb5_error_code (*get_next)(krb5_context, krb5_keytab, krb5_keytab_entry *, krb5_kt_cursor *);
  krb5_error_code (*end_get)(krb5_context, krb5_keytab, krb5_kt_cursor *);
  krb5_error_code (*add)(krb5_context, krb5_keytab, krb5_keytab_entry *);
  krb5_error_code (*remove)(krb5_context, krb5_keytab, krb5_keytab_entry *);
};

c_struct _krb5_kt {
  krb5_magic magic;
  const struct _krb5_kt_ops * ops;
  krb5_pointer data;
};

c_fn static inline int data_eq(krb5_data d1, krb5_data d2) {
  return (d1.length == d2.length && (d1.length == 0 || !memcmp(d1.data, d2.data, d1.length)));
}

c_fn static inline int data_eq_string(krb5_data d, const char * s) {
  return (d.length == strlen(s) && (d.length == 0 || !memcmp(d.data, s, d.length)));
}

c_fn static inline krb5_data make_data(void * data, unsigned int len) {
  krb5_data d;
  d.magic = (-1760647422L);
  d.data = (char *)data;
  d.length = len;
  return d;
}

c_fn static inline krb5_data empty_data(void) {
  return make_data(((void *)0), 0);
}

c_fn static inline krb5_data string2data(char * str) {
  return make_data(str, strlen(str));
}

c_fn static inline krb5_error_code alloc_data(krb5_data * data, unsigned int len) {
  char * ptr = (char *)calloc((len > 0) ? len : 1, 1);
  if (ptr == ((void *)0))
    return 12;
  data->magic = (-1760647422L);
  data->data = ptr;
  data->length = len;
  return 0;
}

c_fn static inline int authdata_eq(krb5_authdata a1, krb5_authdata a2) {
  return (a1.ad_type == a2.ad_type && a1.length == a2.length && (a1.length == 0 || !memcmp(a1.contents, a2.contents, a1.length)));
}

c_fn static inline void * k5calloc(size_t nmemb, size_t size, krb5_error_code * code) {
  void * ptr;
  ptr = calloc(nmemb ? nmemb : 1, size ? size : 1);
  *code = (ptr == ((void *)0)) ? 12 : 0;
  return ptr;
}

c_fn static inline void * k5alloc(size_t size, krb5_error_code * code) {
  return k5calloc(1, size, code);
}

c_fn static inline void * k5memdup(const void * in, size_t len, krb5_error_code * code) {
  void * ptr = k5alloc(len, code);
  if (ptr != ((void *)0) && len > 0)
    memcpy(ptr, in, len);
  return ptr;
}

c_fn static inline void * k5memdup0(const void * in, size_t len, krb5_error_code * code) {
  void * ptr = k5alloc(len + 1, code);
  if (ptr != ((void *)0) && len > 0)
    memcpy(ptr, in, len);
  return ptr;
}

c_fn static inline void k5memcpy(void * dest, const void * src, size_t len) {
  if (len > 0)
    memcpy(dest, src, len);
}

c_fn static inline void k5memmove(void * dest, const void * src, size_t len) {
  if (len > 0)
    memmove(dest, src, len);
}

c_fn static inline time_t ts2tt(krb5_timestamp timestamp) {
  return (time_t)(uint32_t)timestamp;
}

c_fn static inline krb5_deltat ts_delta(krb5_timestamp a, krb5_timestamp b) {
  return (krb5_deltat)((uint32_t)a - (uint32_t)b);
}

c_fn static inline uint32_t ts_interval(krb5_timestamp start, krb5_timestamp end) {
  if ((uint32_t)start > (uint32_t)end)
    return 0;
  return (uint32_t)end - (uint32_t)start;
}

c_fn static inline krb5_timestamp ts_incr(krb5_timestamp ts, krb5_deltat delta) {
  return (krb5_timestamp)((uint32_t)ts + (uint32_t)delta);
}

c_fn static inline krb5_boolean ts_after(krb5_timestamp a, krb5_timestamp b) {
  return (uint32_t)a > (uint32_t)b;
}

c_fn static inline krb5_boolean ts_within(krb5_timestamp a, krb5_timestamp b, krb5_deltat d) {
  return !ts_after(a, ts_incr(b, d)) && !ts_after(b, ts_incr(a, d));
}

c_fwd struct gss_name_struct;

c_typedef struct gss_name_struct * gss_name_t;

c_fwd struct gss_cred_id_struct;

c_typedef struct gss_cred_id_struct * gss_cred_id_t;

c_fwd struct gss_ctx_id_struct;

c_typedef struct gss_ctx_id_struct * gss_ctx_id_t;

c_typedef uint32_t gss_uint32;

c_typedef gss_uint32 OM_uint32;

c_struct gss_OID_desc_struct {
  OM_uint32 length;
  void * elements;
};

c_typedef struct gss_OID_desc_struct gss_OID_desc;

c_typedef struct gss_OID_desc_struct * gss_OID;

c_struct gss_OID_set_desc_struct {
  size_t count;
  gss_OID elements;
};

c_typedef struct gss_OID_set_desc_struct gss_OID_set_desc;

c_typedef struct gss_OID_set_desc_struct * gss_OID_set;

c_struct gss_buffer_desc_struct {
  size_t length;
  void * value;
};

c_typedef struct gss_buffer_desc_struct gss_buffer_desc;

c_typedef struct gss_buffer_desc_struct * gss_buffer_t;

c_struct gss_channel_bindings_struct {
  OM_uint32 initiator_addrtype;
  gss_buffer_desc initiator_address;
  OM_uint32 acceptor_addrtype;
  gss_buffer_desc acceptor_address;
  gss_buffer_desc application_data;
};

c_typedef struct gss_channel_bindings_struct * gss_channel_bindings_t;

c_typedef OM_uint32 gss_qop_t;

c_typedef int gss_cred_usage_t;

c_global extern gss_OID GSS_C_NT_USER_NAME;

c_proto OM_uint32 gss_release_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 gss_create_empty_oid_set(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 gss_add_oid_set_member(OM_uint32 * arg0, gss_OID arg1, gss_OID_set * arg2);

c_typedef const gss_buffer_desc * gss_const_buffer_t;

c_typedef const gss_OID_desc * gss_const_OID;

c_global extern gss_const_OID GSS_C_MA_MECH_CONCRETE;

c_global extern gss_const_OID GSS_C_MA_DEPRECATED;

c_global extern gss_const_OID GSS_C_MA_NOT_DFLT_MECH;

c_global extern gss_const_OID GSS_C_MA_ITOK_FRAMED;

c_global extern gss_const_OID GSS_C_MA_AUTH_INIT;

c_global extern gss_const_OID GSS_C_MA_AUTH_TARG;

c_global extern gss_const_OID GSS_C_MA_AUTH_INIT_INIT;

c_global extern gss_const_OID GSS_C_MA_DELEG_CRED;

c_global extern gss_const_OID GSS_C_MA_INTEG_PROT;

c_global extern gss_const_OID GSS_C_MA_CONF_PROT;

c_global extern gss_const_OID GSS_C_MA_MIC;

c_global extern gss_const_OID GSS_C_MA_WRAP;

c_global extern gss_const_OID GSS_C_MA_PROT_READY;

c_global extern gss_const_OID GSS_C_MA_REPLAY_DET;

c_global extern gss_const_OID GSS_C_MA_OOS_DET;

c_global extern gss_const_OID GSS_C_MA_CBINDINGS;

c_global extern gss_const_OID GSS_C_MA_CTX_TRANS;

c_struct gss_buffer_set_desc_struct {
  size_t count;
  gss_buffer_desc * elements;
};

c_typedef struct gss_buffer_set_desc_struct * gss_buffer_set_t;

c_struct gss_iov_buffer_desc_struct {
  OM_uint32 type;
  gss_buffer_desc buffer;
};

c_typedef struct gss_iov_buffer_desc_struct gss_iov_buffer_desc;

c_fwd struct gss_any;

c_typedef struct gss_any * gss_any_t;

c_struct gss_key_value_element_struct {
  const char * key;
  const char * value;
};

c_typedef struct gss_key_value_element_struct gss_key_value_element_desc;

c_struct gss_key_value_set_struct {
  OM_uint32 count;
  gss_key_value_element_desc * elements;
};

c_typedef struct gss_key_value_set_struct gss_key_value_set_desc;

c_typedef const gss_key_value_set_desc * gss_const_key_value_set_t;

c_fn static inline void gssalloc_free(void * value) {
  free(value);
}

c_fn static inline void * gssalloc_malloc(size_t size) {
  return malloc(size);
}

c_fn static inline void * gssalloc_calloc(size_t count, size_t size) {
  return calloc(count, size);
}

c_fn static inline void * gssalloc_realloc(void * value, size_t size) {
  return realloc(value, size);
}

c_fn static inline char * gssalloc_strdup(const char * str) {
  size_t size = strlen(str) + 1;
  char * copy = gssalloc_malloc(size);
  if (copy) {
    memcpy(copy, str, size);
    copy[size - 1] = '\x00';
  }
  return copy;
}

c_struct k5input {
  const unsigned char * ptr;
  size_t len;
  int32_t status;
};

c_fn static inline void k5_input_init(struct k5input * in, const void * ptr, size_t len) {
  in->ptr = ptr;
  in->len = len;
  in->status = 0;
}

c_fn static inline void k5_input_set_status(struct k5input * in, int32_t status) {
  if (!in->status)
    in->status = status;
}

c_fn static inline const unsigned char * k5_input_get_bytes(struct k5input * in, size_t len) {
  if (in->len < len)
    k5_input_set_status(in, 22);
  if (in->status)
    return ((void *)0);
  in->len -= len;
  in->ptr += len;
  return in->ptr - len;
}

c_fn static inline unsigned char k5_input_get_byte(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 1);
  return (ptr == ((void *)0)) ? '\x00' : *ptr;
}

c_fn static inline uint16_t k5_input_get_uint16_be(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 2);
  return (ptr == ((void *)0)) ? 0 : load_16_be(ptr);
}

c_fn static inline uint16_t k5_input_get_uint16_le(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 2);
  return (ptr == ((void *)0)) ? 0 : load_16_le(ptr);
}

c_fn static inline uint16_t k5_input_get_uint16_n(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 2);
  return (ptr == ((void *)0)) ? 0 : load_16_n(ptr);
}

c_fn static inline uint32_t k5_input_get_uint32_be(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 4);
  return (ptr == ((void *)0)) ? 0 : load_32_be(ptr);
}

c_fn static inline uint32_t k5_input_get_uint32_le(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 4);
  return (ptr == ((void *)0)) ? 0 : load_32_le(ptr);
}

c_fn static inline uint32_t k5_input_get_uint32_n(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 4);
  return (ptr == ((void *)0)) ? 0 : load_32_n(ptr);
}

c_fn static inline uint64_t k5_input_get_uint64_be(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 8);
  return (ptr == ((void *)0)) ? 0 : load_64_be(ptr);
}

c_fn static inline uint64_t k5_input_get_uint64_le(struct k5input * in) {
  const unsigned char * ptr = k5_input_get_bytes(in, 8);
  return (ptr == ((void *)0)) ? 0 : load_64_le(ptr);
}

c_fwd struct g_seqnum_state_st;

c_typedef struct g_seqnum_state_st * g_seqnum_state;

c_proto int gssint_g_make_string_buffer(const char * str, gss_buffer_t buffer);

c_fn static inline OM_uint32 k5buf_to_gss(OM_uint32 * minor, struct k5buf * input_k5buf, gss_buffer_t output_buffer) {
  OM_uint32 status = 0;
  if (k5_buf_status(input_k5buf) != 0) {
    *minor = 12;
    return (((OM_uint32)13UL) << 16);
  }
  output_buffer->length = input_k5buf->len;
  output_buffer->value = input_k5buf->data;
  memset(input_k5buf, 0, (sizeof((*input_k5buf))));
  return status;
}

c_global extern const gss_OID GSS_KRB5_NT_PRINCIPAL_NAME;

c_global extern const gss_OID GSS_KRB5_NT_ENTERPRISE_NAME;

c_global extern const gss_OID GSS_KRB5_NT_X509_CERT;

c_global extern const gss_OID gss_mech_krb5;

c_global extern const gss_OID gss_mech_krb5_old;

c_global extern const gss_OID gss_mech_krb5_wrong;

c_global extern const gss_OID gss_mech_iakerb;

c_global extern const gss_OID_set gss_mech_set_krb5;

c_global extern const gss_OID_set gss_mech_set_krb5_old;

c_global extern const gss_OID_set gss_mech_set_krb5_both;

c_global extern const gss_OID gss_nt_krb5_name;

c_global extern const gss_OID gss_nt_krb5_principal;

c_global extern const gss_OID_desc krb5_gss_oid_array[];

c_global extern const gss_OID GSS_KRB5_CRED_NO_CI_FLAGS_X;

c_global extern const gss_OID GSS_KRB5_GET_CRED_IMPERSONATOR;

c_global extern const struct error_table et_k5g_error_table;

c_global extern const gss_OID_set kg_all_mechs;

c_struct _krb5_gss_name_rec {
  krb5_principal princ;
  char * service;
  char * host;
  int is_cert;
  k5_mutex_t lock;
  krb5_authdata_context ad_context;
};

c_typedef struct _krb5_gss_name_rec * krb5_gss_name_t;

c_struct _krb5_gss_cred_id_rec {
  k5_mutex_t lock;
  gss_cred_usage_t usage;
  krb5_gss_name_t name;
  krb5_principal acceptor_mprinc;
  krb5_principal impersonator;
  unsigned int default_identity : 1;
  unsigned int iakerb_mech : 1;
  unsigned int destroy_ccache : 1;
  unsigned int suppress_ci_flags : 1;
  krb5_keytab keytab;
  krb5_rcache rcache;
  krb5_ccache ccache;
  krb5_keytab client_keytab;
  krb5_boolean have_tgt;
  krb5_timestamp expire;
  krb5_timestamp refresh_time;
  krb5_enctype * req_enctypes;
  char * password;
};

c_typedef struct _krb5_gss_cred_id_rec * krb5_gss_cred_id_t;

c_struct _krb5_gss_ctx_id_rec {
  krb5_magic magic;
  unsigned int initiate : 1;
  unsigned int established : 1;
  unsigned int have_acceptor_subkey : 1;
  unsigned int seed_init : 1;
  unsigned int terminated : 1;
  OM_uint32 gss_flags;
  unsigned char seed[16];
  krb5_gss_name_t here;
  krb5_gss_name_t there;
  krb5_key subkey;
  int signalg;
  size_t cksum_size;
  int sealalg;
  krb5_key enc;
  krb5_key seq;
  krb5_ticket_times krb_times;
  krb5_flags krb_flags;
  uint64_t seq_send;
  uint64_t seq_recv;
  g_seqnum_state seqstate;
  krb5_context k5_context;
  krb5_auth_context auth_context;
  gss_OID_desc * mech_used;
  int proto;
  krb5_cksumtype cksumtype;
  krb5_key acceptor_subkey;
  krb5_cksumtype acceptor_subkey_cksumtype;
  int cred_rcache;
  krb5_authdata * * authdata;
};

c_typedef struct _krb5_gss_ctx_id_rec krb5_gss_ctx_id_rec;

c_global extern k5_mutex_t gssint_krb5_keytab_lock;

c_proto OM_uint32 kg_get_defcred(OM_uint32 * minor_status, gss_cred_id_t * cred);

c_proto OM_uint32 kg_sync_ccache_name(krb5_context context, OM_uint32 * minor_status);

c_proto OM_uint32 kg_caller_provided_ccache_name(OM_uint32 * minor_status, int * out_caller_provided_name);

c_proto OM_uint32 kg_get_ccache_name(OM_uint32 * minor_status, char * * out_name);

c_proto OM_uint32 kg_set_ccache_name(OM_uint32 * minor_status, const char * name);

c_proto OM_uint32 krb5_gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 iakerb_gss_acquire_cred(OM_uint32 * arg0, gss_name_t arg1, OM_uint32 arg2, gss_OID_set arg3, gss_cred_usage_t arg4, gss_cred_id_t * arg5, gss_OID_set * arg6, OM_uint32 * arg7);

c_proto OM_uint32 krb5_gss_acquire_cred_with_password(OM_uint32 * minor_status, const gss_name_t desired_name, const gss_buffer_t password, OM_uint32 time_req, const gss_OID_set desired_mechs, int cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec);

c_proto OM_uint32 iakerb_gss_acquire_cred_with_password(OM_uint32 * minor_status, const gss_name_t desired_name, const gss_buffer_t password, OM_uint32 time_req, const gss_OID_set desired_mechs, int cred_usage, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec);

c_proto OM_uint32 iakerb_gss_acquire_cred_from(OM_uint32 * minor_status, const gss_name_t desired_name, OM_uint32 time_req, const gss_OID_set desired_mechs, gss_cred_usage_t cred_usage, gss_const_key_value_set_t cred_store, gss_cred_id_t * output_cred_handle, gss_OID_set * actual_mechs, OM_uint32 * time_rec);

c_proto OM_uint32 krb5_gss_release_cred(OM_uint32 * arg0, gss_cred_id_t * arg1);

c_proto OM_uint32 krb5_gss_init_sec_context(OM_uint32 * arg0, gss_cred_id_t arg1, gss_ctx_id_t * arg2, gss_name_t arg3, gss_OID arg4, OM_uint32 arg5, OM_uint32 arg6, gss_channel_bindings_t arg7, gss_buffer_t arg8, gss_OID * arg9, gss_buffer_t arg10, OM_uint32 * arg11, OM_uint32 * arg12);

c_proto OM_uint32 krb5_gss_accept_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_cred_id_t arg2, gss_buffer_t arg3, gss_channel_bindings_t arg4, gss_name_t * arg5, gss_OID * arg6, gss_buffer_t arg7, OM_uint32 * arg8, OM_uint32 * arg9, gss_cred_id_t * arg10);

c_proto OM_uint32 krb5_gss_inquire_sec_context_by_oid(OM_uint32 * arg0, const gss_ctx_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 krb5_gss_set_sec_context_option(OM_uint32 * arg0, gss_ctx_id_t * arg1, const gss_OID arg2, const gss_buffer_t arg3);

c_proto OM_uint32 krb5_gss_process_context_token(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 krb5_gss_delete_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 krb5_gss_context_time(OM_uint32 * arg0, gss_ctx_id_t arg1, OM_uint32 * arg2);

c_proto OM_uint32 krb5_gss_display_status(OM_uint32 * arg0, OM_uint32 arg1, int arg2, gss_OID arg3, OM_uint32 * arg4, gss_buffer_t arg5);

c_proto OM_uint32 krb5_gss_indicate_mechs(OM_uint32 * arg0, gss_OID_set * arg1);

c_proto OM_uint32 krb5_gss_compare_name(OM_uint32 * arg0, gss_name_t arg1, gss_name_t arg2, int * arg3);

c_proto OM_uint32 krb5_gss_display_name(OM_uint32 * arg0, gss_name_t arg1, gss_buffer_t arg2, gss_OID * arg3);

c_proto OM_uint32 krb5_gss_import_name(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID arg2, gss_name_t * arg3);

c_proto OM_uint32 iakerb_gss_import_name(OM_uint32 * arg0, gss_buffer_t arg1, gss_OID arg2, gss_name_t * arg3);

c_proto OM_uint32 krb5_gss_release_name(OM_uint32 * arg0, gss_name_t * arg1);

c_proto OM_uint32 krb5_gss_inquire_cred(OM_uint32 * arg0, gss_cred_id_t arg1, gss_name_t * arg2, OM_uint32 * arg3, gss_cred_usage_t * arg4, gss_OID_set * arg5);

c_proto OM_uint32 krb5_gss_inquire_context(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_name_t * arg2, gss_name_t * arg3, OM_uint32 * arg4, gss_OID * arg5, OM_uint32 * arg6, int * arg7, int * arg8);

c_proto OM_uint32 krb5_gss_get_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_buffer_t arg3, gss_buffer_t arg4);

c_proto OM_uint32 krb5_gss_get_mic_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 krb5_gss_get_mic_iov_length(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 krb5_gss_verify_mic(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, gss_qop_t * arg4);

c_proto OM_uint32 krb5_gss_verify_mic_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_qop_t * arg2, gss_iov_buffer_desc * arg3, int arg4);

c_proto OM_uint32 krb5_gss_wrap(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, gss_buffer_t arg4, int * arg5, gss_buffer_t arg6);

c_proto OM_uint32 krb5_gss_wrap_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, int * arg4, gss_iov_buffer_desc * arg5, int arg6);

c_proto OM_uint32 krb5_gss_wrap_iov_length(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, int * arg4, gss_iov_buffer_desc * arg5, int arg6);

c_proto OM_uint32 krb5_gss_unwrap(OM_uint32 * arg0, gss_ctx_id_t arg1, gss_buffer_t arg2, gss_buffer_t arg3, int * arg4, gss_qop_t * arg5);

c_proto OM_uint32 krb5_gss_unwrap_iov(OM_uint32 * arg0, gss_ctx_id_t arg1, int * arg2, gss_qop_t * arg3, gss_iov_buffer_desc * arg4, int arg5);

c_proto OM_uint32 krb5_gss_wrap_size_limit(OM_uint32 * arg0, gss_ctx_id_t arg1, int arg2, gss_qop_t arg3, OM_uint32 arg4, OM_uint32 * arg5);

c_proto OM_uint32 krb5_gss_inquire_cred_by_mech(OM_uint32 * arg0, gss_cred_id_t arg1, gss_OID arg2, gss_name_t * arg3, OM_uint32 * arg4, OM_uint32 * arg5, gss_cred_usage_t * arg6);

c_proto OM_uint32 krb5_gss_export_sec_context(OM_uint32 * arg0, gss_ctx_id_t * arg1, gss_buffer_t arg2);

c_proto OM_uint32 krb5_gss_import_sec_context(OM_uint32 * arg0, gss_buffer_t arg1, gss_ctx_id_t * arg2);

c_proto OM_uint32 krb5_gss_internal_release_oid(OM_uint32 * arg0, gss_OID * arg1);

c_proto OM_uint32 krb5_gss_inquire_names_for_mech(OM_uint32 * arg0, gss_OID arg1, gss_OID_set * arg2);

c_proto OM_uint32 krb5_gss_export_name(OM_uint32 * arg0, const gss_name_t arg1, gss_buffer_t arg2);

c_proto OM_uint32 krb5_gss_duplicate_name(OM_uint32 * arg0, const gss_name_t arg1, gss_name_t * arg2);

c_proto OM_uint32 krb5_gss_validate_cred(OM_uint32 * arg0, gss_cred_id_t arg1);

c_proto OM_uint32 krb5_gss_acquire_cred_impersonate_name(OM_uint32 * arg0, const gss_cred_id_t arg1, const gss_name_t arg2, OM_uint32 arg3, const gss_OID_set arg4, gss_cred_usage_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_proto OM_uint32 krb5_gss_inquire_name(OM_uint32 * minor_status, gss_name_t name, int * name_is_MN, gss_OID * MN_mech, gss_buffer_set_t * attrs);

c_proto OM_uint32 krb5_gss_get_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr, int * authenticated, int * complete, gss_buffer_t value, gss_buffer_t display_value, int * more);

c_proto OM_uint32 krb5_gss_set_name_attribute(OM_uint32 * minor_status, gss_name_t name, int complete, gss_buffer_t attr, gss_buffer_t value);

c_proto OM_uint32 krb5_gss_delete_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr);

c_proto OM_uint32 krb5_gss_export_name_composite(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t exp_composite_name);

c_proto OM_uint32 krb5_gss_map_name_to_any(OM_uint32 * minor_status, gss_name_t name, int authenticated, gss_buffer_t type_id, gss_any_t * output);

c_proto OM_uint32 krb5_gss_release_any_name_mapping(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t type_id, gss_any_t * input);

c_proto OM_uint32 krb5_gss_pseudo_random(OM_uint32 * minor_status, gss_ctx_id_t context, int prf_key, const gss_buffer_t prf_in, ssize_t desired_output_len, gss_buffer_t prf_out);

c_proto OM_uint32 krb5_gss_store_cred(OM_uint32 * minor_status, gss_cred_id_t input_cred_handle, gss_cred_usage_t cred_usage, const gss_OID desired_mech, OM_uint32 overwrite_cred, OM_uint32 default_cred, gss_OID_set * elements_stored, gss_cred_usage_t * cred_usage_stored);

c_proto OM_uint32 gss_krb5int_get_tkt_flags(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_OID desired_object, gss_buffer_set_t * data_set);

c_proto OM_uint32 gss_krb5int_copy_ccache(OM_uint32 * minor_status, gss_cred_id_t * cred_handle, const gss_OID desired_oid, const gss_buffer_t value);

c_proto OM_uint32 gss_krb5int_ccache_name(OM_uint32 * minor_status, const gss_OID arg1, const gss_OID arg2, const gss_buffer_t arg3);

c_proto OM_uint32 gss_krb5int_inq_sspi_session_key(OM_uint32 * arg0, const gss_ctx_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 gss_krb5int_inq_odbc_session_key(OM_uint32 * arg0, const gss_ctx_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 gss_krb5int_set_allowable_enctypes(OM_uint32 * minor_status, gss_cred_id_t * cred, const gss_OID desired_oid, const gss_buffer_t value);

c_proto OM_uint32 gss_krb5int_export_lucid_sec_context(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_OID desired_object, gss_buffer_set_t * data_set);

c_proto OM_uint32 gss_krb5int_free_lucid_sec_context(OM_uint32 * arg0, const gss_OID arg1, const gss_OID arg2, gss_buffer_t arg3);

c_global extern k5_mutex_t kg_kdc_flag_mutex;

c_proto krb5_error_code krb5_gss_init_context(krb5_context * ctxp);

c_proto OM_uint32 krb5int_gss_use_kdc_context(OM_uint32 * arg0, const gss_OID arg1, const gss_OID arg2, gss_buffer_t arg3);

c_proto OM_uint32 gss_krb5int_register_acceptor_identity(OM_uint32 * arg0, const gss_OID arg1, const gss_OID arg2, gss_buffer_t arg3);

c_proto OM_uint32 gss_krb5int_extract_authz_data_from_sec_context(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_OID desired_object, gss_buffer_set_t * ad_data);

c_proto OM_uint32 gss_krb5int_set_cred_rcache(OM_uint32 * arg0, gss_cred_id_t * arg1, const gss_OID arg2, const gss_buffer_t arg3);

c_proto OM_uint32 gss_krb5int_extract_authtime_from_sec_context(OM_uint32 * arg0, const gss_ctx_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 gss_krb5int_sec_context_sasl_ssf(OM_uint32 * arg0, const gss_ctx_id_t arg1, const gss_OID arg2, gss_buffer_set_t * arg3);

c_proto OM_uint32 gss_krb5int_import_cred(OM_uint32 * minor_status, gss_cred_id_t * cred, const gss_OID desired_oid, const gss_buffer_t value);

c_proto int gss_krb5int_lib_init(void);

c_proto void gss_krb5int_lib_fini(void);

c_proto OM_uint32 gss_krb5int_initialize_library(void);

c_proto extern void krb5_gss_delete_error_info(void * p);

c_proto OM_uint32 iakerb_gss_init_sec_context(OM_uint32 * minor_status, gss_cred_id_t claimant_cred_handle, gss_ctx_id_t * context_handle, gss_name_t target_name, gss_OID mech_type, OM_uint32 req_flags, OM_uint32 time_req, gss_channel_bindings_t input_chan_bindings, gss_buffer_t input_token, gss_OID * actual_mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec);

c_proto OM_uint32 iakerb_gss_accept_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handler, gss_cred_id_t verifier_cred_handle, gss_buffer_t input_token, gss_channel_bindings_t input_chan_bindings, gss_name_t * src_name, gss_OID * mech_type, gss_buffer_t output_token, OM_uint32 * ret_flags, OM_uint32 * time_rec, gss_cred_id_t * delegated_cred_handle);

c_proto OM_uint32 iakerb_gss_delete_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t output_token);

c_fn static inline krb5_error_code data_to_gss(krb5_data * input_k5data, gss_buffer_t output_buffer) {
  krb5_error_code code = 0;
  output_buffer->length = input_k5data->length;
  output_buffer->value = input_k5data->data;
  *input_k5data = empty_data();
  return code;
}

c_proto OM_uint32 krb5_gss_acquire_cred_from(OM_uint32 * arg0, const gss_name_t arg1, OM_uint32 arg2, const gss_OID_set arg3, gss_cred_usage_t arg4, gss_const_key_value_set_t arg5, gss_cred_id_t * arg6, gss_OID_set * arg7, OM_uint32 * arg8);

c_proto OM_uint32 krb5_gss_store_cred_into(OM_uint32 * arg0, gss_cred_id_t arg1, gss_cred_usage_t arg2, const gss_OID arg3, OM_uint32 arg4, OM_uint32 arg5, gss_const_key_value_set_t arg6, gss_OID_set * arg7, gss_cred_usage_t * arg8);

c_proto OM_uint32 krb5_gss_export_cred(OM_uint32 * minor_status, gss_cred_id_t cred_handle, gss_buffer_t token);

c_proto OM_uint32 krb5_gss_import_cred(OM_uint32 * minor_status, gss_buffer_t token, gss_cred_id_t * cred_handle);

c_proto OM_uint32 iakerb_gss_process_context_token(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_buffer_t token_buffer);

c_proto OM_uint32 iakerb_gss_context_time(OM_uint32 * minor_status, gss_ctx_id_t context_handle, OM_uint32 * time_rec);

c_proto OM_uint32 iakerb_gss_inquire_context(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_name_t * src_name, gss_name_t * targ_name, OM_uint32 * lifetime_rec, gss_OID * mech_type, OM_uint32 * ctx_flags, int * locally_initiated, int * opened);

c_proto OM_uint32 iakerb_gss_get_mic(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_buffer_t message_buffer, gss_buffer_t message_token);

c_proto OM_uint32 iakerb_gss_get_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_get_mic_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t qop_req, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_verify_mic(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t msg_buffer, gss_buffer_t token_buffer, gss_qop_t * qop_state);

c_proto OM_uint32 iakerb_gss_verify_mic_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_wrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, gss_buffer_t input_message_buffer, int * conf_state, gss_buffer_t output_message_buffer);

c_proto OM_uint32 iakerb_gss_wrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_wrap_iov_length(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, int * conf_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_unwrap(OM_uint32 * minor_status, gss_ctx_id_t context_handle, gss_buffer_t input_message_buffer, gss_buffer_t output_message_buffer, int * conf_state, gss_qop_t * qop_state);

c_proto OM_uint32 iakerb_gss_unwrap_iov(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int * conf_state, gss_qop_t * qop_state, gss_iov_buffer_desc * iov, int iov_count);

c_proto OM_uint32 iakerb_gss_wrap_size_limit(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int conf_req_flag, gss_qop_t qop_req, OM_uint32 req_output_size, OM_uint32 * max_input_size);

c_proto OM_uint32 iakerb_gss_export_sec_context(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, gss_buffer_t interprocess_token);

c_proto OM_uint32 iakerb_gss_import_sec_context(OM_uint32 * minor_status, const gss_buffer_t interprocess_token, gss_ctx_id_t * context_handle);

c_proto OM_uint32 iakerb_gss_inquire_sec_context_by_oid(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_OID desired_object, gss_buffer_set_t * data_set);

c_proto OM_uint32 iakerb_gss_set_sec_context_option(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, const gss_OID desired_object, const gss_buffer_t value);

c_proto OM_uint32 iakerb_gss_pseudo_random(OM_uint32 * minor_status, gss_ctx_id_t context_handle, int prf_key, const gss_buffer_t prf_in, ssize_t desired_output_len, gss_buffer_t prf_out);

c_proto OM_uint32 gss_krb5int_get_cred_impersonator(OM_uint32 * minor_status, const gss_cred_id_t cred_handle, const gss_OID desired_object, gss_buffer_set_t * data_set);

c_struct gss_name_struct {
  struct gss_name_struct * loopback;
  gss_OID name_type;
  gss_buffer_t external_name;
  gss_OID mech_type;
  gss_name_t mech_name;
};

c_struct gss_cred_id_struct {
  struct gss_cred_id_struct * loopback;
  int count;
  gss_OID mechs_array;
  gss_cred_id_t * cred_array;
};

c_proto int gssint_mechglue_initialize_library(void);

c_struct gss_config {
  gss_OID_desc mech_type;
  void * context;
  OM_uint32 (*gss_acquire_cred)(OM_uint32 *, gss_name_t, OM_uint32, gss_OID_set, int, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_release_cred)(OM_uint32 *, gss_cred_id_t *);
  OM_uint32 (*gss_init_sec_context)(OM_uint32 *, gss_cred_id_t, gss_ctx_id_t *, gss_name_t, gss_OID, OM_uint32, OM_uint32, gss_channel_bindings_t, gss_buffer_t, gss_OID *, gss_buffer_t, OM_uint32 *, OM_uint32 *);
  OM_uint32 (*gss_accept_sec_context)(OM_uint32 *, gss_ctx_id_t *, gss_cred_id_t, gss_buffer_t, gss_channel_bindings_t, gss_name_t *, gss_OID *, gss_buffer_t, OM_uint32 *, OM_uint32 *, gss_cred_id_t *);
  OM_uint32 (*gss_process_context_token)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t);
  OM_uint32 (*gss_delete_sec_context)(OM_uint32 *, gss_ctx_id_t *, gss_buffer_t);
  OM_uint32 (*gss_context_time)(OM_uint32 *, gss_ctx_id_t, OM_uint32 *);
  OM_uint32 (*gss_get_mic)(OM_uint32 *, gss_ctx_id_t, gss_qop_t, gss_buffer_t, gss_buffer_t);
  OM_uint32 (*gss_verify_mic)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t, gss_buffer_t, gss_qop_t *);
  OM_uint32 (*gss_wrap)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, gss_buffer_t, int *, gss_buffer_t);
  OM_uint32 (*gss_unwrap)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t, gss_buffer_t, int *, gss_qop_t *);
  OM_uint32 (*gss_display_status)(OM_uint32 *, OM_uint32, int, gss_OID, OM_uint32 *, gss_buffer_t);
  OM_uint32 (*gss_indicate_mechs)(OM_uint32 *, gss_OID_set *);
  OM_uint32 (*gss_compare_name)(OM_uint32 *, gss_name_t, gss_name_t, int *);
  OM_uint32 (*gss_display_name)(OM_uint32 *, gss_name_t, gss_buffer_t, gss_OID *);
  OM_uint32 (*gss_import_name)(OM_uint32 *, gss_buffer_t, gss_OID, gss_name_t *);
  OM_uint32 (*gss_release_name)(OM_uint32 *, gss_name_t *);
  OM_uint32 (*gss_inquire_cred)(OM_uint32 *, gss_cred_id_t, gss_name_t *, OM_uint32 *, int *, gss_OID_set *);
  OM_uint32 (*gss_add_cred)(OM_uint32 *, gss_cred_id_t, gss_name_t, gss_OID, gss_cred_usage_t, OM_uint32, OM_uint32, gss_cred_id_t *, gss_OID_set *, OM_uint32 *, OM_uint32 *);
  OM_uint32 (*gss_export_sec_context)(OM_uint32 *, gss_ctx_id_t *, gss_buffer_t);
  OM_uint32 (*gss_import_sec_context)(OM_uint32 *, gss_buffer_t, gss_ctx_id_t *);
  OM_uint32 (*gss_inquire_cred_by_mech)(OM_uint32 *, gss_cred_id_t, gss_OID, gss_name_t *, OM_uint32 *, OM_uint32 *, gss_cred_usage_t *);
  OM_uint32 (*gss_inquire_names_for_mech)(OM_uint32 *, gss_OID, gss_OID_set *);
  OM_uint32 (*gss_inquire_context)(OM_uint32 *, gss_ctx_id_t, gss_name_t *, gss_name_t *, OM_uint32 *, gss_OID *, OM_uint32 *, int *, int *);
  OM_uint32 (*gss_internal_release_oid)(OM_uint32 *, gss_OID *);
  OM_uint32 (*gss_wrap_size_limit)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, OM_uint32, OM_uint32 *);
  OM_uint32 (*gss_localname)(OM_uint32 *, const gss_name_t, gss_const_OID, gss_buffer_t);
  OM_uint32 (*gssspi_authorize_localname)(OM_uint32 *, const gss_name_t, gss_const_buffer_t, gss_const_OID);
  OM_uint32 (*gss_export_name)(OM_uint32 *, const gss_name_t, gss_buffer_t);
  OM_uint32 (*gss_duplicate_name)(OM_uint32 *, const gss_name_t, gss_name_t *);
  OM_uint32 (*gss_store_cred)(OM_uint32 *, const gss_cred_id_t, gss_cred_usage_t, const gss_OID, OM_uint32, OM_uint32, gss_OID_set *, gss_cred_usage_t *);
  OM_uint32 (*gss_inquire_sec_context_by_oid)(OM_uint32 *, const gss_ctx_id_t, const gss_OID, gss_buffer_set_t *);
  OM_uint32 (*gss_inquire_cred_by_oid)(OM_uint32 *, const gss_cred_id_t, const gss_OID, gss_buffer_set_t *);
  OM_uint32 (*gss_set_sec_context_option)(OM_uint32 *, gss_ctx_id_t *, const gss_OID, const gss_buffer_t);
  OM_uint32 (*gssspi_set_cred_option)(OM_uint32 *, gss_cred_id_t *, const gss_OID, const gss_buffer_t);
  OM_uint32 (*gssspi_mech_invoke)(OM_uint32 *, const gss_OID, const gss_OID, gss_buffer_t);
  OM_uint32 (*gss_wrap_aead)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, gss_buffer_t, gss_buffer_t, int *, gss_buffer_t);
  OM_uint32 (*gss_unwrap_aead)(OM_uint32 *, gss_ctx_id_t, gss_buffer_t, gss_buffer_t, gss_buffer_t, int *, gss_qop_t *);
  OM_uint32 (*gss_wrap_iov)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, int *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_unwrap_iov)(OM_uint32 *, gss_ctx_id_t, int *, gss_qop_t *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_wrap_iov_length)(OM_uint32 *, gss_ctx_id_t, int, gss_qop_t, int *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_complete_auth_token)(OM_uint32 *, const gss_ctx_id_t, gss_buffer_t);
  OM_uint32 (*gss_acquire_cred_impersonate_name)(OM_uint32 *, const gss_cred_id_t, const gss_name_t, OM_uint32, const gss_OID_set, gss_cred_usage_t, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_add_cred_impersonate_name)(OM_uint32 *, gss_cred_id_t, const gss_cred_id_t, const gss_name_t, const gss_OID, gss_cred_usage_t, OM_uint32, OM_uint32, gss_cred_id_t *, gss_OID_set *, OM_uint32 *, OM_uint32 *);
  OM_uint32 (*gss_display_name_ext)(OM_uint32 *, gss_name_t, gss_OID, gss_buffer_t);
  OM_uint32 (*gss_inquire_name)(OM_uint32 *, gss_name_t, int *, gss_OID *, gss_buffer_set_t *);
  OM_uint32 (*gss_get_name_attribute)(OM_uint32 *, gss_name_t, gss_buffer_t, int *, int *, gss_buffer_t, gss_buffer_t, int *);
  OM_uint32 (*gss_set_name_attribute)(OM_uint32 *, gss_name_t, int, gss_buffer_t, gss_buffer_t);
  OM_uint32 (*gss_delete_name_attribute)(OM_uint32 *, gss_name_t, gss_buffer_t);
  OM_uint32 (*gss_export_name_composite)(OM_uint32 *, gss_name_t, gss_buffer_t);
  OM_uint32 (*gss_map_name_to_any)(OM_uint32 *, gss_name_t, int, gss_buffer_t, gss_any_t *);
  OM_uint32 (*gss_release_any_name_mapping)(OM_uint32 *, gss_name_t, gss_buffer_t, gss_any_t *);
  OM_uint32 (*gss_pseudo_random)(OM_uint32 *, gss_ctx_id_t, int, const gss_buffer_t, ssize_t, gss_buffer_t);
  OM_uint32 (*gss_set_neg_mechs)(OM_uint32 *, gss_cred_id_t, const gss_OID_set);
  OM_uint32 (*gss_inquire_saslname_for_mech)(OM_uint32 *, const gss_OID, gss_buffer_t, gss_buffer_t, gss_buffer_t);
  OM_uint32 (*gss_inquire_mech_for_saslname)(OM_uint32 *, const gss_buffer_t, gss_OID *);
  OM_uint32 (*gss_inquire_attrs_for_mech)(OM_uint32 *, gss_const_OID, gss_OID_set *, gss_OID_set *);
  OM_uint32 (*gss_acquire_cred_from)(OM_uint32 *, gss_name_t, OM_uint32, gss_OID_set, gss_cred_usage_t, gss_const_key_value_set_t, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_store_cred_into)(OM_uint32 *, gss_cred_id_t, gss_cred_usage_t, gss_OID, OM_uint32, OM_uint32, gss_const_key_value_set_t, gss_OID_set *, gss_cred_usage_t *);
  OM_uint32 (*gssspi_acquire_cred_with_password)(OM_uint32 *, const gss_name_t, const gss_buffer_t, OM_uint32, const gss_OID_set, int, gss_cred_id_t *, gss_OID_set *, OM_uint32 *);
  OM_uint32 (*gss_export_cred)(OM_uint32 *, gss_cred_id_t, gss_buffer_t);
  OM_uint32 (*gss_import_cred)(OM_uint32 *, gss_buffer_t, gss_cred_id_t *);
  OM_uint32 (*gssspi_import_sec_context_by_mech)(OM_uint32 *, gss_OID, gss_buffer_t, gss_ctx_id_t *);
  OM_uint32 (*gssspi_import_name_by_mech)(OM_uint32 *, gss_OID, gss_buffer_t, gss_OID, gss_name_t *);
  OM_uint32 (*gssspi_import_cred_by_mech)(OM_uint32 *, gss_OID, gss_buffer_t, gss_cred_id_t *);
  OM_uint32 (*gss_get_mic_iov)(OM_uint32 *, gss_ctx_id_t, gss_qop_t, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_verify_mic_iov)(OM_uint32 *, gss_ctx_id_t, gss_qop_t *, gss_iov_buffer_desc *, int);
  OM_uint32 (*gss_get_mic_iov_length)(OM_uint32 *, gss_ctx_id_t, gss_qop_t, gss_iov_buffer_desc *, int);
  OM_uint32 (*gssspi_query_meta_data)(OM_uint32 *, gss_const_OID, gss_cred_id_t, gss_ctx_id_t *, const gss_name_t, OM_uint32, gss_buffer_t);
  OM_uint32 (*gssspi_exchange_meta_data)(OM_uint32 *, gss_const_OID, gss_cred_id_t, gss_ctx_id_t *, const gss_name_t, OM_uint32, gss_const_buffer_t);
  OM_uint32 (*gssspi_query_mechanism_info)(OM_uint32 *, gss_const_OID, unsigned char *);
};

c_typedef struct gss_config * gss_mechanism;

c_struct gss_mech_config {
  char * kmodName;
  char * uLibName;
  char * mechNameStr;
  char * optionStr;
  void * dl_handle;
  gss_OID mech_type;
  gss_mechanism mech;
  int priority;
  int freeMech;
  int is_interposer;
  gss_OID int_mech_type;
  gss_mechanism int_mech;
  struct gss_mech_config * next;
};

c_typedef struct gss_mech_config * gss_mech_info;

c_proto int gssint_register_mechinfo(gss_mech_info template);

c_global const gss_OID_desc krb5_gss_oid_array[12] = {
  { 9, __c_bytes "2a864886f712010202" }, { 5, "+\x05\x01\x05\x02" }, { 9, __c_bytes "2a864882f712010202" }, { 6, "+\x06\x01\x05\x02\x05" }, { 9, __c_bytes "2a864886f712010203" }, { 10, __c_bytes "2a864886f71201020201" }, { 10, __c_bytes "2a864886f71201020202" }, { 6, __c_bytes "2a85702b0d1d" },
  { 11, __c_bytes "2a864886f712010202050e" }, { 10, __c_bytes "2a864886f71201020206" }, { 10, __c_bytes "2a864886f71201020207" }, { 0, 0 }
};

c_global const gss_OID gss_mech_krb5 = &((gss_OID)krb5_gss_oid_array)[0];

c_global const gss_OID gss_mech_krb5_old = &((gss_OID)krb5_gss_oid_array)[1];

c_global const gss_OID gss_mech_krb5_wrong = &((gss_OID)krb5_gss_oid_array)[2];

c_global const gss_OID gss_mech_iakerb = &((gss_OID)krb5_gss_oid_array)[3];

c_global const gss_OID gss_nt_krb5_name = &((gss_OID)krb5_gss_oid_array)[5];

c_global const gss_OID gss_nt_krb5_principal = &((gss_OID)krb5_gss_oid_array)[6];

c_global const gss_OID GSS_KRB5_NT_PRINCIPAL_NAME = &((gss_OID)krb5_gss_oid_array)[5];

c_global const gss_OID GSS_KRB5_CRED_NO_CI_FLAGS_X = &((gss_OID)krb5_gss_oid_array)[7];

c_global const gss_OID GSS_KRB5_GET_CRED_IMPERSONATOR = &((gss_OID)krb5_gss_oid_array)[8];

c_global const gss_OID GSS_KRB5_NT_ENTERPRISE_NAME = &((gss_OID)krb5_gss_oid_array)[9];

c_global const gss_OID GSS_KRB5_NT_X509_CERT = &((gss_OID)krb5_gss_oid_array)[10];

c_global static const gss_OID_set_desc oidsets[4] = { { 1, &((gss_OID)krb5_gss_oid_array)[0] }, { 1, &((gss_OID)krb5_gss_oid_array)[1] }, { 3, &((gss_OID)krb5_gss_oid_array)[0] }, { 4, &((gss_OID)krb5_gss_oid_array)[0] } };

c_global const gss_OID_set gss_mech_set_krb5 = &((gss_OID_set)oidsets)[0];

c_global const gss_OID_set gss_mech_set_krb5_old = &((gss_OID_set)oidsets)[1];

c_global const gss_OID_set gss_mech_set_krb5_both = &((gss_OID_set)oidsets)[2];

c_global const gss_OID_set kg_all_mechs = &((gss_OID_set)oidsets)[3];

c_fn OM_uint32 kg_get_defcred(OM_uint32 * minor_status, gss_cred_id_t * cred) {
  OM_uint32 major;
  if ((major = krb5_gss_acquire_cred(minor_status, (gss_name_t)((void *)0), ((OM_uint32)4294967295UL), ((gss_OID_set)0), 1, cred, ((void *)0), ((void *)0))) && ((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
    return (major);
  }
  *minor_status = 0;
  return (0);
}

c_fn OM_uint32 kg_sync_ccache_name(krb5_context context, OM_uint32 * minor_status) {
  OM_uint32 err = 0;
  if (!err) {
    err = krb5_cc_set_default_name(context, (char *)krb5int_getspecific(K5_KEY_GSS_KRB5_CCACHE_NAME));
  }
  *minor_status = err;
  return (*minor_status == 0) ? 0 : (((OM_uint32)13UL) << 16);
}

c_fn OM_uint32 kg_caller_provided_ccache_name(OM_uint32 * minor_status, int * out_caller_provided_name) {
  if (out_caller_provided_name) {
    *out_caller_provided_name = (krb5int_getspecific(K5_KEY_GSS_KRB5_CCACHE_NAME) != ((void *)0));
  }
  *minor_status = 0;
  return 0;
}

c_fn OM_uint32 kg_get_ccache_name(OM_uint32 * minor_status, char * * out_name) {
  char * kg_ccache_name;
  const char * def_name;
  OM_uint32 err;
  krb5_context context;
  *out_name = ((void *)0);
  kg_ccache_name = krb5int_getspecific(K5_KEY_GSS_KRB5_CCACHE_NAME);
  if (kg_ccache_name != ((void *)0)) {
    *out_name = strdup(kg_ccache_name);
    err = (*out_name == ((void *)0)) ? 12 : 0;
  } else {
    err = krb5_gss_init_context(&context);
    if (err)
      goto cleanup;
    def_name = krb5_cc_default_name(context);
    *out_name = (def_name != ((void *)0)) ? strdup(def_name) : ((void *)0);
    err = (*out_name == ((void *)0)) ? 12 : 0;
    krb5_free_context(context);
  }
  cleanup:
  *minor_status = err;
  return (*minor_status == 0) ? 0 : (((OM_uint32)13UL) << 16);
}

c_fn OM_uint32 kg_set_ccache_name(OM_uint32 * minor_status, const char * name) {
  char * new_name = ((void *)0);
  char * swap = ((void *)0);
  char * kg_ccache_name;
  krb5_error_code kerr;
  if (name) {
    new_name = strdup(name);
    if (new_name == ((void *)0)) {
      *minor_status = 12;
      return (((OM_uint32)13UL) << 16);
    }
  }
  kg_ccache_name = krb5int_getspecific(K5_KEY_GSS_KRB5_CCACHE_NAME);
  swap = kg_ccache_name;
  kg_ccache_name = new_name;
  new_name = swap;
  kerr = krb5int_setspecific(K5_KEY_GSS_KRB5_CCACHE_NAME, kg_ccache_name);
  if (kerr != 0) {
    free(kg_ccache_name);
    *minor_status = kerr;
    return (((OM_uint32)13UL) << 16);
  }
  free(new_name);
  *minor_status = 0;
  return 0;
}

c_struct c2lean_anon_1 {
  gss_OID_desc oid;
  OM_uint32 (*func)(OM_uint32 *, const gss_ctx_id_t, const gss_OID, gss_buffer_set_t *);
};

c_global static struct c2lean_anon_1 krb5_gss_inquire_sec_context_by_oid_ops[7] = { { { 11, __c_bytes "2a864886f7120102020501" }, gss_krb5int_get_tkt_flags }, { { 11, __c_bytes "2a864886f712010202050a" }, gss_krb5int_extract_authz_data_from_sec_context }, { { 11, __c_bytes "2a864886f7120102020505" }, gss_krb5int_inq_sspi_session_key }, { { 11, __c_bytes "2a864886f7120102020513" }, gss_krb5int_inq_odbc_session_key }, { { 11, __c_bytes "2a864886f7120102020506" }, gss_krb5int_export_lucid_sec_context }, { { 11, __c_bytes "2a864886f712010202050c" }, gss_krb5int_extract_authtime_from_sec_context }, { { 11, __c_bytes "2a864886f712010202050f" }, gss_krb5int_sec_context_sasl_ssf } };

c_fn OM_uint32 krb5_gss_inquire_sec_context_by_oid(OM_uint32 * minor_status, const gss_ctx_id_t context_handle, const gss_OID desired_object, gss_buffer_set_t * data_set) {
  krb5_gss_ctx_id_rec * ctx;
  size_t i;
  if (minor_status == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  *minor_status = 0;
  if (desired_object == ((gss_OID)0))
    return (((OM_uint32)1UL) << 24);
  if (data_set == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  *data_set = ((gss_buffer_set_t)0);
  ctx = (krb5_gss_ctx_id_rec *)context_handle;
  if (ctx->terminated || !ctx->established)
    return (((OM_uint32)8UL) << 16);
  for (i = 0; i < (sizeof((krb5_gss_inquire_sec_context_by_oid_ops))) / (sizeof((krb5_gss_inquire_sec_context_by_oid_ops[0]))); i++) {
    if ((((desired_object)->length >= (&krb5_gss_inquire_sec_context_by_oid_ops[i].oid)->length) && (memcmp((desired_object)->elements, (&krb5_gss_inquire_sec_context_by_oid_ops[i].oid)->elements, (&krb5_gss_inquire_sec_context_by_oid_ops[i].oid)->length) == 0))) {
      return (*krb5_gss_inquire_sec_context_by_oid_ops[i].func)(minor_status, context_handle, desired_object, data_set);
    }
  }
  *minor_status = 22;
  return (((OM_uint32)16UL) << 16);
}

c_struct c2lean_anon_2 {
  gss_OID_desc oid;
  OM_uint32 (*func)(OM_uint32 *, const gss_cred_id_t, const gss_OID, gss_buffer_set_t *);
};

c_global static struct c2lean_anon_2 krb5_gss_inquire_cred_by_oid_ops[1] = { { { 11, __c_bytes "2a864886f712010202050e" }, gss_krb5int_get_cred_impersonator } };

c_fn static OM_uint32 krb5_gss_inquire_cred_by_oid(OM_uint32 * minor_status, const gss_cred_id_t cred_handle, const gss_OID desired_object, gss_buffer_set_t * data_set) {
  OM_uint32 major_status = (((OM_uint32)13UL) << 16);
  size_t i;
  if (minor_status == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  *minor_status = 0;
  if (desired_object == ((gss_OID)0))
    return (((OM_uint32)1UL) << 24);
  if (data_set == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  *data_set = ((gss_buffer_set_t)0);
  if (cred_handle == ((gss_cred_id_t)0)) {
    *minor_status = (OM_uint32)(-1765328181L);
    return (((OM_uint32)7UL) << 16);
  }
  major_status = krb5_gss_validate_cred(minor_status, cred_handle);
  if (((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    return major_status;
  for (i = 0; i < (sizeof((krb5_gss_inquire_cred_by_oid_ops))) / (sizeof((krb5_gss_inquire_cred_by_oid_ops[0]))); i++) {
    if ((((desired_object)->length >= (&krb5_gss_inquire_cred_by_oid_ops[i].oid)->length) && (memcmp((desired_object)->elements, (&krb5_gss_inquire_cred_by_oid_ops[i].oid)->elements, (&krb5_gss_inquire_cred_by_oid_ops[i].oid)->length) == 0))) {
      return (*krb5_gss_inquire_cred_by_oid_ops[i].func)(minor_status, cred_handle, desired_object, data_set);
    }
  }
  *minor_status = 22;
  return (((OM_uint32)16UL) << 16);
}

c_fn OM_uint32 krb5_gss_set_sec_context_option(OM_uint32 * minor_status, gss_ctx_id_t * context_handle, const gss_OID desired_object, const gss_buffer_t value) {
  if (minor_status == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  *minor_status = 0;
  if (context_handle == ((void *)0))
    return (((OM_uint32)1UL) << 24);
  if (desired_object == ((gss_OID)0))
    return (((OM_uint32)1UL) << 24);
  *minor_status = 22;
  return (((OM_uint32)16UL) << 16);
}

c_fn static OM_uint32 no_ci_flags(OM_uint32 * minor_status, gss_cred_id_t * cred_handle, const gss_OID desired_oid, const gss_buffer_t value) {
  krb5_gss_cred_id_t cred;
  cred = (krb5_gss_cred_id_t)*cred_handle;
  cred->suppress_ci_flags = 1;
  *minor_status = 0;
  return 0;
}

c_struct c2lean_anon_3 {
  gss_OID_desc oid;
  OM_uint32 (*func)(OM_uint32 *, gss_cred_id_t *, const gss_OID, const gss_buffer_t);
};

c_global static struct c2lean_anon_3 krb5_gssspi_set_cred_option_ops[5] = { { { 11, __c_bytes "2a864886f7120102020502" }, gss_krb5int_copy_ccache }, { { 11, __c_bytes "2a864886f7120102020504" }, gss_krb5int_set_allowable_enctypes }, { { 11, __c_bytes "2a864886f712010202050b" }, gss_krb5int_set_cred_rcache }, { { 11, __c_bytes "2a864886f712010202050d" }, gss_krb5int_import_cred }, { { 6, __c_bytes "2a85702b0d1d" }, no_ci_flags } };

c_fn static OM_uint32 krb5_gssspi_set_cred_option(OM_uint32 * minor_status, gss_cred_id_t * cred_handle, const gss_OID desired_object, const gss_buffer_t value) {
  OM_uint32 major_status = (((OM_uint32)13UL) << 16);
  size_t i;
  if (minor_status == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  if (cred_handle == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  *minor_status = 0;
  if (desired_object == ((gss_OID)0))
    return (((OM_uint32)1UL) << 24);
  if (*cred_handle != ((gss_cred_id_t)0)) {
    major_status = krb5_gss_validate_cred(minor_status, *cred_handle);
    if (((major_status) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      return major_status;
  }
  for (i = 0; i < (sizeof((krb5_gssspi_set_cred_option_ops))) / (sizeof((krb5_gssspi_set_cred_option_ops[0]))); i++) {
    if ((((desired_object)->length >= (&krb5_gssspi_set_cred_option_ops[i].oid)->length) && (memcmp((desired_object)->elements, (&krb5_gssspi_set_cred_option_ops[i].oid)->elements, (&krb5_gssspi_set_cred_option_ops[i].oid)->length) == 0))) {
      return (*krb5_gssspi_set_cred_option_ops[i].func)(minor_status, cred_handle, desired_object, value);
    }
  }
  *minor_status = 22;
  return (((OM_uint32)16UL) << 16);
}

c_struct c2lean_anon_4 {
  gss_OID_desc oid;
  OM_uint32 (*func)(OM_uint32 *, const gss_OID, const gss_OID, gss_buffer_t);
};

c_global static struct c2lean_anon_4 krb5_gssspi_mech_invoke_ops[4] = { { { 11, __c_bytes "2a864886f7120102020509" }, gss_krb5int_register_acceptor_identity }, { { 11, __c_bytes "2a864886f7120102020503" }, gss_krb5int_ccache_name }, { { 11, __c_bytes "2a864886f7120102020507" }, gss_krb5int_free_lucid_sec_context }, { { 11, __c_bytes "2a864886f7120102020508" }, krb5int_gss_use_kdc_context } };

c_fn static OM_uint32 krb5_gssspi_mech_invoke(OM_uint32 * minor_status, const gss_OID desired_mech, const gss_OID desired_object, gss_buffer_t value) {
  size_t i;
  if (minor_status == ((void *)0))
    return (((OM_uint32)2UL) << 24);
  *minor_status = 0;
  if (desired_mech == ((gss_OID)0))
    return (((OM_uint32)1UL) << 16);
  if (desired_object == ((gss_OID)0))
    return (((OM_uint32)1UL) << 24);
  for (i = 0; i < (sizeof((krb5_gssspi_mech_invoke_ops))) / (sizeof((krb5_gssspi_mech_invoke_ops[0]))); i++) {
    if ((((desired_object)->length >= (&krb5_gssspi_mech_invoke_ops[i].oid)->length) && (memcmp((desired_object)->elements, (&krb5_gssspi_mech_invoke_ops[i].oid)->elements, (&krb5_gssspi_mech_invoke_ops[i].oid)->length) == 0))) {
      return (*krb5_gssspi_mech_invoke_ops[i].func)(minor_status, desired_mech, desired_object, value);
    }
  }
  *minor_status = 22;
  return (((OM_uint32)16UL) << 16);
}

c_fn static OM_uint32 krb5_gss_inquire_mech_for_saslname(OM_uint32 * minor_status, const gss_buffer_t sasl_mech_name, gss_OID * mech_type) {
  *minor_status = 0;
  if (sasl_mech_name->length == ((sizeof(("GS2-KRB5"))) - 1) && memcmp(sasl_mech_name->value, "GS2-KRB5", ((sizeof(("GS2-KRB5"))) - 1)) == 0) {
    if (mech_type != ((void *)0))
      *mech_type = (gss_OID)gss_mech_krb5;
    return 0;
  } else
    if (sasl_mech_name->length == ((sizeof(("GS2-IAKERB"))) - 1) && memcmp(sasl_mech_name->value, "GS2-IAKERB", ((sizeof(("GS2-IAKERB"))) - 1)) == 0) {
      if (mech_type != ((void *)0))
        *mech_type = (gss_OID)gss_mech_iakerb;
      return 0;
    }
  return (((OM_uint32)1UL) << 16);
}

c_fn static OM_uint32 krb5_gss_inquire_saslname_for_mech(OM_uint32 * minor_status, const gss_OID desired_mech, gss_buffer_t sasl_mech_name, gss_buffer_t mech_name, gss_buffer_t mech_description) {
  if ((((desired_mech)->length == (gss_mech_iakerb)->length) && (memcmp((desired_mech)->elements, (gss_mech_iakerb)->elements, (desired_mech)->length) == 0))) {
    if (!gssint_g_make_string_buffer("GS2-IAKERB", sasl_mech_name) || !gssint_g_make_string_buffer("iakerb", mech_name) || !gssint_g_make_string_buffer("Initial and Pass Through Authentication Kerberos Mechanism (IAKERB)", mech_description))
      goto fail;
  } else {
    if (!gssint_g_make_string_buffer("GS2-KRB5", sasl_mech_name) || !gssint_g_make_string_buffer("krb5", mech_name) || !gssint_g_make_string_buffer("Kerberos 5 GSS-API Mechanism", mech_description))
      goto fail;
  }
  *minor_status = 0;
  return 0;
  fail:
  *minor_status = 12;
  return (((OM_uint32)13UL) << 16);
}

c_fn static OM_uint32 krb5_gss_inquire_attrs_for_mech(OM_uint32 * minor_status, gss_const_OID mech, gss_OID_set * mech_attrs, gss_OID_set * known_mech_attrs) {
  OM_uint32 major;
  OM_uint32 tmpMinor;
  if (mech_attrs == ((void *)0)) {
    *minor_status = 0;
    return 0;
  }
  major = gss_create_empty_oid_set(minor_status, mech_attrs);
  if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    goto cleanup;
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_MECH_CONCRETE, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_ITOK_FRAMED, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_AUTH_INIT, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_AUTH_TARG, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_DELEG_CRED, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_INTEG_PROT, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_CONF_PROT, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_MIC, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_WRAP, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_PROT_READY, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_REPLAY_DET, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_OOS_DET, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_CBINDINGS, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  do {
    major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_CTX_TRANS, mech_attrs);
    if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
      goto cleanup;
  } while (0);
  if ((((mech)->length == (gss_mech_iakerb)->length) && (memcmp((mech)->elements, (gss_mech_iakerb)->elements, (mech)->length) == 0))) {
    do {
      major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_AUTH_INIT_INIT, mech_attrs);
      if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
        goto cleanup;
    } while (0);
    do {
      major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_NOT_DFLT_MECH, mech_attrs);
      if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
        goto cleanup;
    } while (0);
  } else
    if (!(((mech)->length == (gss_mech_krb5)->length) && (memcmp((mech)->elements, (gss_mech_krb5)->elements, (mech)->length) == 0))) {
      do {
        major = gss_add_oid_set_member(minor_status, (gss_OID)GSS_C_MA_DEPRECATED, mech_attrs);
        if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
          goto cleanup;
      } while (0);
    }
  cleanup:
  if (((major) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16))))
    gss_release_oid_set(&tmpMinor, mech_attrs);
  return major;
}

c_fn static OM_uint32 krb5_gss_localname(OM_uint32 * minor, const gss_name_t pname, const gss_const_OID mech_type, gss_buffer_t localname) {
  krb5_context context;
  krb5_error_code code;
  krb5_gss_name_t kname;
  char lname[8192];
  code = krb5_gss_init_context(&context);
  if (code != 0) {
    *minor = code;
    return (((OM_uint32)13UL) << 16);
  }
  kname = (krb5_gss_name_t)pname;
  code = krb5_aname_to_localname(context, kname->princ, (sizeof((lname))), lname);
  if (code != 0) {
    *minor = (-1765328227L);
    krb5_free_context(context);
    return (((OM_uint32)13UL) << 16);
  }
  krb5_free_context(context);
  localname->value = gssalloc_strdup(lname);
  localname->length = strlen(lname);
  return 0;
}

c_fn static OM_uint32 krb5_gss_authorize_localname(OM_uint32 * minor, const gss_name_t pname, gss_const_buffer_t local_user, gss_const_OID name_type) {
  krb5_context context;
  krb5_error_code code;
  krb5_gss_name_t kname;
  char * user;
  int user_ok;
  if (name_type != ((gss_OID)0) && !(((name_type)->length == (GSS_C_NT_USER_NAME)->length) && (memcmp((name_type)->elements, (GSS_C_NT_USER_NAME)->elements, (name_type)->length) == 0))) {
    return (((OM_uint32)3UL) << 16);
  }
  kname = (krb5_gss_name_t)pname;
  code = krb5_gss_init_context(&context);
  if (code != 0) {
    *minor = code;
    return (((OM_uint32)13UL) << 16);
  }
  user = k5memdup0(local_user->value, local_user->length, &code);
  if (user == ((void *)0)) {
    *minor = code;
    krb5_free_context(context);
    return (((OM_uint32)13UL) << 16);
  }
  user_ok = krb5_kuserok(context, kname->princ, user);
  free(user);
  krb5_free_context(context);
  *minor = 0;
  return user_ok ? 0 : (((OM_uint32)15UL) << 16);
}

c_global static struct gss_config krb5_mechanism = {
  { 9, __c_bytes "2a864886f712010202" }, ((void *)0), krb5_gss_acquire_cred, krb5_gss_release_cred, krb5_gss_init_sec_context, krb5_gss_accept_sec_context, krb5_gss_process_context_token, krb5_gss_delete_sec_context,
  krb5_gss_context_time, krb5_gss_get_mic, krb5_gss_verify_mic, krb5_gss_wrap, krb5_gss_unwrap, krb5_gss_display_status, krb5_gss_indicate_mechs, krb5_gss_compare_name,
  krb5_gss_display_name, krb5_gss_import_name, krb5_gss_release_name, krb5_gss_inquire_cred, ((void *)0), krb5_gss_export_sec_context, krb5_gss_import_sec_context, krb5_gss_inquire_cred_by_mech,
  krb5_gss_inquire_names_for_mech, krb5_gss_inquire_context, krb5_gss_internal_release_oid, krb5_gss_wrap_size_limit, krb5_gss_localname, krb5_gss_authorize_localname, krb5_gss_export_name, krb5_gss_duplicate_name,
  krb5_gss_store_cred, krb5_gss_inquire_sec_context_by_oid, krb5_gss_inquire_cred_by_oid, krb5_gss_set_sec_context_option, krb5_gssspi_set_cred_option, krb5_gssspi_mech_invoke, ((void *)0), ((void *)0),
  krb5_gss_wrap_iov, krb5_gss_unwrap_iov, krb5_gss_wrap_iov_length, ((void *)0), krb5_gss_acquire_cred_impersonate_name, ((void *)0), ((void *)0), krb5_gss_inquire_name,
  krb5_gss_get_name_attribute, krb5_gss_set_name_attribute, krb5_gss_delete_name_attribute, krb5_gss_export_name_composite, krb5_gss_map_name_to_any, krb5_gss_release_any_name_mapping, krb5_gss_pseudo_random, ((void *)0),
  krb5_gss_inquire_saslname_for_mech, krb5_gss_inquire_mech_for_saslname, krb5_gss_inquire_attrs_for_mech, krb5_gss_acquire_cred_from, krb5_gss_store_cred_into, krb5_gss_acquire_cred_with_password, krb5_gss_export_cred, krb5_gss_import_cred,
  ((void *)0), ((void *)0), ((void *)0), krb5_gss_get_mic_iov, krb5_gss_verify_mic_iov, krb5_gss_get_mic_iov_length, 0, 0,
  0
};

c_global static struct gss_config iakerb_mechanism = {
  { 9, __c_bytes "2a864886f712010202" }, ((void *)0), iakerb_gss_acquire_cred, krb5_gss_release_cred, iakerb_gss_init_sec_context, iakerb_gss_accept_sec_context, iakerb_gss_process_context_token, iakerb_gss_delete_sec_context,
  iakerb_gss_context_time, iakerb_gss_get_mic, iakerb_gss_verify_mic, iakerb_gss_wrap, iakerb_gss_unwrap, krb5_gss_display_status, krb5_gss_indicate_mechs, krb5_gss_compare_name,
  krb5_gss_display_name, iakerb_gss_import_name, krb5_gss_release_name, krb5_gss_inquire_cred, ((void *)0), iakerb_gss_export_sec_context, iakerb_gss_import_sec_context, krb5_gss_inquire_cred_by_mech,
  krb5_gss_inquire_names_for_mech, iakerb_gss_inquire_context, krb5_gss_internal_release_oid, iakerb_gss_wrap_size_limit, krb5_gss_localname, krb5_gss_authorize_localname, krb5_gss_export_name, krb5_gss_duplicate_name,
  krb5_gss_store_cred, iakerb_gss_inquire_sec_context_by_oid, krb5_gss_inquire_cred_by_oid, iakerb_gss_set_sec_context_option, krb5_gssspi_set_cred_option, krb5_gssspi_mech_invoke, ((void *)0), ((void *)0),
  iakerb_gss_wrap_iov, iakerb_gss_unwrap_iov, iakerb_gss_wrap_iov_length, ((void *)0), ((void *)0), ((void *)0), ((void *)0), krb5_gss_inquire_name,
  krb5_gss_get_name_attribute, krb5_gss_set_name_attribute, krb5_gss_delete_name_attribute, krb5_gss_export_name_composite, krb5_gss_map_name_to_any, krb5_gss_release_any_name_mapping, iakerb_gss_pseudo_random, ((void *)0),
  krb5_gss_inquire_saslname_for_mech, krb5_gss_inquire_mech_for_saslname, krb5_gss_inquire_attrs_for_mech, iakerb_gss_acquire_cred_from, krb5_gss_store_cred_into, iakerb_gss_acquire_cred_with_password, krb5_gss_export_cred, krb5_gss_import_cred,
  ((void *)0), ((void *)0), ((void *)0), iakerb_gss_get_mic_iov, iakerb_gss_verify_mic_iov, iakerb_gss_get_mic_iov_length, 0, 0,
  0
};

c_fn static int gss_iakerbmechglue_init(void) {
  struct gss_mech_config mech_iakerb;
  memset(&mech_iakerb, 0, (sizeof((mech_iakerb))));
  mech_iakerb.mech = &iakerb_mechanism;
  mech_iakerb.mechNameStr = "iakerb";
  mech_iakerb.mech_type = (gss_OID)gss_mech_iakerb;
  gssint_register_mechinfo(&mech_iakerb);
  return 0;
}

c_fn static int gss_krb5mechglue_init(void) {
  struct gss_mech_config mech_krb5;
  memset(&mech_krb5, 0, (sizeof((mech_krb5))));
  mech_krb5.mech = &krb5_mechanism;
  mech_krb5.mechNameStr = "kerberos_v5";
  mech_krb5.mech_type = (gss_OID)gss_mech_krb5;
  gssint_register_mechinfo(&mech_krb5);
  mech_krb5.mechNameStr = "kerberos_v5_old";
  mech_krb5.mech_type = (gss_OID)gss_mech_krb5_old;
  gssint_register_mechinfo(&mech_krb5);
  mech_krb5.mechNameStr = "mskrb";
  mech_krb5.mech_type = (gss_OID)gss_mech_krb5_wrong;
  gssint_register_mechinfo(&mech_krb5);
  return 0;
}

c_fn int gss_krb5int_lib_init(void) {
  int err;
  add_error_table(&et_k5g_error_table);
  err = k5_mutex_finish_init(&gssint_krb5_keytab_lock);
  if (err)
    return err;
  err = krb5int_key_register(K5_KEY_GSS_KRB5_SET_CCACHE_OLD_NAME, free);
  if (err)
    return err;
  err = krb5int_key_register(K5_KEY_GSS_KRB5_CCACHE_NAME, free);
  if (err)
    return err;
  err = krb5int_key_register(K5_KEY_GSS_KRB5_ERROR_MESSAGE, krb5_gss_delete_error_info);
  if (err)
    return err;
  err = k5_mutex_finish_init(&kg_kdc_flag_mutex);
  if (err)
    return err;
  err = gss_krb5mechglue_init();
  if (err)
    return err;
  err = gss_iakerbmechglue_init();
  if (err)
    return err;
  return 0;
}

c_fn void gss_krb5int_lib_fini(void) {
  remove_error_table(&et_k5g_error_table);
  krb5int_key_delete(K5_KEY_GSS_KRB5_SET_CCACHE_OLD_NAME);
  krb5int_key_delete(K5_KEY_GSS_KRB5_CCACHE_NAME);
  krb5int_key_delete(K5_KEY_GSS_KRB5_ERROR_MESSAGE);
  (k5_os_mutex_destroy(&kg_kdc_flag_mutex));
  (k5_os_mutex_destroy(&gssint_krb5_keytab_lock));
}

c_proto extern OM_uint32 gssint_lib_init(void);

c_fn OM_uint32 gss_krb5int_initialize_library(void) {
  return gssint_mechglue_initialize_library();
}

c_tu_end sourceTU

end Krb5.LibGssapiKrb5.GssapiKrb5
