import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibGssapiKrb5.NamingExts

open C99

c_tu_begin sourceTU "src/lib/gssapi/krb5/naming_exts.c"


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

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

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

c_proto void krb5_free_context(krb5_context context);

c_proto krb5_error_code krb5_unparse_name(krb5_context context, krb5_const_principal principal, char * * name);

c_proto krb5_boolean krb5_principal_compare(krb5_context context, krb5_const_principal princ1, krb5_const_principal princ2);

c_proto krb5_error_code krb5_copy_principal(krb5_context context, krb5_const_principal inprinc, krb5_principal * outprinc);

c_proto krb5_error_code krb5_build_principal(krb5_context context, krb5_principal * princ, unsigned int rlen, const char * realm, ...);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

c_proto void krb5_free_data(krb5_context context, krb5_data * val);

c_proto void krb5_free_unparsed_name(krb5_context context, char * val);

c_typedef krb5_int32 krb5_prompt_type;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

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

c_proto void krb5int_free_data_list(krb5_context context, krb5_data * data);

c_proto krb5_error_code krb5_authdata_context_init(krb5_context kcontext, krb5_authdata_context * pcontext);

c_proto void krb5_authdata_context_free(krb5_context kcontext, krb5_authdata_context context);

c_proto krb5_error_code krb5_authdata_get_attribute_types(krb5_context kcontext, krb5_authdata_context context, krb5_data * * attrs);

c_proto krb5_error_code krb5_authdata_get_attribute(krb5_context kcontext, krb5_authdata_context context, const krb5_data * attribute, krb5_boolean * authenticated, krb5_boolean * complete, krb5_data * value, krb5_data * display_value, int * more);

c_proto krb5_error_code krb5_authdata_set_attribute(krb5_context kcontext, krb5_authdata_context context, krb5_boolean complete, const krb5_data * attribute, const krb5_data * value);

c_proto krb5_error_code krb5_authdata_delete_attribute(krb5_context kcontext, krb5_authdata_context context, const krb5_data * attribute);

c_proto krb5_error_code krb5_authdata_export_attributes(krb5_context kcontext, krb5_authdata_context context, krb5_flags usage, krb5_data * * pattributes);

c_proto krb5_error_code krb5_authdata_export_internal(krb5_context kcontext, krb5_authdata_context context, krb5_boolean restrict_authenticated, const char * module, void * * ptr);

c_proto krb5_error_code krb5_authdata_context_copy(krb5_context kcontext, krb5_authdata_context src, krb5_authdata_context * dst);

c_proto krb5_error_code krb5_authdata_free_internal(krb5_context kcontext, krb5_authdata_context context, const char * module, void * ptr);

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

c_typedef uint32_t gss_uint32;

c_typedef gss_uint32 OM_uint32;

c_struct gss_OID_desc_struct {
  OM_uint32 length;
  void * elements;
};

c_typedef struct gss_OID_desc_struct * gss_OID;

c_struct gss_buffer_desc_struct {
  size_t length;
  void * value;
};

c_typedef struct gss_buffer_desc_struct gss_buffer_desc;

c_typedef struct gss_buffer_desc_struct * gss_buffer_t;

c_struct gss_buffer_set_desc_struct {
  size_t count;
  gss_buffer_desc * elements;
};

c_typedef struct gss_buffer_set_desc_struct * gss_buffer_set_t;

c_proto OM_uint32 gss_create_empty_buffer_set(OM_uint32 * arg0, gss_buffer_set_t * arg1);

c_proto OM_uint32 gss_release_buffer_set(OM_uint32 * arg0, gss_buffer_set_t * arg1);

c_fwd struct gss_any;

c_typedef struct gss_any * gss_any_t;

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

c_global extern const gss_OID gss_mech_krb5;

c_struct _krb5_gss_name_rec {
  krb5_principal princ;
  char * service;
  char * host;
  int is_cert;
  k5_mutex_t lock;
  krb5_authdata_context ad_context;
};

c_typedef struct _krb5_gss_name_rec krb5_gss_name_rec;

c_typedef struct _krb5_gss_name_rec * krb5_gss_name_t;

c_proto krb5_error_code kg_init_name(krb5_context context, krb5_principal principal, char * service, char * host, krb5_authdata_context ad_context, krb5_flags flags, krb5_gss_name_t * name);

c_proto krb5_error_code kg_release_name(krb5_context context, krb5_gss_name_t * name);

c_proto krb5_error_code kg_duplicate_name(krb5_context context, const krb5_gss_name_t src, krb5_gss_name_t * dst);

c_proto krb5_boolean kg_compare_name(krb5_context context, krb5_gss_name_t name1, krb5_gss_name_t name2);

c_proto krb5_boolean kg_acceptor_princ(krb5_context context, krb5_gss_name_t name, krb5_principal * princ_out);

c_proto OM_uint32 krb5_gss_inquire_name(OM_uint32 * minor_status, gss_name_t name, int * name_is_MN, gss_OID * MN_mech, gss_buffer_set_t * attrs);

c_proto OM_uint32 krb5_gss_get_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr, int * authenticated, int * complete, gss_buffer_t value, gss_buffer_t display_value, int * more);

c_proto OM_uint32 krb5_gss_set_name_attribute(OM_uint32 * minor_status, gss_name_t name, int complete, gss_buffer_t attr, gss_buffer_t value);

c_proto OM_uint32 krb5_gss_delete_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr);

c_proto OM_uint32 krb5_gss_export_name_composite(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t exp_composite_name);

c_proto OM_uint32 krb5_gss_map_name_to_any(OM_uint32 * minor_status, gss_name_t name, int authenticated, gss_buffer_t type_id, gss_any_t * output);

c_proto OM_uint32 krb5_gss_release_any_name_mapping(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t type_id, gss_any_t * input);

c_proto krb5_error_code krb5_gss_init_context(krb5_context * ctxp);

c_fn static inline krb5_error_code data_to_gss(krb5_data * input_k5data, gss_buffer_t output_buffer) {
  krb5_error_code code = 0;
  output_buffer->length = input_k5data->length;
  output_buffer->value = input_k5data->data;
  *input_k5data = empty_data();
  return code;
}

c_fn krb5_error_code kg_init_name(krb5_context context, krb5_principal principal, char * service, char * host, krb5_authdata_context ad_context, krb5_flags flags, krb5_gss_name_t * ret_name) {
  krb5_error_code code;
  krb5_gss_name_t name;
  *ret_name = ((void *)0);
  ((void)(sizeof((__assert_single_arg(principal != ((void *)0))))), __c_stmt_expr({ if (principal != ((void *)0)) { } else __assert_fail("principal != NULL", "naming_exts.c", 40, __PRETTY_FUNCTION__); }));
  if (principal == ((void *)0))
    return 22;
  name = malloc((sizeof(krb5_gss_name_rec)));
  if (name == ((void *)0))
    return 12;
  memset(name, 0, (sizeof(krb5_gss_name_rec)));
  code = k5_mutex_init(&name->lock);
  if (code != 0)
    goto cleanup;
  if ((flags & 1) == 0) {
    code = krb5_copy_principal(context, principal, &name->princ);
    if (code != 0)
      goto cleanup;
    if (ad_context != ((void *)0)) {
      code = krb5_authdata_context_copy(context, ad_context, &name->ad_context);
      if (code != 0)
        goto cleanup;
    }
    code = 12;
    if (service != ((void *)0)) {
      name->service = strdup(service);
      if (name->service == ((void *)0))
        goto cleanup;
    }
    if (host != ((void *)0)) {
      name->host = strdup(host);
      if (name->host == ((void *)0))
        goto cleanup;
    }
    code = 0;
  } else {
    name->princ = principal;
    name->service = service;
    name->host = host;
    name->ad_context = ad_context;
  }
  *ret_name = name;
  cleanup:
  if (code != 0)
    kg_release_name(context, &name);
  return code;
}

c_fn krb5_error_code kg_release_name(krb5_context context, krb5_gss_name_t * name) {
  if (*name != ((void *)0)) {
    krb5_free_principal(context, (*name)->princ);
    free((*name)->service);
    free((*name)->host);
    krb5_authdata_context_free(context, (*name)->ad_context);
    (k5_os_mutex_destroy(&(*name)->lock));
    free(*name);
    *name = ((void *)0);
  }
  return 0;
}

c_fn krb5_error_code kg_duplicate_name(krb5_context context, const krb5_gss_name_t src, krb5_gss_name_t * dst) {
  krb5_error_code code;
  k5_mutex_lock(&src->lock);
  code = kg_init_name(context, src->princ, src->service, src->host, src->ad_context, 0, dst);
  k5_mutex_unlock(&src->lock);
  return code;
}

c_fn krb5_boolean kg_compare_name(krb5_context context, krb5_gss_name_t name1, krb5_gss_name_t name2) {
  return krb5_principal_compare(context, name1->princ, name2->princ);
}

c_fn krb5_boolean kg_acceptor_princ(krb5_context context, krb5_gss_name_t name, krb5_principal * princ_out) {
  krb5_error_code code;
  const char * host;
  char * tmp = ((void *)0);
  *princ_out = ((void *)0);
  if (name == ((void *)0))
    return 0;
  if (name->service == ((void *)0))
    return krb5_copy_principal(context, name->princ, princ_out);
  if (name->host != ((void *)0) && name->princ->length == 2) {
    const krb5_data * d = &name->princ->data[1];
    tmp = k5memdup0(d->data, d->length, &code);
    if (tmp == ((void *)0))
      return 12;
    host = tmp;
  } else
    host = "";
  code = krb5_build_principal(context, princ_out, 0, "", name->service, host, (char *)((void *)0));
  if (*princ_out != ((void *)0))
    (*princ_out)->type = 3;
  free(tmp);
  return code;
}

c_fn static OM_uint32 kg_map_name_error(OM_uint32 * minor_status, krb5_error_code code) {
  OM_uint32 major_status;
  switch (code) {
  case 0:
    major_status = 0;
  break;
  case 2:
  case 1:
    major_status = (((OM_uint32)16UL) << 16);
  break;
  default:
    major_status = (((OM_uint32)13UL) << 16);
  break;
  }
  *minor_status = code;
  return major_status;
}

c_fn static krb5_error_code data_list_to_buffer_set(krb5_context context, krb5_data * data, gss_buffer_set_t * buffer_set) {
  gss_buffer_set_t set = ((gss_buffer_set_t)0);
  OM_uint32 minor_status;
  size_t i;
  krb5_error_code code = 0;
  if (data == ((void *)0))
    goto cleanup;
  if (buffer_set == ((void *)0))
    goto cleanup;
  if (((gss_create_empty_buffer_set(&minor_status, &set)) & ((((OM_uint32)255UL) << 24) | (((OM_uint32)255UL) << 16)))) {
    ((void)(sizeof((__assert_single_arg(minor_status != 0)))), __c_stmt_expr({ if (minor_status != 0) { } else __assert_fail("minor_status != 0", "naming_exts.c", 215, __PRETTY_FUNCTION__); }));
    code = minor_status;
    goto cleanup;
  }
  for (i = 0; data[i].data != ((void *)0); i++)
    ;
  set->count = i;
  set->elements = gssalloc_calloc(i, (sizeof(gss_buffer_desc)));
  if (set->elements == ((void *)0)) {
    gss_release_buffer_set(&minor_status, &set);
    code = 12;
    goto cleanup;
  }
  for (i = set->count; i > 0; i.-) {
    if (data_to_gss(&data[i - 1], &set->elements[i - 1])) {
      gss_release_buffer_set(&minor_status, &set);
      code = 12;
      goto cleanup;
    }
  }
  cleanup:
  krb5int_free_data_list(context, data);
  if (buffer_set != ((void *)0))
    *buffer_set = set;
  return code;
}

c_fn OM_uint32 krb5_gss_inquire_name(OM_uint32 * minor_status, gss_name_t name, int * name_is_MN, gss_OID * MN_mech, gss_buffer_set_t * attrs) {
  krb5_context context;
  krb5_error_code code;
  krb5_gss_name_t kname;
  krb5_data * kattrs = ((void *)0);
  *minor_status = 0;
  if (attrs != ((void *)0))
    *attrs = ((gss_buffer_set_t)0);
  code = krb5_gss_init_context(&context);
  if (code != 0) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  kname = (krb5_gss_name_t)name;
  k5_mutex_lock(&kname->lock);
  if (kname->ad_context == ((void *)0)) {
    code = krb5_authdata_context_init(context, &kname->ad_context);
    if (code != 0)
      goto cleanup;
  }
  code = krb5_authdata_get_attribute_types(context, kname->ad_context, &kattrs);
  if (code != 0)
    goto cleanup;
  code = data_list_to_buffer_set(context, kattrs, attrs);
  kattrs = ((void *)0);
  if (code != 0)
    goto cleanup;
  cleanup:
  k5_mutex_unlock(&kname->lock);
  krb5int_free_data_list(context, kattrs);
  krb5_free_context(context);
  return kg_map_name_error(minor_status, code);
}

c_fn OM_uint32 krb5_gss_get_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr, int * authenticated, int * complete, gss_buffer_t value, gss_buffer_t display_value, int * more) {
  krb5_context context;
  krb5_error_code code;
  krb5_gss_name_t kname;
  krb5_data kattr;
  krb5_boolean kauthenticated;
  krb5_boolean kcomplete;
  krb5_data kvalue = empty_data();
  krb5_data kdisplay_value = empty_data();
  *minor_status = 0;
  code = krb5_gss_init_context(&context);
  if (code != 0) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  kname = (krb5_gss_name_t)name;
  k5_mutex_lock(&kname->lock);
  if (kname->ad_context == ((void *)0)) {
    code = krb5_authdata_context_init(context, &kname->ad_context);
    if (code != 0) {
      *minor_status = code;
      k5_mutex_unlock(&kname->lock);
      krb5_free_context(context);
      return (((OM_uint32)16UL) << 16);
    }
  }
  kattr.data = (char *)attr->value;
  kattr.length = attr->length;
  kauthenticated = 0;
  kcomplete = 0;
  code = krb5_authdata_get_attribute(context, kname->ad_context, &kattr, &kauthenticated, &kcomplete, &kvalue, &kdisplay_value, more);
  if (code == 0) {
    if (value != ((void *)0))
      code = data_to_gss(&kvalue, value);
    if (authenticated != ((void *)0))
      *authenticated = kauthenticated;
    if (complete != ((void *)0))
      *complete = kcomplete;
    if (display_value != ((void *)0) && code == 0)
      code = data_to_gss(&kdisplay_value, display_value);
  }
  free(kdisplay_value.data);
  free(kvalue.data);
  k5_mutex_unlock(&kname->lock);
  krb5_free_context(context);
  return kg_map_name_error(minor_status, code);
}

c_fn OM_uint32 krb5_gss_set_name_attribute(OM_uint32 * minor_status, gss_name_t name, int complete, gss_buffer_t attr, gss_buffer_t value) {
  krb5_context context;
  krb5_error_code code;
  krb5_gss_name_t kname;
  krb5_data kattr;
  krb5_data kvalue;
  *minor_status = 0;
  code = krb5_gss_init_context(&context);
  if (code != 0) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  kname = (krb5_gss_name_t)name;
  k5_mutex_lock(&kname->lock);
  if (kname->ad_context == ((void *)0)) {
    code = krb5_authdata_context_init(context, &kname->ad_context);
    if (code != 0) {
      *minor_status = code;
      k5_mutex_unlock(&kname->lock);
      krb5_free_context(context);
      return (((OM_uint32)16UL) << 16);
    }
  }
  kattr.data = (char *)attr->value;
  kattr.length = attr->length;
  kvalue.data = (char *)value->value;
  kvalue.length = value->length;
  code = krb5_authdata_set_attribute(context, kname->ad_context, complete, &kattr, &kvalue);
  k5_mutex_unlock(&kname->lock);
  krb5_free_context(context);
  return kg_map_name_error(minor_status, code);
}

c_fn OM_uint32 krb5_gss_delete_name_attribute(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t attr) {
  krb5_context context;
  krb5_error_code code;
  krb5_gss_name_t kname;
  krb5_data kattr;
  *minor_status = 0;
  code = krb5_gss_init_context(&context);
  if (code != 0) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  kname = (krb5_gss_name_t)name;
  k5_mutex_lock(&kname->lock);
  if (kname->ad_context == ((void *)0)) {
    code = krb5_authdata_context_init(context, &kname->ad_context);
    if (code != 0) {
      *minor_status = code;
      k5_mutex_unlock(&kname->lock);
      krb5_free_context(context);
      return (((OM_uint32)16UL) << 16);
    }
  }
  kattr.data = (char *)attr->value;
  kattr.length = attr->length;
  code = krb5_authdata_delete_attribute(context, kname->ad_context, &kattr);
  k5_mutex_unlock(&kname->lock);
  krb5_free_context(context);
  return kg_map_name_error(minor_status, code);
}

c_fn OM_uint32 krb5_gss_map_name_to_any(OM_uint32 * minor_status, gss_name_t name, int authenticated, gss_buffer_t type_id, gss_any_t * output) {
  krb5_context context;
  krb5_error_code code;
  krb5_gss_name_t kname;
  char * kmodule;
  *minor_status = 0;
  code = krb5_gss_init_context(&context);
  if (code != 0) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  kname = (krb5_gss_name_t)name;
  k5_mutex_lock(&kname->lock);
  if (kname->ad_context == ((void *)0)) {
    code = krb5_authdata_context_init(context, &kname->ad_context);
    if (code != 0) {
      *minor_status = code;
      k5_mutex_unlock(&kname->lock);
      krb5_free_context(context);
      return (((OM_uint32)16UL) << 16);
    }
  }
  if (type_id->length == 0 || type_id->value == ((void *)0) || memchr(type_id->value, '\x00', type_id->length) != ((void *)0)) {
    k5_mutex_unlock(&kname->lock);
    krb5_free_context(context);
    return (((OM_uint32)16UL) << 16);
  }
  kmodule = k5memdup0(type_id->value, type_id->length, &code);
  if (kmodule == ((void *)0)) {
    k5_mutex_unlock(&kname->lock);
    krb5_free_context(context);
    return kg_map_name_error(minor_status, code);
  }
  code = krb5_authdata_export_internal(context, kname->ad_context, authenticated, kmodule, (void * *)output);
  free(kmodule);
  k5_mutex_unlock(&kname->lock);
  krb5_free_context(context);
  return kg_map_name_error(minor_status, code);
}

c_fn OM_uint32 krb5_gss_release_any_name_mapping(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t type_id, gss_any_t * input) {
  krb5_context context;
  krb5_error_code code;
  krb5_gss_name_t kname;
  char * kmodule;
  *minor_status = 0;
  code = krb5_gss_init_context(&context);
  if (code != 0) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  kname = (krb5_gss_name_t)name;
  k5_mutex_lock(&kname->lock);
  if (kname->ad_context == ((void *)0)) {
    code = krb5_authdata_context_init(context, &kname->ad_context);
    if (code != 0) {
      *minor_status = code;
      k5_mutex_unlock(&kname->lock);
      krb5_free_context(context);
      return (((OM_uint32)16UL) << 16);
    }
  }
  if (type_id->length == 0 || type_id->value == ((void *)0) || memchr(type_id->value, '\x00', type_id->length) != ((void *)0)) {
    k5_mutex_unlock(&kname->lock);
    krb5_free_context(context);
    return (((OM_uint32)16UL) << 16);
  }
  kmodule = k5memdup0(type_id->value, type_id->length, &code);
  if (kmodule == ((void *)0)) {
    k5_mutex_unlock(&kname->lock);
    krb5_free_context(context);
    return kg_map_name_error(minor_status, code);
  }
  code = krb5_authdata_free_internal(context, kname->ad_context, kmodule, *input);
  free(kmodule);
  if (code == 0)
    *input = ((void *)0);
  k5_mutex_unlock(&kname->lock);
  krb5_free_context(context);
  return kg_map_name_error(minor_status, code);
}

c_fn OM_uint32 krb5_gss_export_name_composite(OM_uint32 * minor_status, gss_name_t name, gss_buffer_t exp_composite_name) {
  krb5_context context;
  krb5_error_code code;
  krb5_gss_name_t kname;
  krb5_data * attrs = ((void *)0);
  char * princstr = ((void *)0);
  unsigned char * cp;
  size_t princlen;
  *minor_status = 0;
  code = krb5_gss_init_context(&context);
  if (code != 0) {
    *minor_status = code;
    return (((OM_uint32)13UL) << 16);
  }
  kname = (krb5_gss_name_t)name;
  k5_mutex_lock(&kname->lock);
  code = krb5_unparse_name(context, kname->princ, &princstr);
  if (code != 0)
    goto cleanup;
  princlen = strlen(princstr);
  if (kname->ad_context != ((void *)0)) {
    code = krb5_authdata_export_attributes(context, kname->ad_context, 47, &attrs);
    if (code != 0)
      goto cleanup;
  }
  exp_composite_name->length = 10 + gss_mech_krb5->length + princlen;
  exp_composite_name->length += 4;
  if (attrs != ((void *)0))
    exp_composite_name->length += attrs->length;
  exp_composite_name->value = gssalloc_malloc(exp_composite_name->length);
  if (exp_composite_name->value == ((void *)0)) {
    code = 12;
    goto cleanup;
  }
  cp = exp_composite_name->value;
  *cp++ = 4;
  *cp++ = 2;
  store_16_be(gss_mech_krb5->length + 2, cp);
  cp += 2;
  *cp++ = 6;
  *cp++ = (gss_mech_krb5->length) & 255;
  memcpy(cp, gss_mech_krb5->elements, gss_mech_krb5->length);
  cp += gss_mech_krb5->length;
  store_32_be(princlen, cp);
  cp += 4;
  memcpy(cp, princstr, princlen);
  cp += princlen;
  store_32_be(attrs != ((void *)0) ? attrs->length : 0, cp);
  cp += 4;
  if (attrs != ((void *)0)) {
    memcpy(cp, attrs->data, attrs->length);
    cp += attrs->length;
  }
  cleanup:
  krb5_free_unparsed_name(context, princstr);
  krb5_free_data(context, attrs);
  k5_mutex_unlock(&kname->lock);
  krb5_free_context(context);
  return kg_map_name_error(minor_status, code);
}

c_tu_end sourceTU

end Krb5.LibGssapiKrb5.NamingExts
