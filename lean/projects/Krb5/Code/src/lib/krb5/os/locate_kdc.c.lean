import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Os.LocateKdc

open C99

c_tu_begin sourceTU "src/lib/krb5/os/locate_kdc.c"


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

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern char * strerror(int) __attribute__((nothrow));"
c_proto extern char * strerror(int __errnum);

c_pp "extern int strncasecmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncasecmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern void explicit_bzero(void *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void explicit_bzero(void * __s, size_t __n);

c_pp "extern size_t strlcpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern size_t strlcpy(char * __dest, const char * __src, size_t __n);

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

c_pp "extern char * dcgettext(const char *, const char *, int) __attribute__((nothrow));"
c_proto extern char * dcgettext(const char * __domainname, const char * __msgid, int __category);

c_fwd struct _profile_t;

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef unsigned int krb5_boolean;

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

c_typedef const krb5_principal_data * krb5_const_principal;

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_typedef krb5_int32 krb5_prompt_type;

c_proto void krb5_set_error_message(krb5_context ctx, krb5_error_code code, const char * fmt, ...);

c_proto const char * krb5_get_error_message(krb5_context ctx, krb5_error_code code);

c_proto void krb5_free_error_message(krb5_context ctx, const char * msg);

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_typedef long errcode_t;

c_proto extern const char * error_message(errcode_t arg0);

c_typedef struct _profile_t * profile_t;

c_proto long profile_get_values(profile_t profile, const char *const * names, char * * * ret_values);

c_proto void profile_free_list(char * * list);

c_proto long profile_get_string(profile_t profile, const char * name, const char * subname, const char * subsubname, const char * def_val, char * * ret_string);

c_proto long profile_get_boolean(profile_t profile, const char * name, const char * subname, const char * subsubname, int def_val, int * ret_default);

c_proto void profile_release_string(char * str);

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

c_struct servent {
  char * s_name;
  char * * s_aliases;
  int s_port;
  char * s_proto;
};

c_proto extern struct servent * getservbyname(const char * __name, const char * __proto);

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

c_proto void krb5int_trace(krb5_context context, const char * fmt, ...);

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

c_proto krb5_error_code krb5int_copy_data_contents(krb5_context arg0, const krb5_data * arg1, krb5_data * arg2);

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_proto long krb5int_open_plugin_dirs(const char *const * arg0, const char *const * arg1, struct plugin_dir_handle * arg2, struct errinfo * arg3);

c_proto long krb5int_get_plugin_dir_data(struct plugin_dir_handle * arg0, const char * arg1, void * * * arg2, struct errinfo * arg3);

c_proto void krb5int_free_plugin_dir_data(void * * arg0);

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

c_proto krb5_error_code k5_parse_host_string(const char * address, int default_port, char * * host_out, int * port_out);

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

c_enum locate_service_type {
  locate_service_kdc = 1,
  locate_service_primary_kdc,
  locate_service_kadmin,
  locate_service_krb524,
  locate_service_kpasswd
};

c_typedef int (*c2lean_fp_1)(void *, int, struct sockaddr *);

c_struct krb5plugin_service_locate_ftable {
  int minor_version;
  krb5_error_code (*init)(krb5_context, void * *);
  void (*fini)(void *);
  krb5_error_code (*lookup)(void *, enum locate_service_type, const char *, int, int, c2lean_fp_1, void *);
};

c_typedef enum { TCP_OR_UDP = 0, TCP, UDP, HTTPS, UNIXSOCK } k5_transport;

c_struct server_entry {
  char * hostname;
  int port;
  k5_transport transport;
  char * uri_path;
  int family;
  int primary;
  size_t addrlen;
  struct sockaddr_storage addr;
};

c_struct serverlist {
  struct server_entry * servers;
  size_t nservers;
};

c_fwd struct kdclist;

c_struct canonprinc {
  krb5_const_principal princ;
  krb5_boolean no_hostrealm;
  krb5_boolean subst_defrealm;
  int step;
  char * canonhost;
  char * realm;
  krb5_principal_data copy;
  krb5_data components[2];
};

c_fn static inline void free_canonprinc(struct canonprinc * iter) {
  free(iter->canonhost);
  free(iter->realm);
}

c_proto krb5_error_code k5_locate_server(krb5_context arg0, const krb5_data * realm, struct serverlist * serverlist, enum locate_service_type svc, krb5_boolean no_udp);

c_proto krb5_error_code k5_locate_kdc(krb5_context context, const krb5_data * realm, struct serverlist * serverlist, krb5_boolean get_primaries, krb5_boolean no_udp);

c_proto void k5_free_serverlist(struct serverlist * arg0);

c_proto krb5_error_code k5_kdclist_create(struct kdclist * * kdcs_out);

c_proto krb5_error_code k5_kdclist_add(struct kdclist * kdcs, const krb5_data * realm, struct server_entry * server);

c_proto krb5_boolean k5_kdclist_any_replicas(krb5_context context, struct kdclist * kdcs);

c_proto void k5_kdclist_free(struct kdclist * kdcs);

c_struct srv_dns_entry {
  struct srv_dns_entry * next;
  int priority;
  int weight;
  unsigned short port;
  char * host;
};

c_proto krb5_error_code krb5int_make_srv_query_realm(krb5_context context, const krb5_data * realm, const char * service, const char * protocol, const char * sitename, struct srv_dns_entry * * answers);

c_proto void krb5int_free_srv_dns_data(struct srv_dns_entry * arg0);

c_proto krb5_error_code k5_make_uri_query(krb5_context context, const krb5_data * realm, const char * service, const char * sitename, struct srv_dns_entry * * answers);

c_proto int _krb5_use_dns_realm(krb5_context arg0);

c_proto int _krb5_use_dns_kdc(krb5_context arg0);

c_proto int _krb5_conf_boolean(const char * arg0);

c_struct kdclist_entry {
  krb5_data realm;
  struct server_entry server;
};

c_struct kdclist {
  size_t count;
  struct kdclist_entry * list;
};

c_fn static int maybe_use_dns(krb5_context context, const char * name, int defalt) {
  krb5_error_code code;
  char * value = ((void *)0);
  int use_dns = 0;
  code = profile_get_string(context->profile, "libdefaults", name, 0, 0, &value);
  if (value == 0 && code == 0) {
    code = profile_get_string(context->profile, "libdefaults", "dns_fallback", 0, 0, &value);
  }
  if (code)
    return defalt;
  if (value == 0)
    return defalt;
  use_dns = _krb5_conf_boolean(value);
  profile_release_string(value);
  return use_dns;
}

c_fn static krb5_boolean use_dns_uri(krb5_context ctx) {
  krb5_error_code ret;
  int use;
  ret = profile_get_boolean(ctx->profile, "libdefaults", "dns_uri_lookup", ((void *)0), 1, &use);
  return ret ? 1 : use;
}

c_fn int _krb5_use_dns_kdc(krb5_context context) {
  return maybe_use_dns(context, "dns_lookup_kdc", 1);
}

c_fn int _krb5_use_dns_realm(krb5_context context) {
  return maybe_use_dns(context, "dns_lookup_realm", 0);
}

c_fn static krb5_error_code get_sitename(krb5_context context, const krb5_data * realm, char * * out) {
  krb5_error_code ret;
  char * realmstr;
  *out = ((void *)0);
  realmstr = k5memdup0(realm->data, realm->length, &ret);
  if (realmstr == ((void *)0))
    return ret;
  ret = profile_get_string(context->profile, "realms", realmstr, "sitename", ((void *)0), out);
  free(realmstr);
  return ret;
}

c_fn void k5_free_serverlist(struct serverlist * list) {
  size_t i;
  for (i = 0; i < list->nservers; i++) {
    free(list->servers[i].hostname);
    free(list->servers[i].uri_path);
  }
  free(list->servers);
  list->servers = ((void *)0);
  list->nservers = 0;
}

c_fn static inline void Tprintf(const char * fmt, ...) {
}

c_fn static struct server_entry * new_server_entry(struct serverlist * list) {
  struct server_entry * newservers;
  struct server_entry * entry;
  size_t newspace = (list->nservers + 1) * (sizeof(struct server_entry));
  newservers = realloc(list->servers, newspace);
  if (newservers == ((void *)0))
    return ((void *)0);
  list->servers = newservers;
  entry = &newservers[list->nservers];
  memset(entry, 0, (sizeof((*entry))));
  entry->primary = -1;
  return entry;
}

c_fn static int add_addr_to_list(struct serverlist * list, k5_transport transport, int family, size_t addrlen, struct sockaddr * addr) {
  struct server_entry * entry;
  entry = new_server_entry(list);
  if (entry == ((void *)0))
    return 12;
  entry->transport = transport;
  entry->family = family;
  entry->hostname = ((void *)0);
  entry->uri_path = ((void *)0);
  entry->addrlen = addrlen;
  memcpy(&entry->addr, addr, addrlen);
  list->nservers++;
  return 0;
}

c_fn static int add_host_to_list(struct serverlist * list, const char * hostname, int port, k5_transport transport, int family, const char * uri_path, int primary) {
  struct server_entry * entry;
  entry = new_server_entry(list);
  if (entry == ((void *)0))
    return 12;
  entry->transport = transport;
  entry->family = family;
  entry->hostname = strdup(hostname);
  if (entry->hostname == ((void *)0))
    goto oom;
  if (uri_path != ((void *)0)) {
    entry->uri_path = strdup(uri_path);
    if (entry->uri_path == ((void *)0))
      goto oom;
  }
  entry->port = port;
  entry->primary = primary;
  list->nservers++;
  return 0;
  oom:
  free(entry->hostname);
  entry->hostname = ((void *)0);
  return 12;
}

c_fn static void parse_uri_if_https(char * host_or_uri, k5_transport * transport, char * * host, const char * * uri_path) {
  char * cp;
  if (strncmp(host_or_uri, "https://", 8) == 0) {
    *transport = HTTPS;
    *host = host_or_uri + 8;
    cp = strchr(*host, '/');
    if (cp != ((void *)0)) {
      *cp = '\x00';
      *uri_path = cp + 1;
    }
  }
}

c_fn static krb5_boolean server_list_contains(struct serverlist * list, struct server_entry * server) {
  struct server_entry * ent;
  for (ent = list->servers; ent < list->servers + list->nservers; ent++) {
    if (server->port != ent->port)
      continue;
    if (server->hostname != ((void *)0) && ent->hostname != ((void *)0) && strcmp(server->hostname, ent->hostname) == 0)
      return 1;
    if (server->hostname == ((void *)0) && ent->hostname == ((void *)0) && server->addrlen == ent->addrlen && memcmp(&server->addr, &ent->addr, server->addrlen) == 0)
      return 1;
  }
  return 0;
}

c_fn static krb5_error_code locate_srv_conf_1(krb5_context context, const krb5_data * realm, const char * name, struct serverlist * serverlist, k5_transport transport, int udpport) {
  const char * realm_srv_names[4];
  char * * hostlist = ((void *)0);
  char * realmstr = ((void *)0);
  char * host = ((void *)0);
  char * hostspec;
  krb5_error_code code;
  size_t i;
  int default_port;
  Tprintf("looking in krb5.conf for realm %s entry %s; ports %d,%d\x0a", realm->data, name, udpport);
  realmstr = k5memdup0(realm->data, realm->length, &code);
  if (realmstr == ((void *)0))
    goto cleanup;
  realm_srv_names[0] = "realms";
  realm_srv_names[1] = realmstr;
  realm_srv_names[2] = name;
  realm_srv_names[3] = 0;
  code = profile_get_values(context->profile, realm_srv_names, &hostlist);
  if (code == (-1429577725L) && strcmp(name, "primary_kdc") == 0) {
    realm_srv_names[2] = "master_kdc";
    code = profile_get_values(context->profile, realm_srv_names, &hostlist);
  }
  if (code) {
    Tprintf("config file lookup failed: %s\x0a", error_message(code));
    if (code == (-1429577726L) || code == (-1429577725L))
      code = 0;
    goto cleanup;
  }
  for (i = 0; hostlist[i]; i++) {
    int port_num;
    k5_transport this_transport = transport;
    const char * uri_path = ((void *)0);
    hostspec = hostlist[i];
    Tprintf("entry %d is '%s'\x0a", i, hostspec);
    if (hostspec[0] == '/') {
      struct sockaddr_un unaddr = { 0, { 0 } };
      unaddr.sun_family = 1;
      if (strlcpy(unaddr.sun_path, hostspec, (sizeof((unaddr.sun_path)))) >= (sizeof((unaddr.sun_path)))) {
        code = 36;
        goto cleanup;
      }
      code = add_addr_to_list(serverlist, UNIXSOCK, 1, (sizeof((unaddr))), (struct sockaddr *)&unaddr);
      if (code)
        goto cleanup;
      continue;
    }
    parse_uri_if_https(hostspec, &this_transport, &hostspec, &uri_path);
    default_port = (this_transport == HTTPS) ? 443 : udpport;
    code = k5_parse_host_string(hostspec, default_port, &host, &port_num);
    if (code == 0 && host == ((void *)0))
      code = 22;
    if (code)
      goto cleanup;
    code = add_host_to_list(serverlist, host, port_num, this_transport, 0, uri_path, -1);
    if (code)
      goto cleanup;
    free(host);
    host = ((void *)0);
  }
  cleanup:
  free(realmstr);
  free(host);
  profile_free_list(hostlist);
  return code;
}

c_fn static krb5_error_code locate_srv_dns_1(krb5_context context, const krb5_data * realm, const char * service, const char * protocol, struct serverlist * serverlist) {
  struct srv_dns_entry * head = ((void *)0);
  struct srv_dns_entry * entry = ((void *)0);
  krb5_error_code code = 0;
  k5_transport transport;
  char * sitename;
  code = get_sitename(context, realm, &sitename);
  if (code)
    return code;
  code = krb5int_make_srv_query_realm(context, realm, service, protocol, sitename, &head);
  free(sitename);
  if (code)
    return 0;
  if (head == ((void *)0))
    return 0;
  if (head->next == ((void *)0) && head->host[0] == '\x00') {
    code = (-1765328139L);
    goto cleanup;
  }
  for (entry = head; entry != ((void *)0); entry = entry->next) {
    transport = (strcmp(protocol, "_tcp") == 0) ? TCP : UDP;
    code = add_host_to_list(serverlist, entry->host, entry->port, transport, 0, ((void *)0), -1);
    if (code)
      goto cleanup;
  }
  cleanup:
  krb5int_free_srv_dns_data(head);
  return code;
}

c_global static const char * objdirs[2] = { "/usr/local/lib/krb5/plugins/libkrb5", ((void *)0) };

c_struct module_callback_data {
  int out_of_mem;
  struct serverlist * list;
};

c_fn static int module_callback(void * cbdata, int socktype, struct sockaddr * sa) {
  struct module_callback_data * d = cbdata;
  size_t addrlen;
  k5_transport transport;
  if (socktype != SOCK_STREAM && socktype != SOCK_DGRAM)
    return 0;
  if (sa->sa_family == 2)
    addrlen = (sizeof(struct sockaddr_in));
  else
    if (sa->sa_family == 10)
      addrlen = (sizeof(struct sockaddr_in6));
    else
      return 0;
  transport = (socktype == SOCK_STREAM) ? TCP : UDP;
  if (add_addr_to_list(d->list, transport, sa->sa_family, addrlen, sa) != 0) {
    d->out_of_mem = 1;
    return 1;
  }
  return 0;
}

c_fwd struct krb5plugin_service_locate_result;

c_fn static krb5_error_code module_locate_server(krb5_context ctx, const krb5_data * realm, struct serverlist * serverlist, enum locate_service_type svc, k5_transport transport) {
  struct krb5plugin_service_locate_result * res = ((void *)0);
  krb5_error_code code;
  struct krb5plugin_service_locate_ftable * vtbl = ((void *)0);
  void * * ptrs;
  char * realmz;
  size_t i;
  int socktype;
  struct module_callback_data cbdata = { 0, 0 };
  const char * msg;
  Tprintf("in module_locate_server\x0a");
  cbdata.list = serverlist;
  if (!((&ctx->libkrb5_plugins)->files != ((void *)0))) {
    code = krb5int_open_plugin_dirs(objdirs, ((void *)0), &ctx->libkrb5_plugins, &ctx->err);
    if (code)
      return (-1765328135L);
  }
  code = krb5int_get_plugin_dir_data(&ctx->libkrb5_plugins, "service_locator", &ptrs, &ctx->err);
  if (code) {
    Tprintf("error looking up plugin symbols: %s\x0a", (msg = krb5_get_error_message(ctx, code)));
    krb5_free_error_message(ctx, msg);
    return (-1765328135L);
  }
  if (realm->length >= (2147483647 * 2U + 1U)) {
    krb5int_free_plugin_dir_data(ptrs);
    return 12;
  }
  realmz = k5memdup0(realm->data, realm->length, &code);
  if (realmz == ((void *)0)) {
    krb5int_free_plugin_dir_data(ptrs);
    return code;
  }
  for (i = 0; ptrs[i]; i++) {
    void * blob;
    vtbl = ptrs[i];
    Tprintf("element %d is %p\x0a", i, ptrs[i]);
    code = vtbl->init(ctx, &blob);
    if (code)
      continue;
    socktype = (transport == TCP) ? SOCK_STREAM : SOCK_DGRAM;
    code = vtbl->lookup(blob, svc, realmz, socktype, 0, module_callback, &cbdata);
    if (code == 0 && transport == TCP_OR_UDP) {
      code = vtbl->lookup(blob, svc, realmz, SOCK_STREAM, 0, module_callback, &cbdata);
      if (code == (-1765328135L))
        code = 0;
    }
    vtbl->fini(blob);
    if (code == (-1765328135L)) {
      Tprintf("plugin doesn't handle this realm (KRB5_PLUGIN_NO_HANDLE)\x0a");
      continue;
    }
    if (code != 0) {
      Tprintf("plugin lookup routine returned error %d: %s\x0a", code, error_message(code));
      free(realmz);
      krb5int_free_plugin_dir_data(ptrs);
      return code;
    }
    break;
  }
  if (ptrs[i] == ((void *)0)) {
    Tprintf("ran off end of plugin list\x0a");
    free(realmz);
    krb5int_free_plugin_dir_data(ptrs);
    return (-1765328135L);
  }
  Tprintf("stopped with plugin #%d, res=%p\x0a", i, res);
  Tprintf("now have %lu addrs in list %p\x0a", (unsigned long)serverlist->nservers, serverlist);
  free(realmz);
  krb5int_free_plugin_dir_data(ptrs);
  return 0;
}

c_fn static krb5_error_code prof_locate_server(krb5_context context, const krb5_data * realm, struct serverlist * serverlist, enum locate_service_type svc, k5_transport transport) {
  const char * profname;
  int dflport = 0;
  struct servent * serv;
  switch (svc) {
  case locate_service_kdc:
    profname = "kdc";
  kdc_ports:
  dflport = 88;
  break;
  case locate_service_primary_kdc:
    profname = "primary_kdc";
  goto kdc_ports;
  case locate_service_kadmin:
    profname = "admin_server";
  dflport = 749;
  break;
  case locate_service_krb524:
    profname = "krb524_server";
  serv = getservbyname("krb524", "udp");
  dflport = serv ? serv->s_port : 4444;
  break;
  case locate_service_kpasswd:
    profname = "kpasswd_server";
  dflport = 464;
  break;
  default:
    return 16;
  }
  return locate_srv_conf_1(context, realm, profname, serverlist, transport, dflport);
}

c_fn static void parse_uri_fields(char * uri, k5_transport * transport_out, char * * host_out, int * primary_out) {
  k5_transport transport;
  int primary = 0;
  *transport_out = 0;
  *host_out = ((void *)0);
  *primary_out = -1;
  if (strncasecmp(uri, "krb5srv", 7) != 0)
    return;
  uri += 7;
  if (*uri != ':')
    return;
  uri++;
  if (*uri == '\x00')
    return;
  for (; *uri != ':' && *uri != '\x00'; uri++) {
    if (*uri == 'm' || *uri == 'M')
      primary = 1;
  }
  if (*uri != ':')
    return;
  uri++;
  if (strncasecmp(uri, "udp", 3) == 0) {
    transport = UDP;
    uri += 3;
  } else
    if (strncasecmp(uri, "tcp", 3) == 0) {
      transport = TCP;
      uri += 3;
    } else
      if (strncasecmp(uri, "kkdcp", 5) == 0) {
        transport = HTTPS;
        uri += 5;
      } else {
        return;
      }
  if (*uri != ':')
    return;
  *host_out = uri + 1;
  *transport_out = transport;
  *primary_out = primary;
}

c_fn static krb5_error_code locate_uri(krb5_context context, const krb5_data * realm, const char * req_service, struct serverlist * serverlist, k5_transport req_transport, int default_port, krb5_boolean primary_only) {
  krb5_error_code ret;
  k5_transport transport;
  k5_transport host_trans;
  struct srv_dns_entry * answers;
  struct srv_dns_entry * entry;
  char * host;
  char * sitename;
  char * host_field;
  const char * path;
  int port;
  int def_port;
  int primary;
  ret = get_sitename(context, realm, &sitename);
  if (ret)
    return ret;
  ret = k5_make_uri_query(context, realm, req_service, sitename, &answers);
  free(sitename);
  if (ret || answers == ((void *)0))
    return ret;
  for (entry = answers; entry != ((void *)0); entry = entry->next) {
    def_port = default_port;
    path = ((void *)0);
    parse_uri_fields(entry->host, &transport, &host_field, &primary);
    if (host_field == ((void *)0))
      continue;
    if (req_transport != TCP_OR_UDP && req_transport != transport)
      continue;
    if (transport == HTTPS) {
      host_trans = 0;
      def_port = 443;
      parse_uri_if_https(host_field, &host_trans, &host_field, &path);
      if (host_trans != HTTPS)
        continue;
    }
    ret = k5_parse_host_string(host_field, def_port, &host, &port);
    if (ret == 12)
      break;
    if (ret || host == ((void *)0)) {
      ret = 0;
      continue;
    }
    ret = add_host_to_list(serverlist, host, port, transport, 0, path, primary);
    free(host);
    if (ret)
      break;
  }
  krb5int_free_srv_dns_data(answers);
  return ret;
}

c_fn static krb5_error_code dns_locate_server_uri(krb5_context context, const krb5_data * realm, struct serverlist * serverlist, enum locate_service_type svc, k5_transport transport) {
  krb5_error_code ret;
  char * svcname;
  int def_port;
  krb5_boolean find_primary = 0;
  if (!_krb5_use_dns_kdc(context) || !use_dns_uri(context))
    return 0;
  switch (svc) {
  case locate_service_primary_kdc:
    find_primary = 1;
  case locate_service_kdc:
    svcname = "_kerberos";
  def_port = 88;
  break;
  case locate_service_kadmin:
    svcname = "_kerberos-adm";
  def_port = 749;
  break;
  case locate_service_kpasswd:
    svcname = "_kpasswd";
  def_port = 464;
  break;
  default:
    return 0;
  }
  ret = locate_uri(context, realm, svcname, serverlist, transport, def_port, find_primary);
  if (serverlist->nservers == 0)
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "No URI records found");
    } while (0);
  return ret;
}

c_fn static krb5_error_code dns_locate_server_srv(krb5_context context, const krb5_data * realm, struct serverlist * serverlist, enum locate_service_type svc, k5_transport transport) {
  const char * dnsname;
  int use_dns = _krb5_use_dns_kdc(context);
  krb5_error_code code;
  if (!use_dns)
    return 0;
  switch (svc) {
  case locate_service_kdc:
    dnsname = "_kerberos";
  break;
  case locate_service_primary_kdc:
    dnsname = "_kerberos-master";
  break;
  case locate_service_kadmin:
    dnsname = "_kerberos-adm";
  break;
  case locate_service_krb524:
    dnsname = "_krb524";
  break;
  case locate_service_kpasswd:
    dnsname = "_kpasswd";
  break;
  default:
    return 0;
  }
  code = 0;
  if (transport == UDP || transport == TCP_OR_UDP)
    code = locate_srv_dns_1(context, realm, dnsname, "_udp", serverlist);
  if ((transport == TCP || transport == TCP_OR_UDP) && code == 0)
    code = locate_srv_dns_1(context, realm, dnsname, "_tcp", serverlist);
  if (serverlist->nservers == 0)
    do {
      if (context->trace_callback != ((void *)0))
        krb5int_trace(context, "No SRV records found");
    } while (0);
  return code;
}

c_fn static krb5_error_code locate_server(krb5_context context, const krb5_data * realm, struct serverlist * serverlist, enum locate_service_type svc, k5_transport transport) {
  krb5_error_code ret;
  struct serverlist list = { ((void *)0), 0 };
  *serverlist = list;
  ret = module_locate_server(context, realm, &list, svc, transport);
  if (ret != (-1765328135L))
    goto done;
  ret = prof_locate_server(context, realm, &list, svc, transport);
  if (ret)
    goto done;
  if (list.nservers == 0) {
    ret = dns_locate_server_uri(context, realm, &list, svc, transport);
    if (ret)
      goto done;
  }
  if (list.nservers == 0)
    ret = dns_locate_server_srv(context, realm, &list, svc, transport);
  done:
  if (ret) {
    k5_free_serverlist(&list);
    return ret;
  }
  *serverlist = list;
  return 0;
}

c_fn krb5_error_code k5_locate_server(krb5_context context, const krb5_data * realm, struct serverlist * serverlist, enum locate_service_type svc, krb5_boolean no_udp) {
  krb5_error_code ret;
  k5_transport transport = no_udp ? TCP : TCP_OR_UDP;
  memset(serverlist, 0, (sizeof((*serverlist))));
  if (realm == ((void *)0) || realm->data == ((void *)0) || realm->data[0] == 0) {
    krb5_set_error_message(context, (-1765328164L), "Cannot find KDC for invalid realm name \"\"");
    return (-1765328164L);
  }
  ret = locate_server(context, realm, serverlist, svc, transport);
  if (ret)
    return ret;
  if (serverlist->nservers == 0) {
    k5_free_serverlist(serverlist);
    krb5_set_error_message(context, (-1765328230L), dcgettext("mit-krb5", "Cannot find KDC for realm \"%.*s\"", 5), realm->length, realm->data);
    return (-1765328230L);
  }
  return 0;
}

c_fn krb5_error_code k5_locate_kdc(krb5_context context, const krb5_data * realm, struct serverlist * serverlist, krb5_boolean get_primaries, krb5_boolean no_udp) {
  enum locate_service_type stype;
  stype = get_primaries ? locate_service_primary_kdc : locate_service_kdc;
  return k5_locate_server(context, realm, serverlist, stype, no_udp);
}

c_fn krb5_error_code k5_kdclist_create(struct kdclist * * kdcs_out) {
  struct kdclist * kdcs;
  *kdcs_out = ((void *)0);
  kdcs = malloc((sizeof((*kdcs))));
  if (kdcs == ((void *)0))
    return 12;
  kdcs->count = 0;
  kdcs->list = ((void *)0);
  *kdcs_out = kdcs;
  return 0;
}

c_fn krb5_error_code k5_kdclist_add(struct kdclist * kdcs, const krb5_data * realm, struct server_entry * server) {
  krb5_error_code ret;
  struct kdclist_entry * newptr;
  struct kdclist_entry * ent;
  newptr = realloc(kdcs->list, (kdcs->count + 1) * (sizeof((*kdcs->list))));
  if (newptr == ((void *)0))
    return 12;
  kdcs->list = newptr;
  ent = &kdcs->list[kdcs->count];
  ret = krb5int_copy_data_contents(((void *)0), realm, &ent->realm);
  if (ret)
    return ret;
  ent->server = *server;
  memset(server, 0, (sizeof((*server))));
  kdcs->count++;
  return 0;
}

c_fn static krb5_boolean mark_entry(struct kdclist_entry * ent, struct serverlist * primaries) {
  if (primaries->nservers == 0) {
    ent->server.primary = 1;
    return 0;
  }
  ent->server.primary = server_list_contains(primaries, &ent->server);
  return !ent->server.primary;
}

c_fn static krb5_boolean mark_matching_servers(struct kdclist * kdcs, size_t start, struct serverlist * primaries) {
  size_t i;
  struct kdclist_entry * ent = &kdcs->list[start];
  if (mark_entry(ent, primaries))
    return 1;
  for (i = start + 1; i < kdcs->count; i++) {
    if (kdcs->list[i].server.primary == 1)
      continue;
    if (kdcs->list[i].server.transport != ent->server.transport)
      continue;
    if (!data_eq(kdcs->list[i].realm, ent->realm))
      continue;
    if (mark_entry(&kdcs->list[i], primaries))
      return 1;
  }
  return 0;
}

c_fn krb5_boolean k5_kdclist_any_replicas(krb5_context context, struct kdclist * kdcs) {
  size_t i;
  struct kdclist_entry * ent;
  struct serverlist primaries;
  krb5_boolean found;
  for (i = 0; i < kdcs->count; i++) {
    if (kdcs->list[i].server.primary == 0)
      return 1;
  }
  for (i = 0; i < kdcs->count; i++) {
    ent = &kdcs->list[i];
    if (ent->server.primary == 1)
      continue;
    if (locate_server(context, &ent->realm, &primaries, locate_service_primary_kdc, ent->server.transport) != 0)
      return 0;
    found = mark_matching_servers(kdcs, i, &primaries);
    k5_free_serverlist(&primaries);
    if (found)
      return 1;
  }
  return 0;
}

c_fn void k5_kdclist_free(struct kdclist * kdcs) {
  size_t i;
  if (kdcs == ((void *)0))
    return;
  for (i = 0; i < kdcs->count; i++) {
    free(kdcs->list[i].realm.data);
    free(kdcs->list[i].server.hostname);
    free(kdcs->list[i].server.uri_path);
  }
  free(kdcs->list);
  free(kdcs);
}

c_tu_end sourceTU

end Krb5.LibKrb5Os.LocateKdc
