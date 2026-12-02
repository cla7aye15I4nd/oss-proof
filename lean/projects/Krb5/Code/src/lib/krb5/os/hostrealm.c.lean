import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Os.Hostrealm

open C99

c_tu_begin sourceTU "src/lib/krb5/os/hostrealm.c"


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

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strspn(const char * __s, const char * __accept);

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

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef __socklen_t socklen_t;

c_pp "extern int gethostname(char *, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gethostname(char * __name, size_t __len);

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

c_proto krb5_error_code krb5_get_default_realm(krb5_context context, char * * lrealm);

c_proto krb5_error_code krb5_set_default_realm(krb5_context context, const char * lrealm);

c_proto void krb5_free_default_realm(krb5_context context, char * lrealm);

c_proto krb5_error_code krb5_get_host_realm(krb5_context context, const char * host, char * * * realmsp);

c_proto krb5_error_code krb5_get_fallback_host_realm(krb5_context context, krb5_data * hdata, char * * * realmsp);

c_proto krb5_error_code krb5_free_host_realm(krb5_context context, char *const * realmlist);

c_typedef krb5_int32 krb5_prompt_type;

c_struct _krb5_trace_info {
  const char * message;
};

c_typedef struct _krb5_trace_info krb5_trace_info;

c_typedef void (*krb5_trace_callback)(krb5_context, const krb5_trace_info *, void *);

c_typedef krb5_error_code (*krb5_pre_send_fn)(krb5_context, void *, const krb5_data *, const krb5_data *, krb5_data * *, krb5_data * *);

c_typedef krb5_error_code (*krb5_post_recv_fn)(krb5_context, void *, krb5_error_code, const krb5_data *, const krb5_data *, const krb5_data *, krb5_data * *);

c_fwd struct krb5_plugin_vtable_st;

c_typedef struct krb5_plugin_vtable_st * krb5_plugin_vtable;

c_typedef krb5_error_code (*krb5_plugin_initvt_fn)(krb5_context, int, int, krb5_plugin_vtable);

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

c_fwd struct plugin_file_handle;

c_struct plugin_dir_handle {
  struct plugin_file_handle * * files;
};

c_fwd struct plugin_mapping;

c_struct plugin_interface {
  struct plugin_mapping * * modules;
  krb5_boolean configured;
};

c_proto krb5_error_code k5_plugin_load_all(krb5_context context, int interface_id, krb5_plugin_initvt_fn * * modules);

c_proto void k5_plugin_free_modules(krb5_context context, krb5_plugin_initvt_fn * modules);

c_proto krb5_error_code k5_plugin_register(krb5_context context, int interface_id, const char * modname, krb5_plugin_initvt_fn module);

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

c_proto krb5_error_code krb5int_get_fq_local_hostname(char * * arg0);

c_proto krb5_boolean k5_is_numeric_address(const char * name);

c_proto krb5_error_code k5_make_realmlist(const char * realm, char * * * realms_out);

c_proto void k5_hostrealm_free_context(krb5_context arg0);

c_proto krb5_error_code hostrealm_profile_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

c_proto krb5_error_code hostrealm_registry_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

c_proto krb5_error_code hostrealm_dns_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

c_proto krb5_error_code hostrealm_domain_initvt(krb5_context context, int maj_ver, int min_ver, krb5_plugin_vtable vtable);

c_proto extern int krb5int_getaddrinfo(const char * node, const char * service, const struct addrinfo * hints, struct addrinfo * * aip);

c_proto extern void krb5int_freeaddrinfo(struct addrinfo * ai);

c_fwd struct krb5_hostrealm_moddata_st;

c_typedef struct krb5_hostrealm_moddata_st * krb5_hostrealm_moddata;

c_typedef krb5_error_code (*krb5_hostrealm_init_fn)(krb5_context, krb5_hostrealm_moddata *);

c_typedef krb5_error_code (*krb5_hostrealm_host_realm_fn)(krb5_context, krb5_hostrealm_moddata, const char *, char * * *);

c_typedef krb5_error_code (*krb5_hostrealm_fallback_realm_fn)(krb5_context, krb5_hostrealm_moddata, const char *, char * * *);

c_typedef krb5_error_code (*krb5_hostrealm_default_realm_fn)(krb5_context, krb5_hostrealm_moddata, char * * *);

c_typedef void (*krb5_hostrealm_free_list_fn)(krb5_context, krb5_hostrealm_moddata, char * *);

c_typedef void (*krb5_hostrealm_fini_fn)(krb5_context, krb5_hostrealm_moddata);

c_struct krb5_hostrealm_vtable_st {
  const char * name;
  krb5_hostrealm_init_fn init;
  krb5_hostrealm_fini_fn fini;
  krb5_hostrealm_host_realm_fn host_realm;
  krb5_hostrealm_fallback_realm_fn fallback_realm;
  krb5_hostrealm_default_realm_fn default_realm;
  krb5_hostrealm_free_list_fn free_list;
};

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

c_pp "extern const __int32_t ** __ctype_tolower_loc(void) __attribute__((nothrow, const));"
c_proto extern const __int32_t * * __ctype_tolower_loc(void);

c_pp "extern int tolower(int) __attribute__((nothrow));"
c_proto extern int tolower(int __c);

c_pp "extern inline int tolower(int) __attribute__((gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int tolower(int __c) {"
c_pp "  return __c >= -128 && __c < 256 ? (*__ctype_tolower_loc())[__c] : __c;"
c_pp "}"

c_struct hostrealm_module_handle {
  struct krb5_hostrealm_vtable_st vt;
  krb5_hostrealm_moddata data;
};

c_fn static void free_handles(krb5_context context, struct hostrealm_module_handle * * handles) {
  struct hostrealm_module_handle * h;
  struct hostrealm_module_handle * * hp;
  if (handles == ((void *)0))
    return;
  for (hp = handles; *hp != ((void *)0); hp++) {
    h = *hp;
    if (h->vt.fini != ((void *)0))
      h->vt.fini(context, h->data);
    free(h);
  }
  free(handles);
}

c_fn static krb5_error_code get_modules(krb5_context context, krb5_plugin_initvt_fn * * modules_out) {
  krb5_error_code ret;
  const int intf = 6;
  *modules_out = ((void *)0);
  ret = k5_plugin_register(context, intf, "registry", hostrealm_registry_initvt);
  if (ret)
    return ret;
  ret = k5_plugin_register(context, intf, "profile", hostrealm_profile_initvt);
  if (ret)
    return ret;
  ret = k5_plugin_register(context, intf, "dns", hostrealm_dns_initvt);
  if (ret)
    return ret;
  ret = k5_plugin_register(context, intf, "domain", hostrealm_domain_initvt);
  if (ret)
    return ret;
  return k5_plugin_load_all(context, intf, modules_out);
}

c_fn static krb5_error_code load_hostrealm_modules(krb5_context context) {
  krb5_error_code ret;
  struct hostrealm_module_handle * * list = ((void *)0);
  struct hostrealm_module_handle * handle;
  krb5_plugin_initvt_fn * modules = ((void *)0);
  krb5_plugin_initvt_fn * mod;
  size_t count;
  ret = get_modules(context, &modules);
  if (ret != 0)
    goto cleanup;
  for (count = 0; modules[count] != ((void *)0); count++)
    ;
  list = k5alloc((count + 1) * (sizeof((*list))), &ret);
  if (list == ((void *)0))
    goto cleanup;
  count = 0;
  for (mod = modules; *mod != ((void *)0); mod++) {
    handle = k5alloc((sizeof((*handle))), &ret);
    if (handle == ((void *)0))
      goto cleanup;
    ret = (*mod)(context, 1, 1, (krb5_plugin_vtable)&handle->vt);
    if (ret != 0) {
      do {
        if (context->trace_callback != ((void *)0))
          krb5int_trace(context, "hostrealm module failed to init vtable: {kerr}", ret);
      } while (0);
      free(handle);
      continue;
    }
    handle->data = ((void *)0);
    if (handle->vt.init != ((void *)0)) {
      ret = handle->vt.init(context, &handle->data);
      if (ret != 0) {
        do {
          if (context->trace_callback != ((void *)0))
            krb5int_trace(context, "hostrealm module {str} failed to init: {kerr}", handle->vt.name, ret);
        } while (0);
        free(handle);
        continue;
      }
    }
    list[count++] = handle;
    list[count] = ((void *)0);
  }
  list[count] = ((void *)0);
  ret = 0;
  context->hostrealm_handles = list;
  list = ((void *)0);
  cleanup:
  k5_plugin_free_modules(context, modules);
  free_handles(context, list);
  return ret;
}

c_fn static krb5_error_code host_realm(krb5_context context, struct hostrealm_module_handle * h, const char * host, char * * * realms_out) {
  if (h->vt.host_realm == ((void *)0))
    return (-1765328135L);
  return h->vt.host_realm(context, h->data, host, realms_out);
}

c_fn static krb5_error_code fallback_realm(krb5_context context, struct hostrealm_module_handle * h, const char * host, char * * * realms_out) {
  if (h->vt.fallback_realm == ((void *)0))
    return (-1765328135L);
  return h->vt.fallback_realm(context, h->data, host, realms_out);
}

c_fn static krb5_error_code default_realm(krb5_context context, struct hostrealm_module_handle * h, char * * * realms_out) {
  if (h->vt.default_realm == ((void *)0))
    return (-1765328135L);
  return h->vt.default_realm(context, h->data, realms_out);
}

c_fn static void free_list(krb5_context context, struct hostrealm_module_handle * h, char * * list) {
  h->vt.free_list(context, h->data, list);
}

c_fn static krb5_error_code copy_list(char * * in, char * * * out) {
  size_t count;
  size_t i;
  char * * list;
  *out = ((void *)0);
  for (count = 0; in[count] != ((void *)0); count++)
    ;
  list = calloc(count + 1, (sizeof((*list))));
  if (list == ((void *)0))
    return 12;
  for (i = 0; i < count; i++) {
    list[i] = strdup(in[i]);
    if (list[i] == ((void *)0)) {
      krb5_free_host_realm(((void *)0), list);
      return 12;
    }
  }
  *out = list;
  return 0;
}

c_fn static krb5_error_code translate_gai_error(int num) {
  switch (num) {
  case -9:
    return 97;
  case -3:
    return 11;
  case -1:
    return 22;
  case -4:
    return (-1765328145L);
  case -6:
    return 97;
  case -10:
    return 12;
  case -5:
    return (-1765328144L);
  case -2:
    return (-1765328143L);
  case -12:
    return 22;
  case -8:
    return (-1765328142L);
  case -7:
    return 22;
  case -11:
    return (*__errno_location());
  }
  abort();
  return -1;
}

c_fn krb5_error_code krb5int_get_fq_local_hostname(char * * hostname_out) {
  struct addrinfo * ai;
  struct addrinfo hints;
  char buf[64];
  int err;
  *hostname_out = ((void *)0);
  if (gethostname(buf, (sizeof((buf)))) == -1)
    return (*__errno_location());
  memset(&hints, 0, (sizeof((hints))));
  hints.ai_flags = 2 | 32;
  err = krb5int_getaddrinfo(buf, ((void *)0), &hints, &ai);
  if (err)
    return translate_gai_error(err);
  if (ai->ai_canonname == ((void *)0)) {
    krb5int_freeaddrinfo(ai);
    return (-1765328145L);
  }
  *hostname_out = strdup(ai->ai_canonname);
  krb5int_freeaddrinfo(ai);
  return (*hostname_out == ((void *)0)) ? 12 : 0;
}

c_fn static krb5_error_code clean_hostname(krb5_context context, const char * host, char * * cleanname_out) {
  char * p;
  char * cleanname;
  krb5_error_code ret;
  size_t l;
  *cleanname_out = ((void *)0);
  if (host != ((void *)0)) {
    cleanname = strdup(host);
    if (cleanname == ((void *)0))
      return 12;
  } else {
    ret = krb5int_get_fq_local_hostname(&cleanname);
    if (ret)
      return ret;
  }
  for (p = cleanname; *p; p++) {
    if (((*__ctype_b_loc())[(int)(((unsigned char)*p))] & (unsigned short)_ISupper))
      *p = (__c_stmt_expr({ int __res; if ((sizeof(((unsigned char)*p))) > 1) { if (__builtin_constant_p((unsigned char)*p)) { int __c = ((unsigned char)*p); __res = __c < -128 || __c > 255 ? __c : (*__ctype_tolower_loc())[__c]; } else __res = tolower((unsigned char)*p); } else __res = (*__ctype_tolower_loc())[(int)((unsigned char)*p)]; __res; }));
  }
  l = strlen(cleanname);
  if (l > 0 && cleanname[l - 1] == '.')
    cleanname[l - 1] = '\x00';
  *cleanname_out = cleanname;
  return 0;
}

c_fn krb5_boolean k5_is_numeric_address(const char * name) {
  int ndots = 0;
  const char * p;
  if (strspn(name, "01234567890.") == strlen(name)) {
    for (p = name; *p; p++) {
      if (*p == '.')
        ndots++;
    }
    if (ndots == 3)
      return 1;
  }
  if ((const char *)(strchr(name, ':')) != ((void *)0))
    return 1;
  return 0;
}

c_fn krb5_error_code k5_make_realmlist(const char * realm, char * * * realms_out) {
  char * * realms;
  *realms_out = ((void *)0);
  realms = calloc(2, (sizeof((*realms))));
  if (realms == ((void *)0))
    return 12;
  realms[0] = strdup(realm);
  if (realms[0] == ((void *)0)) {
    free(realms);
    return 12;
  }
  *realms_out = realms;
  return 0;
}

c_fn krb5_error_code krb5_get_host_realm(krb5_context context, const char * host, char * * * realms_out) {
  krb5_error_code ret;
  struct hostrealm_module_handle * * hp;
  char * * realms;
  char * cleanname = ((void *)0);
  *realms_out = ((void *)0);
  if (context->hostrealm_handles == ((void *)0)) {
    ret = load_hostrealm_modules(context);
    if (ret)
      goto cleanup;
  }
  ret = clean_hostname(context, host, &cleanname);
  if (ret)
    goto cleanup;
  for (hp = context->hostrealm_handles; *hp != ((void *)0); hp++) {
    ret = host_realm(context, *hp, cleanname, &realms);
    if (ret == 0) {
      ret = copy_list(realms, realms_out);
      free_list(context, *hp, realms);
      goto cleanup;
    } else
      if (ret != (-1765328135L)) {
        goto cleanup;
      }
  }
  ret = k5_make_realmlist("", realms_out);
  cleanup:
  free(cleanname);
  return ret;
}

c_fn krb5_error_code krb5_get_fallback_host_realm(krb5_context context, krb5_data * hdata, char * * * realms_out) {
  krb5_error_code ret;
  struct hostrealm_module_handle * * hp;
  char * * realms;
  char * defrealm;
  char * host;
  char * cleanname = ((void *)0);
  *realms_out = ((void *)0);
  host = k5memdup0(hdata->data, hdata->length, &ret);
  if (host == ((void *)0))
    goto cleanup;
  ret = clean_hostname(context, host, &cleanname);
  free(host);
  if (ret)
    goto cleanup;
  if (context->hostrealm_handles == ((void *)0)) {
    ret = load_hostrealm_modules(context);
    if (ret)
      goto cleanup;
  }
  for (hp = context->hostrealm_handles; *hp != ((void *)0); hp++) {
    ret = fallback_realm(context, *hp, cleanname, &realms);
    if (ret == 0) {
      ret = copy_list(realms, realms_out);
      free_list(context, *hp, realms);
      goto cleanup;
    } else
      if (ret != (-1765328135L)) {
        goto cleanup;
      }
  }
  ret = krb5_get_default_realm(context, &defrealm);
  if (ret)
    goto cleanup;
  ret = k5_make_realmlist(defrealm, realms_out);
  krb5_free_default_realm(context, defrealm);
  cleanup:
  free(cleanname);
  return ret;
}

c_fn krb5_error_code krb5_free_host_realm(krb5_context context, char *const * list) {
  char *const * p;
  for (p = list; p != ((void *)0) && *p != ((void *)0); p++)
    free(*p);
  free((char * *)list);
  return 0;
}

c_fn static krb5_error_code get_default_realm(krb5_context context, char * * realm_out) {
  krb5_error_code ret;
  struct hostrealm_module_handle * * hp;
  char * * realms;
  *realm_out = ((void *)0);
  if (context->hostrealm_handles == ((void *)0)) {
    ret = load_hostrealm_modules(context);
    if (ret)
      return ret;
  }
  for (hp = context->hostrealm_handles; *hp != ((void *)0); hp++) {
    ret = default_realm(context, *hp, &realms);
    if (ret == 0) {
      if (*realms == ((void *)0)) {
        ret = (-1765328160L);
      } else {
        *realm_out = strdup(realms[0]);
        if (*realm_out == ((void *)0))
          ret = 12;
      }
      free_list(context, *hp, realms);
      return ret;
    } else
      if (ret != (-1765328135L)) {
        return ret;
      }
  }
  return (-1765328160L);
}

c_fn krb5_error_code krb5_get_default_realm(krb5_context context, char * * realm_out) {
  krb5_error_code ret;
  *realm_out = ((void *)0);
  if (context == ((void *)0) || context->magic != (-1760647388L))
    return (-1760647388L);
  if (context->default_realm == ((void *)0)) {
    ret = get_default_realm(context, &context->default_realm);
    if (ret)
      return ret;
  }
  *realm_out = strdup(context->default_realm);
  return (*realm_out == ((void *)0)) ? 12 : 0;
}

c_fn krb5_error_code krb5_set_default_realm(krb5_context context, const char * realm) {
  if (context == ((void *)0) || context->magic != (-1760647388L))
    return (-1760647388L);
  if (context->default_realm != ((void *)0)) {
    free(context->default_realm);
    context->default_realm = ((void *)0);
  }
  if (realm != ((void *)0)) {
    context->default_realm = strdup(realm);
    if (context->default_realm == ((void *)0))
      return 12;
  }
  return 0;
}

c_fn void krb5_free_default_realm(krb5_context context, char * realm) {
  free(realm);
}

c_fn void k5_hostrealm_free_context(krb5_context context) {
  free_handles(context, context->hostrealm_handles);
  context->hostrealm_handles = ((void *)0);
}

c_tu_end sourceTU

end Krb5.LibKrb5Os.Hostrealm
