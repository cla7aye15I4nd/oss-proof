import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKdb.KdbConvert

open C99

c_tu_begin sourceTU "src/lib/kdb/kdb_convert.c"


c_typedef unsigned int __u_int;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __u_int u_int;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef __int16_t int16_t;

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

c_pp "extern char * strncpy(char *restrict, const char *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern char * strncpy(char * __dest, const char * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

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
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 376, __PRETTY_FUNCTION__); }));
}

c_fn static inline void k5_mutex_unlock(k5_mutex_t * m) {
  int r = k5_os_mutex_unlock(m);
  if (r != 0) {
    fprintf(stderr, "k5_mutex_unlock: Received error %d (%s)\x0a", r, strerror(r));
  }
  ((void)(sizeof((__assert_single_arg(r == 0)))), __c_stmt_expr({ if (r == 0) { } else __assert_fail("r == 0", "../../include/k5-thread.h", 388, __PRETTY_FUNCTION__); }));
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

c_typedef int16_t krb5_int16;

c_typedef uint16_t krb5_ui_2;

c_typedef int32_t krb5_int32;

c_typedef uint32_t krb5_ui_4;

c_typedef unsigned int krb5_boolean;

c_typedef unsigned int krb5_kvno;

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

c_fwd struct _krb5_context;

c_typedef struct _krb5_context * krb5_context;

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

c_proto krb5_error_code krb5_parse_name(krb5_context context, const char * name, krb5_principal * principal_out);

c_proto void krb5_free_principal(krb5_context context, krb5_principal val);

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

c_fwd struct _krb5_key_data;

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

c_enum iprop_role { IPROP_NULL = 0, IPROP_PRIMARY = 1, IPROP_REPLICA = 2 };

c_typedef enum iprop_role iprop_role;

c_typedef int bool_t;

c_typedef struct {
  u_int utf8str_t_len;
  char * utf8str_t_val;
} utf8str_t;

c_typedef uint32_t kdb_sno_t;

c_struct kdbe_time_t {
  uint32_t seconds;
  uint32_t useconds;
};

c_typedef struct kdbe_time_t kdbe_time_t;

c_struct kdbe_key_t {
  int32_t k_ver;
  int32_t k_kvno;
  struct {
    u_int k_enctype_len;
    int32_t * k_enctype_val;
  } k_enctype;
  struct {
    u_int k_contents_len;
    utf8str_t * k_contents_val;
  } k_contents;
};

c_typedef struct kdbe_key_t kdbe_key_t;

c_struct kdbe_data_t {
  int32_t k_magic;
  utf8str_t k_data;
};

c_typedef struct kdbe_data_t kdbe_data_t;

c_struct kdbe_princ_t {
  utf8str_t k_realm;
  struct {
    u_int k_components_len;
    kdbe_data_t * k_components_val;
  } k_components;
  int32_t k_nametype;
};

c_typedef struct kdbe_princ_t kdbe_princ_t;

c_struct kdbe_tl_t {
  int16_t tl_type;
  struct {
    u_int tl_data_len;
    char * tl_data_val;
  } tl_data;
};

c_typedef struct kdbe_tl_t kdbe_tl_t;

c_typedef struct {
  u_int kdbe_pw_hist_t_len;
  kdbe_key_t * kdbe_pw_hist_t_val;
} kdbe_pw_hist_t;

c_enum kdbe_attr_type_t {
  AT_ATTRFLAGS = 0,
  AT_MAX_LIFE = 1,
  AT_MAX_RENEW_LIFE = 2,
  AT_EXP = 3,
  AT_PW_EXP = 4,
  AT_LAST_SUCCESS = 5,
  AT_LAST_FAILED = 6,
  AT_FAIL_AUTH_COUNT = 7,
  AT_PRINC = 8,
  AT_KEYDATA = 9,
  AT_TL_DATA = 10,
  AT_LEN = 11,
  AT_MOD_PRINC = 12,
  AT_MOD_TIME = 13,
  AT_MOD_WHERE = 14,
  AT_PW_LAST_CHANGE = 15,
  AT_PW_POLICY = 16,
  AT_PW_POLICY_SWITCH = 17,
  AT_PW_HIST_KVNO = 18,
  AT_PW_HIST = 19
};

c_typedef enum kdbe_attr_type_t kdbe_attr_type_t;

c_struct kdbe_val_t {
  kdbe_attr_type_t av_type;
  union {
    uint32_t av_attrflags;
    uint32_t av_max_life;
    uint32_t av_max_renew_life;
    uint32_t av_exp;
    uint32_t av_pw_exp;
    uint32_t av_last_success;
    uint32_t av_last_failed;
    uint32_t av_fail_auth_count;
    kdbe_princ_t av_princ;
    struct {
      u_int av_keydata_len;
      kdbe_key_t * av_keydata_val;
    } av_keydata;
    struct {
      u_int av_tldata_len;
      kdbe_tl_t * av_tldata_val;
    } av_tldata;
    int16_t av_len;
    uint32_t av_pw_last_change;
    kdbe_princ_t av_mod_princ;
    uint32_t av_mod_time;
    utf8str_t av_mod_where;
    utf8str_t av_pw_policy;
    bool_t av_pw_policy_switch;
    uint32_t av_pw_hist_kvno;
    struct {
      u_int av_pw_hist_len;
      kdbe_pw_hist_t * av_pw_hist_val;
    } av_pw_hist;
    struct {
      u_int av_extension_len;
      char * av_extension_val;
    } av_extension;
  } kdbe_val_t_u;
};

c_typedef struct kdbe_val_t kdbe_val_t;

c_typedef struct {
  u_int kdbe_t_len;
  kdbe_val_t * kdbe_t_val;
} kdbe_t;

c_struct kdb_incr_update_t {
  utf8str_t kdb_princ_name;
  kdb_sno_t kdb_entry_sno;
  kdbe_time_t kdb_time;
  kdbe_t kdb_update;
  bool_t kdb_deleted;
  bool_t kdb_commit;
  struct {
    u_int kdb_kdcs_seen_by_len;
    utf8str_t * kdb_kdcs_seen_by_val;
  } kdb_kdcs_seen_by;
  struct {
    u_int kdb_futures_len;
    char * kdb_futures_val;
  } kdb_futures;
};

c_typedef struct kdb_incr_update_t kdb_incr_update_t;

c_struct _krb5_tl_data {
  struct _krb5_tl_data * tl_data_next;
  krb5_int16 tl_data_type;
  krb5_ui_2 tl_data_length;
  krb5_octet * tl_data_contents;
};

c_typedef struct _krb5_tl_data krb5_tl_data;

c_struct _krb5_key_data {
  krb5_int16 key_data_ver;
  krb5_ui_2 key_data_kvno;
  krb5_int16 key_data_type[2];
  krb5_ui_2 key_data_length[2];
  krb5_octet * key_data_contents[2];
};

c_typedef struct _krb5_key_data krb5_key_data;

c_struct _krb5_db_entry_new {
  krb5_magic magic;
  krb5_ui_2 len;
  krb5_ui_4 mask;
  krb5_flags attributes;
  krb5_deltat max_life;
  krb5_deltat max_renewable_life;
  krb5_timestamp expiration;
  krb5_timestamp pw_expiration;
  krb5_timestamp last_success;
  krb5_timestamp last_failed;
  krb5_kvno fail_auth_count;
  krb5_int16 n_tl_data;
  krb5_int16 n_key_data;
  krb5_ui_2 e_length;
  krb5_octet * e_data;
  krb5_principal princ;
  krb5_tl_data * tl_data;
  krb5_key_data * key_data;
};

c_typedef struct _krb5_db_entry_new krb5_db_entry;

c_proto krb5_error_code krb5_db_get_principal(krb5_context kcontext, krb5_const_principal search_for, unsigned int flags, krb5_db_entry * * entry);

c_proto void krb5_db_free_principal(krb5_context kcontext, krb5_db_entry * entry);

c_proto krb5_error_code krb5_dbe_lookup_mod_princ_data(krb5_context context, krb5_db_entry * entry, krb5_timestamp * mod_time, krb5_principal * mod_princ);

c_proto krb5_error_code krb5_dbe_update_last_pwd_change(krb5_context context, krb5_db_entry * entry, krb5_timestamp stamp);

c_proto krb5_error_code krb5_dbe_update_mod_princ_data(krb5_context context, krb5_db_entry * entry, krb5_timestamp mod_date, krb5_const_principal mod_princ);

c_proto krb5_error_code krb5_dbe_lookup_last_pwd_change(krb5_context context, krb5_db_entry * entry, krb5_timestamp * stamp);

c_proto krb5_error_code krb5_dbe_update_tl_data(krb5_context context, krb5_db_entry * entry, krb5_tl_data * new_tl_data);

c_proto krb5_error_code ulog_conv_2logentry(krb5_context context, krb5_db_entry * entry, kdb_incr_update_t * update);

c_proto krb5_error_code ulog_conv_2dbentry(krb5_context context, krb5_db_entry * * entry, kdb_incr_update_t * update);

c_proto void ulog_free_entries(kdb_incr_update_t * updates, int no_of_updates);

c_struct kdb_hlog {
  uint32_t kdb_hmagic;
  uint16_t db_version_num;
  uint32_t kdb_num;
  kdbe_time_t kdb_first_time;
  kdbe_time_t kdb_last_time;
  kdb_sno_t kdb_first_sno;
  kdb_sno_t kdb_last_sno;
  uint16_t kdb_state;
  uint16_t kdb_block;
};

c_typedef struct kdb_hlog kdb_hlog_t;

c_struct kdb_ent_header {
  uint32_t kdb_umagic;
  kdb_sno_t kdb_entry_sno;
  kdbe_time_t kdb_time;
  bool_t kdb_commit;
  uint32_t kdb_entry_size;
  uint8_t entry_data[4];
};

c_typedef struct kdb_ent_header kdb_ent_header_t;

c_struct _kdb_log_context {
  iprop_role iproprole;
  kdb_hlog_t * ulog;
  uint32_t ulogentries;
  int ulogfd;
};

c_fn static inline uint8_t * ulog_record_ptr(kdb_hlog_t * ulog, size_t i, size_t bsize) {
  return (uint8_t *)ulog + (sizeof((*ulog))) + i * bsize;
}

c_fn static inline kdb_ent_header_t * ulog_index(kdb_hlog_t * ulog, size_t i) {
  return (void *)ulog_record_ptr(ulog, i, ulog->kdb_block);
}

c_typedef enum { REG_PRINC = 0, MOD_PRINC = 1 } princ_type;

c_fn static void find_changed_attrs(krb5_db_entry * current, krb5_db_entry * new, krb5_boolean exclude_nra, kdbe_attr_type_t * attrs, int * nattrs) {
  int i = 0;
  int j = 0;
  krb5_tl_data * first;
  krb5_tl_data * second;
  if (current->attributes != new->attributes)
    attrs[i++] = AT_ATTRFLAGS;
  if (current->max_life != new->max_life)
    attrs[i++] = AT_MAX_LIFE;
  if (current->max_renewable_life != new->max_renewable_life)
    attrs[i++] = AT_MAX_RENEW_LIFE;
  if (current->expiration != new->expiration)
    attrs[i++] = AT_EXP;
  if (current->pw_expiration != new->pw_expiration)
    attrs[i++] = AT_PW_EXP;
  if (!exclude_nra) {
    if (current->last_success != new->last_success)
      attrs[i++] = AT_LAST_SUCCESS;
    if (current->last_failed != new->last_failed)
      attrs[i++] = AT_LAST_FAILED;
    if (current->fail_auth_count != new->fail_auth_count)
      attrs[i++] = AT_FAIL_AUTH_COUNT;
  }
  if ((current->princ->type == new->princ->type) && (current->princ->length == new->princ->length)) {
    if ((current->princ->realm.length == new->princ->realm.length) && strncmp(current->princ->realm.data, new->princ->realm.data, current->princ->realm.length)) {
      for (j = 0; j < current->princ->length; j++) {
        if ((current->princ->data[j].data != ((void *)0)) && (strncmp(current->princ->data[j].data, new->princ->data[j].data, current->princ->data[j].length))) {
          attrs[i++] = AT_PRINC;
          break;
        }
      }
    } else {
      attrs[i++] = AT_PRINC;
    }
  } else {
    attrs[i++] = AT_PRINC;
  }
  if (current->n_key_data == new->n_key_data) {
    for (j = 0; j < new->n_key_data; j++) {
      if (current->key_data[j].key_data_kvno != new->key_data[j].key_data_kvno) {
        attrs[i++] = AT_KEYDATA;
        break;
      }
    }
  } else {
    attrs[i++] = AT_KEYDATA;
  }
  if (current->n_tl_data == new->n_tl_data) {
    for (first = current->tl_data, second = new->tl_data; first; first = first->tl_data_next, second = second->tl_data_next) {
      if ((first->tl_data_length == second->tl_data_length) && (first->tl_data_type == second->tl_data_type)) {
        if ((memcmp((char *)first->tl_data_contents, (char *)second->tl_data_contents, first->tl_data_length)) != 0) {
          attrs[i++] = AT_TL_DATA;
          break;
        }
      } else {
        attrs[i++] = AT_TL_DATA;
        break;
      }
    }
  } else {
    attrs[i++] = AT_TL_DATA;
  }
  if (current->len != new->len)
    attrs[i++] = AT_LEN;
  *nattrs = i;
}

c_fn static int data_to_utf8str(utf8str_t * u, krb5_data d) {
  u->utf8str_t_len = d.length;
  if (d.data) {
    u->utf8str_t_val = malloc(d.length);
    if (u->utf8str_t_val == ((void *)0))
      return -1;
    memcpy(u->utf8str_t_val, d.data, d.length);
  } else
    u->utf8str_t_val = ((void *)0);
  return 0;
}

c_fn static krb5_error_code conv_princ_2ulog(krb5_principal princ, kdb_incr_update_t * upd, int cnt, princ_type tp) {
  int i = 0;
  kdbe_princ_t * p;
  kdbe_data_t * components;
  if ((upd == ((void *)0)) || !princ)
    return ((-1765328324L));
  switch (tp) {
  case REG_PRINC:
  case MOD_PRINC:
    p = &((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[cnt].kdbe_val_t_u.av_princ;
  p->k_nametype = (int32_t)princ->type;
  if (data_to_utf8str(&p->k_realm, princ->realm) < 0) {
    return 12;
  }
  p->k_components.k_components_len = princ->length;
  p->k_components.k_components_val = components = malloc(princ->length * (sizeof(kdbe_data_t)));
  if (p->k_components.k_components_val == ((void *)0)) {
    free(p->k_realm.utf8str_t_val);
    p->k_realm.utf8str_t_val = ((void *)0);
    return (12);
  }
  memset(components, 0, princ->length * (sizeof(kdbe_data_t)));
  for (i = 0; i < princ->length; i++)
    components[i].k_data.utf8str_t_val = ((void *)0);
  for (i = 0; i < princ->length; i++) {
    components[i].k_magic = princ->data[i].magic;
    if (data_to_utf8str(&components[i].k_data, princ->data[i]) < 0) {
      int j;
      for (j = 0; j < i; j++) {
        free(components[j].k_data.utf8str_t_val);
        components[j].k_data.utf8str_t_val = ((void *)0);
      }
      free(components);
      p->k_components.k_components_val = ((void *)0);
      free(p->k_realm.utf8str_t_val);
      p->k_realm.utf8str_t_val = ((void *)0);
      return 12;
    }
  }
  break;
  default:
    break;
  }
  return (0);
}

c_fn static void set_from_utf8str(krb5_data * d, utf8str_t u) {
  if (u.utf8str_t_len > 2147483647 - 1) {
    d->data = ((void *)0);
    return;
  }
  d->length = u.utf8str_t_len;
  d->data = malloc(d->length + 1);
  if (d->data == ((void *)0))
    return;
  if (d->length)
    strncpy(d->data, u.utf8str_t_val, d->length);
  d->data[d->length] = 0;
}

c_fn static krb5_principal conv_princ_2db(krb5_context context, kdbe_princ_t * kdbe_princ) {
  unsigned int i;
  int j;
  krb5_principal princ;
  kdbe_data_t * components;
  princ = calloc(1, (sizeof(krb5_principal_data)));
  if (princ == ((void *)0)) {
    return ((void *)0);
  }
  princ->length = 0;
  princ->data = ((void *)0);
  components = kdbe_princ->k_components.k_components_val;
  princ->type = (krb5_int32)kdbe_princ->k_nametype;
  princ->realm.data = ((void *)0);
  set_from_utf8str(&princ->realm, kdbe_princ->k_realm);
  if (princ->realm.data == ((void *)0))
    goto error;
  princ->data = calloc(kdbe_princ->k_components.k_components_len, (sizeof(krb5_data)));
  if (princ->data == ((void *)0))
    goto error;
  for (i = 0; i < kdbe_princ->k_components.k_components_len; i++)
    princ->data[i].data = ((void *)0);
  princ->length = (krb5_int32)kdbe_princ->k_components.k_components_len;
  for (j = 0; j < princ->length; j++) {
    princ->data[j].magic = components[j].k_magic;
    set_from_utf8str(&princ->data[j], components[j].k_data);
    if (princ->data[j].data == ((void *)0))
      goto error;
  }
  return princ;
  error:
  krb5_free_principal(context, princ);
  return ((void *)0);
}

c_fn krb5_error_code ulog_conv_2logentry(krb5_context context, krb5_db_entry * entry, kdb_incr_update_t * update) {
  int i;
  int j;
  int cnt;
  int final;
  int nattrs;
  int tmpint;
  krb5_principal tmpprinc;
  krb5_tl_data * newtl;
  krb5_db_entry * curr;
  krb5_error_code ret;
  kdbe_attr_type_t * attr_types;
  int kadm_data_yes;
  nattrs = tmpint = 0;
  final = -1;
  kadm_data_yes = 0;
  attr_types = ((void *)0);
  if ((update->kdb_update.kdbe_t_val = (kdbe_val_t *)malloc(2048)) == ((void *)0)) {
    return (12);
  }
  if ((attr_types = (kdbe_attr_type_t *)malloc((sizeof(kdbe_attr_type_t)) * 20)) == ((void *)0)) {
    return (12);
  }
  ret = krb5_db_get_principal(context, entry->princ, 0, &curr);
  if (ret && ret != (-1780008443L)) {
    free(attr_types);
    return (ret);
  }
  if (ret == (-1780008443L)) {
    while (nattrs < 20 - 8) {
      attr_types[nattrs] = nattrs;
      nattrs++;
    }
  } else {
    find_changed_attrs(curr, entry, 1, attr_types, &nattrs);
    krb5_db_free_principal(context, curr);
  }
  for (i = 0; i < nattrs; i++) {
    switch (attr_types[i]) {
    case AT_ATTRFLAGS:
      if (entry->attributes >= 0) {
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_ATTRFLAGS;
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_attrflags = (uint32_t)entry->attributes;
      }
    break;
    case AT_MAX_LIFE:
      if (entry->max_life >= 0) {
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_MAX_LIFE;
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_max_life = (uint32_t)entry->max_life;
      }
    break;
    case AT_MAX_RENEW_LIFE:
      if (entry->max_renewable_life >= 0) {
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_MAX_RENEW_LIFE;
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_max_renew_life = (uint32_t)entry->max_renewable_life;
      }
    break;
    case AT_EXP:
      if (entry->expiration >= 0) {
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_EXP;
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_exp = (uint32_t)entry->expiration;
      }
    break;
    case AT_PW_EXP:
      if (entry->pw_expiration >= 0) {
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_PW_EXP;
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_pw_exp = (uint32_t)entry->pw_expiration;
      }
    break;
    case AT_PRINC:
      if (entry->princ->length > 0) {
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_PRINC;
        if ((ret = conv_princ_2ulog(entry->princ, update, final, REG_PRINC))) {
          free(attr_types);
          return (ret);
        }
      }
    break;
    case AT_KEYDATA:
      if (entry->n_key_data >= 0) {
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_KEYDATA;
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_len = entry->n_key_data;
        ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val = malloc(entry->n_key_data * (sizeof(kdbe_key_t)));
        if (((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val == ((void *)0)) {
          free(attr_types);
          return (12);
        }
        for (j = 0; j < entry->n_key_data; j++) {
          ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_ver = entry->key_data[j].key_data_ver;
          ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_kvno = entry->key_data[j].key_data_kvno;
          ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_enctype.k_enctype_len = entry->key_data[j].key_data_ver;
          ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_len = entry->key_data[j].key_data_ver;
          ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_enctype.k_enctype_val = malloc(entry->key_data[j].key_data_ver * (sizeof(int32_t)));
          if (((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_enctype.k_enctype_val == ((void *)0)) {
            free(attr_types);
            return (12);
          }
          ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_val = malloc(entry->key_data[j].key_data_ver * (sizeof(utf8str_t)));
          if (((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_val == ((void *)0)) {
            free(attr_types);
            return (12);
          }
          for (cnt = 0; cnt < entry->key_data[j].key_data_ver; cnt++) {
            ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_enctype.k_enctype_val[cnt] = entry->key_data[j].key_data_type[cnt];
            ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_val[cnt].utf8str_t_len = entry->key_data[j].key_data_length[cnt];
            ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_val[cnt].utf8str_t_val = malloc(entry->key_data[j].key_data_length[cnt] * (sizeof(char)));
            if (((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_val[cnt].utf8str_t_val == ((void *)0)) {
              free(attr_types);
              return (12);
            }
            (void)memcpy(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_val[cnt].utf8str_t_val, entry->key_data[j].key_data_contents[cnt], entry->key_data[j].key_data_length[cnt]);
          }
        }
      }
    break;
    case AT_TL_DATA:
      ret = krb5_dbe_lookup_last_pwd_change(context, entry, &tmpint);
    if (ret == 0) {
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_PW_LAST_CHANGE;
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_pw_last_change = tmpint;
    }
    tmpint = 0;
    if (!(ret = krb5_dbe_lookup_mod_princ_data(context, entry, &tmpint, &tmpprinc))) {
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_MOD_PRINC;
      ret = conv_princ_2ulog(tmpprinc, update, final, MOD_PRINC);
      krb5_free_principal(context, tmpprinc);
      if (ret) {
        free(attr_types);
        return (ret);
      }
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_MOD_TIME;
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_mod_time = tmpint;
    }
    newtl = entry->tl_data;
    while (newtl) {
      switch (newtl->tl_data_type) {
      case 1:
      case 2:
        break;
      case 3:
      default:
        if (kadm_data_yes == 0) {
          ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_TL_DATA;
          ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_len = 0;
          ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_val = malloc(entry->n_tl_data * (sizeof(kdbe_tl_t)));
          if (((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_val == ((void *)0)) {
            free(attr_types);
            return (12);
          }
          kadm_data_yes = 1;
        }
      tmpint = ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_len;
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_len++;
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_val[tmpint].tl_type = newtl->tl_data_type;
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_val[tmpint].tl_data.tl_data_len = newtl->tl_data_length;
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_val[tmpint].tl_data.tl_data_val = malloc(newtl->tl_data_length * (sizeof(char)));
      if (((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_val[tmpint].tl_data.tl_data_val == ((void *)0)) {
        free(attr_types);
        return (12);
      }
      (void)memcpy(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_tldata.av_tldata_val[tmpint].tl_data.tl_data_val, newtl->tl_data_contents, newtl->tl_data_length);
      break;
      }
      newtl = newtl->tl_data_next;
    }
    break;
    case AT_LEN:
      ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[++final].av_type = AT_LEN;
    ((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[final].kdbe_val_t_u.av_len = (int16_t)entry->len;
    break;
    default:
      break;
    }
  }
  free(attr_types);
  update->kdb_update.kdbe_t_len = ++final;
  return (0);
}

c_fn krb5_error_code ulog_conv_2dbentry(krb5_context context, krb5_db_entry * * entry, kdb_incr_update_t * update) {
  krb5_db_entry * ent = ((void *)0);
  int replica;
  krb5_principal mod_princ = ((void *)0);
  int i;
  int j;
  int cnt = 0;
  int mod_time = 0;
  int nattrs;
  krb5_principal dbprinc;
  char * dbprincstr = ((void *)0);
  krb5_tl_data newtl;
  krb5_error_code ret;
  unsigned int prev_n_keys = 0;
  krb5_boolean is_add;
  void * newptr;
  *entry = ((void *)0);
  replica = (context->kdblog_context != ((void *)0)) && (context->kdblog_context->iproprole == IPROP_REPLICA);
  nattrs = update->kdb_update.kdbe_t_len;
  dbprincstr = k5memdup0(update->kdb_princ_name.utf8str_t_val, update->kdb_princ_name.utf8str_t_len, &ret);
  if (dbprincstr == ((void *)0))
    goto cleanup;
  ret = krb5_parse_name(context, dbprincstr, &dbprinc);
  free(dbprincstr);
  if (ret)
    goto cleanup;
  ret = krb5_db_get_principal(context, dbprinc, 0, &ent);
  krb5_free_principal(context, dbprinc);
  if (ret && ret != (-1780008443L))
    goto cleanup;
  is_add = (ret == (-1780008443L));
  if (is_add) {
    ent = calloc(1, (sizeof((*ent))));
    if (ent == ((void *)0))
      return (12);
    ent->n_tl_data = 0;
  }
  for (i = 0; i < nattrs; i++) {
    krb5_principal tmpprinc = ((void *)0);
    switch (((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].av_type) {
    case AT_ATTRFLAGS:
      ent->attributes = (krb5_flags)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_attrflags;
    break;
    case AT_MAX_LIFE:
      ent->max_life = (krb5_deltat)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_max_life;
    break;
    case AT_MAX_RENEW_LIFE:
      ent->max_renewable_life = (krb5_deltat)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_max_renew_life;
    break;
    case AT_EXP:
      ent->expiration = (krb5_timestamp)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_exp;
    break;
    case AT_PW_EXP:
      ent->pw_expiration = (krb5_timestamp)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_pw_exp;
    break;
    case AT_LAST_SUCCESS:
      if (!replica)
        ent->last_success = (krb5_timestamp)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_last_success;
    break;
    case AT_LAST_FAILED:
      if (!replica)
        ent->last_failed = (krb5_timestamp)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_last_failed;
    break;
    case AT_FAIL_AUTH_COUNT:
      if (!replica)
        ent->fail_auth_count = (krb5_kvno)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_fail_auth_count;
    break;
    case AT_PRINC:
      tmpprinc = conv_princ_2db(context, &(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_princ);
    if (tmpprinc == ((void *)0)) {
      ret = 12;
      goto cleanup;
    }
    krb5_free_principal(context, ent->princ);
    ent->princ = tmpprinc;
    break;
    case AT_KEYDATA:
      if (!is_add)
        prev_n_keys = ent->n_key_data;
      else
        prev_n_keys = 0;
    ent->n_key_data = (krb5_int16)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_keydata.av_keydata_len;
    if (is_add)
      ent->key_data = ((void *)0);
    newptr = realloc(ent->key_data, (ent->n_key_data + 1) * (sizeof(krb5_key_data)));
    if (newptr == ((void *)0)) {
      ret = 12;
      goto cleanup;
    }
    ent->key_data = newptr;
    for (j = prev_n_keys; j < ent->n_key_data; j++) {
      for (cnt = 0; cnt < 2; cnt++) {
        ent->key_data[j].key_data_contents[cnt] = ((void *)0);
      }
    }
    for (j = 0; j < ent->n_key_data; j++) {
      krb5_key_data * kp = &ent->key_data[j];
      kdbe_key_t * kv = &((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_keydata.av_keydata_val[j];
      kp->key_data_ver = (krb5_int16)kv->k_ver;
      kp->key_data_kvno = (krb5_ui_2)kv->k_kvno;
      if (kp->key_data_ver < 1 || kp->key_data_ver > 2 || (u_int)kp->key_data_ver > kv->k_enctype.k_enctype_len || (u_int)kp->key_data_ver > kv->k_contents.k_contents_len) {
        ret = 22;
        goto cleanup;
      }
      for (cnt = 0; cnt < kp->key_data_ver; cnt++) {
        kp->key_data_type[cnt] = (krb5_int16)kv->k_enctype.k_enctype_val[cnt];
        kp->key_data_length[cnt] = (krb5_int16)kv->k_contents.k_contents_val[cnt].utf8str_t_len;
        newptr = realloc(kp->key_data_contents[cnt], kp->key_data_length[cnt]);
        if (newptr == ((void *)0)) {
          ret = 12;
          goto cleanup;
        }
        kp->key_data_contents[cnt] = newptr;
        (void)memset(kp->key_data_contents[cnt], 0, kp->key_data_length[cnt]);
        (void)memcpy(kp->key_data_contents[cnt], kv->k_contents.k_contents_val[cnt].utf8str_t_val, kp->key_data_length[cnt]);
      }
    }
    break;
    case AT_TL_DATA:
      {
        for (j = 0; j < (int)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_tldata.av_tldata_len; j++) {
          newtl.tl_data_type = (krb5_int16)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_tldata.av_tldata_val[j].tl_type;
          newtl.tl_data_length = (krb5_int16)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_tldata.av_tldata_val[j].tl_data.tl_data_len;
          newtl.tl_data_contents = (krb5_octet *)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_tldata.av_tldata_val[j].tl_data.tl_data_val;
          newtl.tl_data_next = ((void *)0);
          ret = krb5_dbe_update_tl_data(context, ent, &newtl);
          if (ret)
            goto cleanup;
        }
        break;
      }
    case AT_PW_LAST_CHANGE:
      ret = krb5_dbe_update_last_pwd_change(context, ent, (((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_pw_last_change);
    if (ret)
      goto cleanup;
    break;
    case AT_MOD_PRINC:
      tmpprinc = conv_princ_2db(context, &(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_mod_princ);
    if (tmpprinc == ((void *)0)) {
      ret = 12;
      goto cleanup;
    }
    mod_princ = tmpprinc;
    break;
    case AT_MOD_TIME:
      mod_time = (((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_mod_time;
    break;
    case AT_LEN:
      ent->len = (krb5_int16)(((kdb_incr_update_t *)update)->kdb_update.kdbe_t_val[i].kdbe_val_t_u).av_len;
    break;
    default:
      break;
    }
  }
  if (ent->len == 0) {
    ret = (-1780008443L);
    goto cleanup;
  }
  if (mod_time && mod_princ) {
    ret = krb5_dbe_update_mod_princ_data(context, ent, mod_time, mod_princ);
    if (ret)
      goto cleanup;
  }
  *entry = ent;
  ent = ((void *)0);
  ret = 0;
  cleanup:
  krb5_db_free_principal(context, ent);
  krb5_free_principal(context, mod_princ);
  return ret;
}

c_fn void ulog_free_entries(kdb_incr_update_t * updates, int no_of_updates) {
  kdb_incr_update_t * upd;
  unsigned int i;
  unsigned int j;
  int k;
  int cnt;
  if (updates == ((void *)0))
    return;
  upd = updates;
  for (cnt = 0; cnt < no_of_updates; cnt++) {
    free(upd->kdb_princ_name.utf8str_t_val);
    if (upd->kdb_kdcs_seen_by.kdb_kdcs_seen_by_val) {
      for (i = 0; i < upd->kdb_kdcs_seen_by.kdb_kdcs_seen_by_len; i++)
        free(upd->kdb_kdcs_seen_by.kdb_kdcs_seen_by_val[i].utf8str_t_val);
      free(upd->kdb_kdcs_seen_by.kdb_kdcs_seen_by_val);
    }
    free(upd->kdb_futures.kdb_futures_val);
    if (upd->kdb_update.kdbe_t_val) {
      for (i = 0; i < upd->kdb_update.kdbe_t_len; i++) {
        if ((((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].av_type == AT_KEYDATA) && ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_keydata.av_keydata_val) {
          for (j = 0; j < ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_keydata.av_keydata_len; j++) {
            free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_enctype.k_enctype_val);
            if (((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_val) {
              for (k = 0; k < ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_ver; k++) {
                free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_val[k].utf8str_t_val);
              }
              free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_keydata.av_keydata_val[j].k_contents.k_contents_val);
            }
          }
          free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_keydata.av_keydata_val);
        }
        if ((((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].av_type == AT_TL_DATA) && ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_tldata.av_tldata_val) {
          for (j = 0; j < ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_tldata.av_tldata_len; j++) {
            free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_tldata.av_tldata_val[j].tl_data.tl_data_val);
          }
          free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_tldata.av_tldata_val);
        }
        if (((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].av_type == AT_PRINC) {
          free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_princ.k_realm.utf8str_t_val);
          if (((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_princ.k_components.k_components_val) {
            for (j = 0; j < ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_princ.k_components.k_components_len; j++) {
              free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_princ.k_components.k_components_val[j].k_data.utf8str_t_val);
            }
            free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_princ.k_components.k_components_val);
          }
        }
        if (((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].av_type == AT_MOD_PRINC) {
          free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_mod_princ.k_realm.utf8str_t_val);
          if (((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_mod_princ.k_components.k_components_val) {
            for (j = 0; j < ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_mod_princ.k_components.k_components_len; j++) {
              free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_mod_princ.k_components.k_components_val[j].k_data.utf8str_t_val);
            }
            free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_mod_princ.k_components.k_components_val);
          }
        }
        if ((((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].av_type == AT_MOD_WHERE) && ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_mod_where.utf8str_t_val)
          free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_mod_where.utf8str_t_val);
        if ((((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].av_type == AT_PW_POLICY) && ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_pw_policy.utf8str_t_val)
          free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_pw_policy.utf8str_t_val);
        if ((((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].av_type == AT_PW_HIST) && ((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_pw_hist.av_pw_hist_val)
          free(((kdb_incr_update_t *)upd)->kdb_update.kdbe_t_val[i].kdbe_val_t_u.av_pw_hist.av_pw_hist_val);
      }
      free(upd->kdb_update.kdbe_t_val);
    }
    upd++;
  }
  free(updates);
}

c_tu_end sourceTU

end Krb5.LibKdb.KdbConvert
