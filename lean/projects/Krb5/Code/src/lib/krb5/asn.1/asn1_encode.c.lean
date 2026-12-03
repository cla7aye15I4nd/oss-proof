import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibKrb5Asn1.Asn1Encode

open C99

c_tu_begin sourceTU "src/lib/krb5/asn.1/asn1_encode.c"


c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __intmax_t;

c_typedef unsigned long __uintmax_t;

c_typedef long __off_t;

c_typedef long __off64_t;

c_typedef long __time_t;

c_typedef long __ssize_t;

c_typedef unsigned int __socklen_t;

c_typedef __ssize_t ssize_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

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

c_typedef __intmax_t intmax_t;

c_typedef __uintmax_t uintmax_t;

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

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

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

c_typedef uint8_t krb5_octet;

c_typedef int32_t krb5_int32;

c_typedef unsigned int krb5_boolean;

c_typedef krb5_int32 krb5_authdatatype;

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

c_struct _krb5_authdata {
  krb5_magic magic;
  krb5_authdatatype ad_type;
  unsigned int length;
  krb5_octet * contents;
};

c_typedef struct _krb5_authdata krb5_authdata;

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

c_proto time_t krb5int_gmt_mktime(struct tm * arg0);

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

c_typedef enum { PRIMITIVE = 0, CONSTRUCTED = 32 } asn1_construction;

c_typedef enum { UNIVERSAL = 0, APPLICATION = 64, CONTEXT_SPECIFIC = 128, PRIVATE = 192 } asn1_class;

c_typedef int asn1_tagnum;

c_fwd struct asn1buf_st;

c_typedef struct asn1buf_st asn1buf;

c_typedef struct {
  asn1_class asn1class;
  asn1_construction construction;
  asn1_tagnum tagnum;
  size_t tag_len;
} taginfo;

c_proto void k5_asn1_encode_bool(asn1buf * buf, intmax_t val);

c_proto void k5_asn1_encode_int(asn1buf * buf, intmax_t val);

c_proto void k5_asn1_encode_uint(asn1buf * buf, uintmax_t val);

c_proto krb5_error_code k5_asn1_encode_bytestring(asn1buf * buf, uint8_t *const * val, size_t len);

c_proto krb5_error_code k5_asn1_encode_bitstring(asn1buf * buf, uint8_t *const * val, size_t len);

c_proto krb5_error_code k5_asn1_encode_generaltime(asn1buf * buf, time_t val);

c_proto krb5_error_code k5_asn1_decode_bool(const uint8_t * asn1, size_t len, intmax_t * val);

c_proto krb5_error_code k5_asn1_decode_int(const uint8_t * asn1, size_t len, intmax_t * val);

c_proto krb5_error_code k5_asn1_decode_uint(const uint8_t * asn1, size_t len, uintmax_t * val);

c_proto krb5_error_code k5_asn1_decode_generaltime(const uint8_t * asn1, size_t len, time_t * time_out);

c_proto krb5_error_code k5_asn1_decode_bytestring(const uint8_t * asn1, size_t len, uint8_t * * str_out, size_t * len_out);

c_proto krb5_error_code k5_asn1_decode_bitstring(const uint8_t * asn1, size_t len, uint8_t * * bits_out, size_t * len_out);

c_enum atype_type {
  atype_min = 1,
  atype_fn,
  atype_ptr,
  atype_offset,
  atype_optional,
  atype_counted,
  atype_sequence,
  atype_nullterm_sequence_of,
  atype_nonempty_nullterm_sequence_of,
  atype_tagged_thing,
  atype_bool,
  atype_int,
  atype_uint,
  atype_int_immediate,
  atype_max
};

c_struct atype_info {
  enum atype_type type;
  size_t size;
  const void * tinfo;
};

c_struct fn_info {
  krb5_error_code (*enc)(asn1buf *, const void *, taginfo *);
  krb5_error_code (*dec)(const taginfo *, const uint8_t *, size_t, void *);
  int (*check_tag)(const taginfo *);
  void (*free_func)(void *);
};

c_struct ptr_info {
  void * (*loadptr)(const void *);
  void (*storeptr)(void *, void *);
  const struct atype_info * basetype;
};

c_struct offset_info {
  unsigned int dataoff : 9;
  const struct atype_info * basetype;
};

c_struct optional_info {
  int (*is_present)(const void *);
  void (*init)(void *);
  const struct atype_info * basetype;
};

c_fwd struct cntype_info;

c_struct counted_info {
  unsigned int dataoff : 9;
  unsigned int lenoff : 9;
  unsigned int lensigned : 1;
  unsigned int lensize : 5;
  const struct cntype_info * basetype;
};

c_struct tagged_info {
  unsigned int tagval : 16;
  unsigned int tagtype : 8;
  unsigned int construction : 6;
  unsigned int implicit : 1;
  const struct atype_info * basetype;
};

c_struct immediate_info {
  intmax_t val;
  krb5_error_code err;
};

c_enum cntype_type {
  cntype_min = 1,
  cntype_string,
  cntype_der,
  cntype_seqof,
  cntype_choice,
  cntype_max
};

c_struct cntype_info {
  enum cntype_type type;
  const void * tinfo;
};

c_struct string_info {
  krb5_error_code (*enc)(asn1buf *, uint8_t *const *, size_t);
  krb5_error_code (*dec)(const uint8_t *, size_t, uint8_t * *, size_t *);
  unsigned int tagval : 5;
};

c_struct choice_info {
  const struct atype_info * * options;
  size_t n_options;
};

c_struct seq_info {
  const struct atype_info * * fields;
  size_t n_fields;
};

c_proto krb5_error_code k5_asn1_encode_atype(asn1buf * buf, const void * val, const struct atype_info * a, taginfo * tag_out);

c_proto krb5_error_code k5_asn1_decode_atype(const taginfo * t, const uint8_t * asn1, size_t len, const struct atype_info * a, void * val);

c_proto extern krb5_error_code k5_asn1_full_encode(const void * rep, const struct atype_info * a, krb5_data * * code_out);

c_proto krb5_error_code k5_asn1_full_decode(const krb5_data * code, const struct atype_info * a, void * * rep_out);

c_struct asn1buf_st {
  uint8_t * ptr;
  size_t count;
};

c_fn static inline void insert_byte(asn1buf * buf, uint8_t o) {
  if (buf->ptr != ((void *)0)) {
    buf->ptr.-;
    *buf->ptr = o;
  }
  buf->count++;
}

c_fn static inline void insert_bytes(asn1buf * buf, const void * bytes, size_t len) {
  if (buf->ptr != ((void *)0)) {
    k5memcpy(buf->ptr - len, bytes, len);
    buf->ptr -= len;
  }
  buf->count += len;
}

c_fn void k5_asn1_encode_bool(asn1buf * buf, intmax_t val) {
  insert_byte(buf, val ? 255 : 0);
}

c_fn void k5_asn1_encode_int(asn1buf * buf, intmax_t val) {
  long valcopy;
  int digit;
  valcopy = val;
  do {
    digit = valcopy & 255;
    insert_byte(buf, digit);
    valcopy = valcopy >> 8;
  } while (valcopy != 0 && valcopy != ~0);
  if (val > 0 && (digit & 128) == 128)
    insert_byte(buf, 0);
  else
    if (val < 0 && (digit & 128) != 128)
      insert_byte(buf, 255);
}

c_fn void k5_asn1_encode_uint(asn1buf * buf, uintmax_t val) {
  uintmax_t valcopy;
  int digit;
  valcopy = val;
  do {
    digit = valcopy & 255;
    insert_byte(buf, digit);
    valcopy = valcopy >> 8;
  } while (valcopy != 0);
  if (digit & 128)
    insert_byte(buf, 0);
}

c_fn krb5_error_code k5_asn1_encode_bytestring(asn1buf * buf, uint8_t *const * val, size_t len) {
  if (len > 0 && (val == ((void *)0) || *val == ((void *)0)))
    return (1859794433L);
  insert_bytes(buf, *val, len);
  return 0;
}

c_fn krb5_error_code k5_asn1_encode_generaltime(asn1buf * buf, time_t val) {
  struct tm * gtime;
  struct tm gtimebuf;
  char s[16];
  char * sp;
  time_t gmt_time = val;
  int len;
  if (gmt_time == 0) {
    sp = "19700101000000Z";
  } else {
    if (gmtime_r(&gmt_time, &gtimebuf) == ((void *)0))
      return (1859794442L);
    gtime = &gtimebuf;
    if (gtime->tm_year > 8099 || gtime->tm_mon > 11 || gtime->tm_mday > 31 || gtime->tm_hour > 23 || gtime->tm_min > 59 || gtime->tm_sec > 59)
      return (1859794442L);
    len = snprintf(s, (sizeof((s))), "%04d%02d%02d%02d%02d%02dZ", 1900 + gtime->tm_year, gtime->tm_mon + 1, gtime->tm_mday, gtime->tm_hour, gtime->tm_min, gtime->tm_sec);
    if (((unsigned int)(len) >= (size_t)((sizeof((s))))))
      return (1859794442L);
    sp = s;
  }
  insert_bytes(buf, sp, 15);
  return 0;
}

c_fn krb5_error_code k5_asn1_encode_bitstring(asn1buf * buf, uint8_t *const * val, size_t len) {
  if (len > 0 && (val == ((void *)0) || *val == ((void *)0)))
    return (1859794433L);
  insert_bytes(buf, *val, len);
  insert_byte(buf, 0);
  return 0;
}

c_fn krb5_error_code k5_asn1_decode_bool(const uint8_t * asn1, size_t len, intmax_t * val) {
  if (len != 1)
    return (1859794439L);
  *val = (*asn1 != 0);
  return 0;
}

c_fn krb5_error_code k5_asn1_decode_int(const uint8_t * asn1, size_t len, intmax_t * val) {
  intmax_t n;
  size_t i;
  if (len == 0)
    return (1859794439L);
  n = (asn1[0] & 128) ? -1 : 0;
  if (len > (sizeof(intmax_t)))
    return (1859794436L);
  for (i = 0; i < len; i++)
    n = n * 256 + asn1[i];
  *val = n;
  return 0;
}

c_fn krb5_error_code k5_asn1_decode_uint(const uint8_t * asn1, size_t len, uintmax_t * val) {
  uintmax_t n;
  size_t i;
  if (len == 0)
    return (1859794439L);
  if ((asn1[0] & 128) || len > (sizeof(uintmax_t)) + (asn1[0] == 0))
    return (1859794436L);
  for (i = 0, n = 0; i < len; i++)
    n = (n << 8) | asn1[i];
  *val = n;
  return 0;
}

c_fn krb5_error_code k5_asn1_decode_bytestring(const uint8_t * asn1, size_t len, uint8_t * * str_out, size_t * len_out) {
  uint8_t * str;
  *str_out = ((void *)0);
  *len_out = 0;
  if (len == 0)
    return 0;
  str = malloc(len);
  if (str == ((void *)0))
    return 12;
  memcpy(str, asn1, len);
  *str_out = str;
  *len_out = len;
  return 0;
}

c_fn krb5_error_code k5_asn1_decode_generaltime(const uint8_t * asn1, size_t len, time_t * time_out) {
  const char * s = (char *)asn1;
  struct tm ts;
  time_t t;
  size_t i;
  *time_out = 0;
  if (len != 15)
    return (1859794439L);
  if (s[14] != 'Z')
    return (1859794440L);
  if (memcmp(s, "19700101000000Z", 15) == 0) {
    *time_out = 0;
    return 0;
  }
  for (i = 0; i < 14; ++i) {
    if ((uint8_t)((s[i]) - '0') > 9)
      return (1859794432L);
  }
  ts.tm_year = 1000 * ((s[0]) - '0') + 100 * ((s[1]) - '0') + 10 * ((s[2]) - '0') + ((s[3]) - '0') - 1900;
  ts.tm_mon = 10 * ((s[4]) - '0') + ((s[5]) - '0') - 1;
  ts.tm_mday = 10 * ((s[6]) - '0') + ((s[7]) - '0');
  ts.tm_hour = 10 * ((s[8]) - '0') + ((s[9]) - '0');
  ts.tm_min = 10 * ((s[10]) - '0') + ((s[11]) - '0');
  ts.tm_sec = 10 * ((s[12]) - '0') + ((s[13]) - '0');
  ts.tm_isdst = -1;
  t = krb5int_gmt_mktime(&ts);
  if (t == -1)
    return (1859794432L);
  *time_out = t;
  return 0;
}

c_fn krb5_error_code k5_asn1_decode_bitstring(const uint8_t * asn1, size_t len, uint8_t * * bits_out, size_t * len_out) {
  uint8_t unused;
  uint8_t * bits;
  *bits_out = ((void *)0);
  *len_out = 0;
  if (len == 0)
    return (1859794439L);
  unused = *asn1++;
  len.-;
  if (unused > 7)
    return (1859794440L);
  bits = malloc(len);
  if (bits == ((void *)0))
    return 12;
  memcpy(bits, asn1, len);
  if (len > 1)
    bits[len - 1] &= (255 << unused);
  *bits_out = bits;
  *len_out = len;
  return 0;
}

c_fn static krb5_error_code make_tag(asn1buf * buf, const taginfo * t, size_t len) {
  asn1_tagnum tag_copy;
  size_t len_copy;
  size_t oldcount;
  if (t->tagnum > (2147483647 - 1))
    return (1859794436L);
  if (len < 128) {
    insert_byte(buf, len & 127);
  } else {
    oldcount = buf->count;
    for (len_copy = len; len_copy != 0; len_copy >>= 8)
      insert_byte(buf, len_copy & 255);
    insert_byte(buf, 128 | ((buf->count - oldcount) & 127));
  }
  if (t->tagnum < 31) {
    insert_byte(buf, t->asn1class | t->construction | t->tagnum);
  } else {
    tag_copy = t->tagnum;
    insert_byte(buf, tag_copy & 127);
    tag_copy >>= 7;
    for (; tag_copy != 0; tag_copy >>= 7)
      insert_byte(buf, 128 | (tag_copy & 127));
    insert_byte(buf, t->asn1class | t->construction | 31);
  }
  return 0;
}

c_fn static krb5_error_code get_tag(const uint8_t * asn1, size_t len, taginfo * tag_out, const uint8_t * * contents_out, size_t * clen_out, const uint8_t * * remainder_out, size_t * rlen_out) {
  uint8_t o;
  const uint8_t * tag_start = asn1;
  size_t clen;
  size_t llen;
  size_t i;
  *contents_out = *remainder_out = ((void *)0);
  *clen_out = *rlen_out = 0;
  if (len == 0)
    return (1859794437L);
  o = *asn1++;
  len.-;
  tag_out->asn1class = o & 192;
  tag_out->construction = o & 32;
  if ((o & 31) != 31) {
    tag_out->tagnum = o & 31;
  } else {
    tag_out->tagnum = 0;
    do {
      if (len == 0)
        return (1859794437L);
      if (tag_out->tagnum > ((2147483647 - 1) >> 7))
        return (1859794436L);
      o = *asn1++;
      len.-;
      tag_out->tagnum = (tag_out->tagnum << 7) | (o & 127);
    } while (o & 128);
    if (tag_out->tagnum > (2147483647 - 1))
      return (1859794436L);
  }
  if (len == 0)
    return (1859794437L);
  o = *asn1++;
  len.-;
  if ((o & 128) == 0) {
    if (o > len)
      return (1859794437L);
    *contents_out = asn1;
    *clen_out = o;
    *remainder_out = asn1 + *clen_out;
    *rlen_out = len - (*remainder_out - asn1);
  } else {
    llen = o & 127;
    if (llen > len)
      return (1859794437L);
    if (llen > (sizeof((*clen_out))))
      return (1859794436L);
    if (llen == 0)
      return (1859794443L);
    for (i = 0, clen = 0; i < llen; i++)
      clen = (clen << 8) | asn1[i];
    if (clen > len - llen)
      return (1859794437L);
    *contents_out = asn1 + llen;
    *clen_out = clen;
    *remainder_out = *contents_out + clen;
    *rlen_out = len - (*remainder_out - asn1);
  }
  tag_out->tag_len = *contents_out - tag_start;
  return 0;
}

c_fn static size_t get_nullterm_sequence_len(const void * valp, const struct atype_info * seq) {
  size_t i;
  const struct atype_info * a;
  const struct ptr_info * ptr;
  const void * elt;
  const void * eltptr;
  a = seq;
  i = 0;
  ((void)(sizeof((__assert_single_arg(a->type == atype_ptr)))), __c_stmt_expr({ if (a->type == atype_ptr) { } else __assert_fail("a->type == atype_ptr", "asn1_encode.c", 464, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(seq->size != 0)))), __c_stmt_expr({ if (seq->size != 0) { } else __assert_fail("seq->size != 0", "asn1_encode.c", 465, __PRETTY_FUNCTION__); }));
  ptr = a->tinfo;
  while (1) {
    eltptr = (const char *)valp + i * seq->size;
    elt = (((void)(sizeof((__assert_single_arg((ptr)->loadptr != ((void *)0))))), __c_stmt_expr({ if ((ptr)->loadptr != ((void *)0)) { } else __assert_fail("(ptr)->loadptr != NULL", "asn1_encode.c", 470, __PRETTY_FUNCTION__); })), (ptr)->loadptr(eltptr));
    if (elt == ((void *)0))
      break;
    i++;
  }
  return i;
}

c_proto static krb5_error_code encode_sequence_of(asn1buf * buf, size_t seqlen, const void * val, const struct atype_info * eltinfo);

c_fn static krb5_error_code encode_nullterm_sequence_of(asn1buf * buf, const void * val, const struct atype_info * type, int can_be_empty) {
  size_t len = get_nullterm_sequence_len(val, type);
  if (!can_be_empty && len == 0)
    return (1859794433L);
  return encode_sequence_of(buf, len, val, type);
}

c_fn static intmax_t load_int(const void * val, size_t size) {
  switch (size) {
  case 1:
    return *(int8_t *)val;
  case 2:
    return *(int16_t *)val;
  case 4:
    return *(int32_t *)val;
  case 8:
    return *(int64_t *)val;
  default:
    abort();
  }
}

c_fn static uintmax_t load_uint(const void * val, size_t size) {
  switch (size) {
  case 1:
    return *(uint8_t *)val;
  case 2:
    return *(uint16_t *)val;
  case 4:
    return *(uint32_t *)val;
  case 8:
    return *(uint64_t *)val;
  default:
    abort();
  }
}

c_fn static krb5_error_code load_count(const void * val, const struct counted_info * counted, size_t * count_out) {
  const void * countptr = (const char *)val + counted->lenoff;
  ((void)(sizeof((__assert_single_arg((sizeof(size_t)) <= (sizeof(uintmax_t)))))), __c_stmt_expr({ if ((sizeof(size_t)) <= (sizeof(uintmax_t))) { } else __assert_fail("sizeof(size_t) <= sizeof(uintmax_t)", "asn1_encode.c", 522, __PRETTY_FUNCTION__); }));
  if (counted->lensigned) {
    intmax_t xlen = load_int(countptr, counted->lensize);
    if (xlen < 0 || (uintmax_t)xlen > (18446744073709551615UL))
      return 22;
    *count_out = xlen;
  } else {
    uintmax_t xlen = load_uint(countptr, counted->lensize);
    if ((size_t)xlen != xlen || xlen > (18446744073709551615UL))
      return 22;
    *count_out = xlen;
  }
  return 0;
}

c_fn static krb5_error_code store_int(intmax_t intval, size_t size, void * val) {
  switch (size) {
  case 1:
    if ((int8_t)intval != intval)
      return (1859794436L);
  *(int8_t *)val = intval;
  return 0;
  case 2:
    if ((int16_t)intval != intval)
      return (1859794436L);
  *(int16_t *)val = intval;
  return 0;
  case 4:
    if ((int32_t)intval != intval)
      return (1859794436L);
  *(int32_t *)val = intval;
  return 0;
  case 8:
    if ((int64_t)intval != intval)
      return (1859794436L);
  *(int64_t *)val = intval;
  return 0;
  default:
    abort();
  }
}

c_fn static krb5_error_code store_uint(uintmax_t intval, size_t size, void * val) {
  switch (size) {
  case 1:
    if ((uint8_t)intval != intval)
      return (1859794436L);
  *(uint8_t *)val = intval;
  return 0;
  case 2:
    if ((uint16_t)intval != intval)
      return (1859794436L);
  *(uint16_t *)val = intval;
  return 0;
  case 4:
    if ((uint32_t)intval != intval)
      return (1859794436L);
  *(uint32_t *)val = intval;
  return 0;
  case 8:
    if ((uint64_t)intval != intval)
      return (1859794436L);
  *(uint64_t *)val = intval;
  return 0;
  default:
    abort();
  }
}

c_fn static krb5_error_code store_count(size_t count, const struct counted_info * counted, void * val) {
  void * countptr = (char *)val + counted->lenoff;
  if (counted->lensigned) {
    if (count == (18446744073709551615UL))
      return store_int(-1, counted->lensize, countptr);
    else
      if ((intmax_t)count < 0)
        return (1859794436L);
      else
        return store_int(count, counted->lensize, countptr);
  } else
    return store_uint(count, counted->lensize, countptr);
}

c_fn static krb5_error_code split_der(asn1buf * buf, uint8_t *const * der, size_t len, taginfo * tag_out) {
  krb5_error_code ret;
  const uint8_t * contents;
  const uint8_t * remainder;
  size_t clen;
  size_t rlen;
  if (len > 0 && (der == ((void *)0) || *der == ((void *)0)))
    return (1859794433L);
  ret = get_tag(*der, len, tag_out, &contents, &clen, &remainder, &rlen);
  if (ret)
    return ret;
  if (rlen != 0)
    return (1859794439L);
  insert_bytes(buf, contents, clen);
  return 0;
}

c_fn static krb5_error_code store_der(const taginfo * t, const uint8_t * asn1, size_t len, void * val, size_t * count_out) {
  uint8_t * der;
  size_t der_len;
  *count_out = 0;
  der_len = t->tag_len + len;
  der = malloc(der_len);
  if (der == ((void *)0))
    return 12;
  memcpy(der, asn1 - t->tag_len, der_len);
  *(uint8_t * *)val = der;
  *count_out = der_len;
  return 0;
}

c_proto static krb5_error_code encode_sequence(asn1buf * buf, const void * val, const struct seq_info * seq);

c_proto static krb5_error_code encode_cntype(asn1buf * buf, const void * val, size_t len, const struct cntype_info * c, taginfo * tag_out);

c_fn static krb5_error_code encode_atype(asn1buf * buf, const void * val, const struct atype_info * a, taginfo * tag_out) {
  krb5_error_code ret;
  if (val == ((void *)0))
    return (1859794433L);
  switch (a->type) {
  case atype_fn:
    {
      const struct fn_info * fn = a->tinfo;
      ((void)(sizeof((__assert_single_arg(fn->enc != ((void *)0))))), __c_stmt_expr({ if (fn->enc != ((void *)0)) { } else __assert_fail("fn->enc != NULL", "asn1_encode.c", 676, __PRETTY_FUNCTION__); }));
      return fn->enc(buf, val, tag_out);
    }
  case atype_sequence:
    ((void)(sizeof((__assert_single_arg(a->tinfo != ((void *)0))))), __c_stmt_expr({ if (a->tinfo != ((void *)0)) { } else __assert_fail("a->tinfo != NULL", "asn1_encode.c", 680, __PRETTY_FUNCTION__); }));
  ret = encode_sequence(buf, val, a->tinfo);
  if (ret)
    return ret;
  tag_out->asn1class = UNIVERSAL;
  tag_out->construction = CONSTRUCTED;
  tag_out->tagnum = 16;
  break;
  case atype_ptr:
    {
      const struct ptr_info * ptr = a->tinfo;
      ((void)(sizeof((__assert_single_arg(ptr->basetype != ((void *)0))))), __c_stmt_expr({ if (ptr->basetype != ((void *)0)) { } else __assert_fail("ptr->basetype != NULL", "asn1_encode.c", 690, __PRETTY_FUNCTION__); }));
      return encode_atype(buf, (((void)(sizeof((__assert_single_arg((ptr)->loadptr != ((void *)0))))), __c_stmt_expr({ if ((ptr)->loadptr != ((void *)0)) { } else __assert_fail("(ptr)->loadptr != NULL", "asn1_encode.c", 691, __PRETTY_FUNCTION__); })), (ptr)->loadptr(val)), ptr->basetype, tag_out);
    }
  case atype_offset:
    {
      const struct offset_info * off = a->tinfo;
      ((void)(sizeof((__assert_single_arg(off->basetype != ((void *)0))))), __c_stmt_expr({ if (off->basetype != ((void *)0)) { } else __assert_fail("off->basetype != NULL", "asn1_encode.c", 695, __PRETTY_FUNCTION__); }));
      return encode_atype(buf, (const char *)val + off->dataoff, off->basetype, tag_out);
    }
  case atype_optional:
    {
      const struct optional_info * opt = a->tinfo;
      ((void)(sizeof((__assert_single_arg(opt->is_present != ((void *)0))))), __c_stmt_expr({ if (opt->is_present != ((void *)0)) { } else __assert_fail("opt->is_present != NULL", "asn1_encode.c", 701, __PRETTY_FUNCTION__); }));
      if (opt->is_present(val))
        return encode_atype(buf, val, opt->basetype, tag_out);
      else
        return (1859794445L);
    }
  case atype_counted:
    {
      const struct counted_info * counted = a->tinfo;
      const void * dataptr = (const char *)val + counted->dataoff;
      size_t count;
      ((void)(sizeof((__assert_single_arg(counted->basetype != ((void *)0))))), __c_stmt_expr({ if (counted->basetype != ((void *)0)) { } else __assert_fail("counted->basetype != NULL", "asn1_encode.c", 711, __PRETTY_FUNCTION__); }));
      ret = load_count(val, counted, &count);
      if (ret)
        return ret;
      return encode_cntype(buf, dataptr, count, counted->basetype, tag_out);
    }
  case atype_nullterm_sequence_of:
  case atype_nonempty_nullterm_sequence_of:
    ((void)(sizeof((__assert_single_arg(a->tinfo != ((void *)0))))), __c_stmt_expr({ if (a->tinfo != ((void *)0)) { } else __assert_fail("a->tinfo != NULL", "asn1_encode.c", 719, __PRETTY_FUNCTION__); }));
  ret = encode_nullterm_sequence_of(buf, val, a->tinfo, a->type == atype_nullterm_sequence_of);
  if (ret)
    return ret;
  tag_out->asn1class = UNIVERSAL;
  tag_out->construction = CONSTRUCTED;
  tag_out->tagnum = 16;
  break;
  case atype_tagged_thing:
    {
      const struct tagged_info * tag = a->tinfo;
      size_t oldcount = buf->count;
      ret = encode_atype(buf, val, tag->basetype, tag_out);
      if (ret)
        return ret;
      if (!tag->implicit) {
        ret = make_tag(buf, tag_out, buf->count - oldcount);
        if (ret)
          return ret;
        tag_out->construction = tag->construction;
      }
      tag_out->asn1class = tag->tagtype;
      tag_out->tagnum = tag->tagval;
      break;
    }
  case atype_bool:
    k5_asn1_encode_bool(buf, load_int(val, a->size));
  tag_out->asn1class = UNIVERSAL;
  tag_out->construction = PRIMITIVE;
  tag_out->tagnum = 1;
  break;
  case atype_int:
    k5_asn1_encode_int(buf, load_int(val, a->size));
  tag_out->asn1class = UNIVERSAL;
  tag_out->construction = PRIMITIVE;
  tag_out->tagnum = 2;
  break;
  case atype_uint:
    k5_asn1_encode_uint(buf, load_uint(val, a->size));
  tag_out->asn1class = UNIVERSAL;
  tag_out->construction = PRIMITIVE;
  tag_out->tagnum = 2;
  break;
  case atype_int_immediate:
    {
      const struct immediate_info * imm = a->tinfo;
      k5_asn1_encode_int(buf, imm->val);
      tag_out->asn1class = UNIVERSAL;
      tag_out->construction = PRIMITIVE;
      tag_out->tagnum = 2;
      break;
    }
  default:
    ((void)(sizeof((__assert_single_arg(a->type > atype_min)))), __c_stmt_expr({ if (a->type > atype_min) { } else __assert_fail("a->type > atype_min", "asn1_encode.c", 772, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(a->type < atype_max)))), __c_stmt_expr({ if (a->type < atype_max) { } else __assert_fail("a->type < atype_max", "asn1_encode.c", 773, __PRETTY_FUNCTION__); }));
  abort();
  }
  return 0;
}

c_fn static krb5_error_code encode_atype_and_tag(asn1buf * buf, const void * val, const struct atype_info * a) {
  taginfo t;
  krb5_error_code ret;
  size_t oldcount = buf->count;
  ret = encode_atype(buf, val, a, &t);
  if (ret)
    return ret;
  ret = make_tag(buf, &t, buf->count - oldcount);
  if (ret)
    return ret;
  return 0;
}

c_fn static krb5_error_code encode_cntype(asn1buf * buf, const void * val, size_t count, const struct cntype_info * c, taginfo * tag_out) {
  krb5_error_code ret;
  switch (c->type) {
  case cntype_string:
    {
      const struct string_info * string = c->tinfo;
      ((void)(sizeof((__assert_single_arg(string->enc != ((void *)0))))), __c_stmt_expr({ if (string->enc != ((void *)0)) { } else __assert_fail("string->enc != NULL", "asn1_encode.c", 810, __PRETTY_FUNCTION__); }));
      ret = string->enc(buf, val, count);
      if (ret)
        return ret;
      tag_out->asn1class = UNIVERSAL;
      tag_out->construction = PRIMITIVE;
      tag_out->tagnum = string->tagval;
      break;
    }
  case cntype_der:
    return split_der(buf, val, count, tag_out);
  case cntype_seqof:
    {
      const struct atype_info * a = c->tinfo;
      const struct ptr_info * ptr = a->tinfo;
      ((void)(sizeof((__assert_single_arg(a->type == atype_ptr)))), __c_stmt_expr({ if (a->type == atype_ptr) { } else __assert_fail("a->type == atype_ptr", "asn1_encode.c", 824, __PRETTY_FUNCTION__); }));
      val = (((void)(sizeof((__assert_single_arg((ptr)->loadptr != ((void *)0))))), __c_stmt_expr({ if ((ptr)->loadptr != ((void *)0)) { } else __assert_fail("(ptr)->loadptr != NULL", "asn1_encode.c", 825, __PRETTY_FUNCTION__); })), (ptr)->loadptr(val));
      ret = encode_sequence_of(buf, count, val, ptr->basetype);
      if (ret)
        return ret;
      tag_out->asn1class = UNIVERSAL;
      tag_out->construction = CONSTRUCTED;
      tag_out->tagnum = 16;
      break;
    }
  case cntype_choice:
    {
      const struct choice_info * choice = c->tinfo;
      if (count >= choice->n_options)
        return (1859794433L);
      return encode_atype(buf, val, choice->options[count], tag_out);
    }
  default:
    ((void)(sizeof((__assert_single_arg(c->type > cntype_min)))), __c_stmt_expr({ if (c->type > cntype_min) { } else __assert_fail("c->type > cntype_min", "asn1_encode.c", 842, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(c->type < cntype_max)))), __c_stmt_expr({ if (c->type < cntype_max) { } else __assert_fail("c->type < cntype_max", "asn1_encode.c", 843, __PRETTY_FUNCTION__); }));
  abort();
  }
  return 0;
}

c_fn static krb5_error_code encode_sequence(asn1buf * buf, const void * val, const struct seq_info * seq) {
  krb5_error_code ret;
  size_t i;
  for (i = seq->n_fields; i > 0; i.-) {
    ret = encode_atype_and_tag(buf, val, seq->fields[i - 1]);
    if (ret == (1859794445L))
      continue;
    else
      if (ret != 0)
        return ret;
  }
  return 0;
}

c_fn static krb5_error_code encode_sequence_of(asn1buf * buf, size_t seqlen, const void * val, const struct atype_info * eltinfo) {
  krb5_error_code ret;
  size_t i;
  const void * eltptr;
  ((void)(sizeof((__assert_single_arg(eltinfo->size != 0)))), __c_stmt_expr({ if (eltinfo->size != 0) { } else __assert_fail("eltinfo->size != 0", "asn1_encode.c", 874, __PRETTY_FUNCTION__); }));
  for (i = seqlen; i > 0; i.-) {
    eltptr = (const char *)val + (i - 1) * eltinfo->size;
    ret = encode_atype_and_tag(buf, eltptr, eltinfo);
    if (ret)
      return ret;
  }
  return 0;
}

c_proto static void free_atype_ptr(const struct atype_info * a, void * val);

c_proto static void free_sequence(const struct seq_info * seq, void * val);

c_proto static void free_sequence_of(const struct atype_info * eltinfo, void * val, size_t count);

c_proto static void free_cntype(const struct cntype_info * a, void * val, size_t count);

c_fn static void free_atype(const struct atype_info * a, void * val) {
  switch (a->type) {
  case atype_fn:
    {
      const struct fn_info * fn = a->tinfo;
      if (fn->free_func != ((void *)0))
        fn->free_func(val);
      break;
    }
  case atype_sequence:
    free_sequence(a->tinfo, val);
  break;
  case atype_ptr:
    {
      const struct ptr_info * ptrinfo = a->tinfo;
      void * ptr = (((void)(sizeof((__assert_single_arg((ptrinfo)->loadptr != ((void *)0))))), __c_stmt_expr({ if ((ptrinfo)->loadptr != ((void *)0)) { } else __assert_fail("(ptrinfo)->loadptr != NULL", "asn1_encode.c", 912, __PRETTY_FUNCTION__); })), (ptrinfo)->loadptr(val));
      if (ptr != ((void *)0)) {
        free_atype(ptrinfo->basetype, ptr);
        free_atype_ptr(ptrinfo->basetype, ptr);
      }
      break;
    }
  case atype_offset:
    {
      const struct offset_info * off = a->tinfo;
      ((void)(sizeof((__assert_single_arg(off->basetype != ((void *)0))))), __c_stmt_expr({ if (off->basetype != ((void *)0)) { } else __assert_fail("off->basetype != NULL", "asn1_encode.c", 921, __PRETTY_FUNCTION__); }));
      free_atype(off->basetype, (char *)val + off->dataoff);
      break;
    }
  case atype_optional:
    {
      const struct optional_info * opt = a->tinfo;
      free_atype(opt->basetype, val);
      break;
    }
  case atype_counted:
    {
      const struct counted_info * counted = a->tinfo;
      void * dataptr = (char *)val + counted->dataoff;
      size_t count;
      if (load_count(val, counted, &count) == 0)
        free_cntype(counted->basetype, dataptr, count);
      break;
    }
  case atype_nullterm_sequence_of:
  case atype_nonempty_nullterm_sequence_of:
    {
      size_t count = get_nullterm_sequence_len(val, a->tinfo);
      free_sequence_of(a->tinfo, val, count);
      break;
    }
  case atype_tagged_thing:
    {
      const struct tagged_info * tag = a->tinfo;
      free_atype(tag->basetype, val);
      break;
    }
  case atype_bool:
  case atype_int:
  case atype_uint:
  case atype_int_immediate:
    break;
  default:
    abort();
  }
}

c_fn static void free_atype_ptr(const struct atype_info * a, void * val) {
  switch (a->type) {
  case atype_fn:
  case atype_sequence:
  case atype_counted:
  case atype_nullterm_sequence_of:
  case atype_nonempty_nullterm_sequence_of:
  case atype_bool:
  case atype_int:
  case atype_uint:
  case atype_int_immediate:
    break;
  case atype_ptr:
    {
      const struct ptr_info * ptrinfo = a->tinfo;
      void * ptr = (((void)(sizeof((__assert_single_arg((ptrinfo)->loadptr != ((void *)0))))), __c_stmt_expr({ if ((ptrinfo)->loadptr != ((void *)0)) { } else __assert_fail("(ptrinfo)->loadptr != NULL", "asn1_encode.c", 975, __PRETTY_FUNCTION__); })), (ptrinfo)->loadptr(val));
      free(ptr);
      (((void)(sizeof((__assert_single_arg((ptrinfo)->storeptr != ((void *)0))))), __c_stmt_expr({ if ((ptrinfo)->storeptr != ((void *)0)) { } else __assert_fail("(ptrinfo)->storeptr != NULL", "asn1_encode.c", 977, __PRETTY_FUNCTION__); })), (ptrinfo)->storeptr(((void *)0), val));
      break;
    }
  case atype_offset:
    {
      const struct offset_info * off = a->tinfo;
      ((void)(sizeof((__assert_single_arg(off->basetype != ((void *)0))))), __c_stmt_expr({ if (off->basetype != ((void *)0)) { } else __assert_fail("off->basetype != NULL", "asn1_encode.c", 982, __PRETTY_FUNCTION__); }));
      free_atype_ptr(off->basetype, (char *)val + off->dataoff);
      break;
    }
  case atype_optional:
    {
      const struct optional_info * opt = a->tinfo;
      free_atype_ptr(opt->basetype, val);
      break;
    }
  case atype_tagged_thing:
    {
      const struct tagged_info * tag = a->tinfo;
      free_atype_ptr(tag->basetype, val);
      break;
    }
  default:
    abort();
  }
}

c_fn static void free_cntype(const struct cntype_info * c, void * val, size_t count) {
  switch (c->type) {
  case cntype_string:
  case cntype_der:
    free(*(char * *)val);
  *(char * *)val = ((void *)0);
  break;
  case cntype_seqof:
    {
      const struct atype_info * a = c->tinfo;
      const struct ptr_info * ptrinfo = a->tinfo;
      void * seqptr = (((void)(sizeof((__assert_single_arg((ptrinfo)->loadptr != ((void *)0))))), __c_stmt_expr({ if ((ptrinfo)->loadptr != ((void *)0)) { } else __assert_fail("(ptrinfo)->loadptr != NULL", "asn1_encode.c", 1013, __PRETTY_FUNCTION__); })), (ptrinfo)->loadptr(val));
      free_sequence_of(ptrinfo->basetype, seqptr, count);
      free(seqptr);
      (((void)(sizeof((__assert_single_arg((ptrinfo)->storeptr != ((void *)0))))), __c_stmt_expr({ if ((ptrinfo)->storeptr != ((void *)0)) { } else __assert_fail("(ptrinfo)->storeptr != NULL", "asn1_encode.c", 1016, __PRETTY_FUNCTION__); })), (ptrinfo)->storeptr(((void *)0), val));
      break;
    }
  case cntype_choice:
    {
      const struct choice_info * choice = c->tinfo;
      if (count < choice->n_options) {
        free_atype(choice->options[count], val);
        free_atype_ptr(choice->options[count], val);
      }
      break;
    }
  default:
    abort();
  }
}

c_fn static void free_sequence(const struct seq_info * seq, void * val) {
  size_t i;
  for (i = 0; i < seq->n_fields; i++)
    free_atype(seq->fields[i], val);
  for (i = 0; i < seq->n_fields; i++)
    free_atype_ptr(seq->fields[i], val);
}

c_fn static void free_sequence_of(const struct atype_info * eltinfo, void * val, size_t count) {
  void * eltptr;
  ((void)(sizeof((__assert_single_arg(eltinfo->size != 0)))), __c_stmt_expr({ if (eltinfo->size != 0) { } else __assert_fail("eltinfo->size != 0", "asn1_encode.c", 1048, __PRETTY_FUNCTION__); }));
  while (count.- > 0) {
    eltptr = (char *)val + count * eltinfo->size;
    free_atype(eltinfo, eltptr);
    free_atype_ptr(eltinfo, eltptr);
  }
}

c_fn static int check_atype_tag(const struct atype_info * a, const taginfo * t) {
  switch (a->type) {
  case atype_fn:
    {
      const struct fn_info * fn = a->tinfo;
      ((void)(sizeof((__assert_single_arg(fn->check_tag != ((void *)0))))), __c_stmt_expr({ if (fn->check_tag != ((void *)0)) { } else __assert_fail("fn->check_tag != NULL", "asn1_encode.c", 1065, __PRETTY_FUNCTION__); }));
      return fn->check_tag(t);
    }
  case atype_sequence:
  case atype_nullterm_sequence_of:
  case atype_nonempty_nullterm_sequence_of:
    return (t->asn1class == UNIVERSAL && t->construction == CONSTRUCTED && t->tagnum == 16);
  case atype_ptr:
    {
      const struct ptr_info * ptrinfo = a->tinfo;
      return check_atype_tag(ptrinfo->basetype, t);
    }
  case atype_offset:
    {
      const struct offset_info * off = a->tinfo;
      return check_atype_tag(off->basetype, t);
    }
  case atype_optional:
    {
      const struct optional_info * opt = a->tinfo;
      return check_atype_tag(opt->basetype, t);
    }
  case atype_counted:
    {
      const struct counted_info * counted = a->tinfo;
      switch (counted->basetype->type) {
      case cntype_string:
        {
          const struct string_info * string = counted->basetype->tinfo;
          return (t->asn1class == UNIVERSAL && t->construction == PRIMITIVE && t->tagnum == string->tagval);
        }
      case cntype_seqof:
        return (t->asn1class == UNIVERSAL && t->construction == CONSTRUCTED && t->tagnum == 16);
      case cntype_der:
        return 1;
      case cntype_choice:
        return 1;
      default:
        abort();
      }
    }
  case atype_tagged_thing:
    {
      const struct tagged_info * tag = a->tinfo;
      if (!tag->implicit && t->construction != tag->construction)
        return 0;
      return (t->asn1class == tag->tagtype && t->tagnum == tag->tagval);
    }
  case atype_bool:
    return (t->asn1class == UNIVERSAL && t->construction == PRIMITIVE && t->tagnum == 1);
  case atype_int:
  case atype_uint:
  case atype_int_immediate:
    return (t->asn1class == UNIVERSAL && t->construction == PRIMITIVE && t->tagnum == 2);
  default:
    abort();
  }
}

c_proto static krb5_error_code decode_cntype(const taginfo * t, const uint8_t * asn1, size_t len, const struct cntype_info * c, void * val, size_t * count_out);

c_proto static krb5_error_code decode_atype_to_ptr(const taginfo * t, const uint8_t * asn1, size_t len, const struct atype_info * basetype, void * * ptr_out);

c_proto static krb5_error_code decode_sequence(const uint8_t * asn1, size_t len, const struct seq_info * seq, void * val);

c_proto static krb5_error_code decode_sequence_of(const uint8_t * asn1, size_t len, const struct atype_info * elemtype, void * * seq_out, size_t * count_out);

c_fn static krb5_error_code decode_atype(const taginfo * t, const uint8_t * asn1, size_t len, const struct atype_info * a, void * val) {
  krb5_error_code ret;
  switch (a->type) {
  case atype_fn:
    {
      const struct fn_info * fn = a->tinfo;
      ((void)(sizeof((__assert_single_arg(fn->dec != ((void *)0))))), __c_stmt_expr({ if (fn->dec != ((void *)0)) { } else __assert_fail("fn->dec != NULL", "asn1_encode.c", 1163, __PRETTY_FUNCTION__); }));
      return fn->dec(t, asn1, len, val);
    }
  case atype_sequence:
    return decode_sequence(asn1, len, a->tinfo, val);
  case atype_ptr:
    {
      const struct ptr_info * ptrinfo = a->tinfo;
      void * ptr = (((void)(sizeof((__assert_single_arg((ptrinfo)->loadptr != ((void *)0))))), __c_stmt_expr({ if ((ptrinfo)->loadptr != ((void *)0)) { } else __assert_fail("(ptrinfo)->loadptr != NULL", "asn1_encode.c", 1170, __PRETTY_FUNCTION__); })), (ptrinfo)->loadptr(val));
      ((void)(sizeof((__assert_single_arg(ptrinfo->basetype != ((void *)0))))), __c_stmt_expr({ if (ptrinfo->basetype != ((void *)0)) { } else __assert_fail("ptrinfo->basetype != NULL", "asn1_encode.c", 1171, __PRETTY_FUNCTION__); }));
      if (ptr != ((void *)0)) {
        return decode_atype(t, asn1, len, ptrinfo->basetype, ptr);
      } else {
        ret = decode_atype_to_ptr(t, asn1, len, ptrinfo->basetype, &ptr);
        if (ret)
          return ret;
        (((void)(sizeof((__assert_single_arg((ptrinfo)->storeptr != ((void *)0))))), __c_stmt_expr({ if ((ptrinfo)->storeptr != ((void *)0)) { } else __assert_fail("(ptrinfo)->storeptr != NULL", "asn1_encode.c", 1179, __PRETTY_FUNCTION__); })), (ptrinfo)->storeptr(ptr, val));
        break;
      }
    }
  case atype_offset:
    {
      const struct offset_info * off = a->tinfo;
      ((void)(sizeof((__assert_single_arg(off->basetype != ((void *)0))))), __c_stmt_expr({ if (off->basetype != ((void *)0)) { } else __assert_fail("off->basetype != NULL", "asn1_encode.c", 1185, __PRETTY_FUNCTION__); }));
      return decode_atype(t, asn1, len, off->basetype, (char *)val + off->dataoff);
    }
  case atype_optional:
    {
      const struct optional_info * opt = a->tinfo;
      return decode_atype(t, asn1, len, opt->basetype, val);
    }
  case atype_counted:
    {
      const struct counted_info * counted = a->tinfo;
      void * dataptr = (char *)val + counted->dataoff;
      size_t count;
      ((void)(sizeof((__assert_single_arg(counted->basetype != ((void *)0))))), __c_stmt_expr({ if (counted->basetype != ((void *)0)) { } else __assert_fail("counted->basetype != NULL", "asn1_encode.c", 1197, __PRETTY_FUNCTION__); }));
      ret = decode_cntype(t, asn1, len, counted->basetype, dataptr, &count);
      if (ret)
        return ret;
      return store_count(count, counted, val);
    }
  case atype_tagged_thing:
    {
      const struct tagged_info * tag = a->tinfo;
      taginfo inner_tag;
      const taginfo * tp = t;
      const uint8_t * rem;
      size_t rlen;
      if (!tag->implicit) {
        ret = get_tag(asn1, len, &inner_tag, &asn1, &len, &rem, &rlen);
        if (ret)
          return ret;
        if (rlen)
          return (1859794439L);
        tp = &inner_tag;
        if (!check_atype_tag(tag->basetype, tp))
          return (1859794438L);
      }
      return decode_atype(tp, asn1, len, tag->basetype, val);
    }
  case atype_bool:
    {
      intmax_t intval;
      ret = k5_asn1_decode_bool(asn1, len, &intval);
      if (ret)
        return ret;
      return store_int(intval, a->size, val);
    }
  case atype_int:
    {
      intmax_t intval;
      ret = k5_asn1_decode_int(asn1, len, &intval);
      if (ret)
        return ret;
      return store_int(intval, a->size, val);
    }
  case atype_uint:
    {
      uintmax_t intval;
      ret = k5_asn1_decode_uint(asn1, len, &intval);
      if (ret)
        return ret;
      return store_uint(intval, a->size, val);
    }
  case atype_int_immediate:
    {
      const struct immediate_info * imm = a->tinfo;
      intmax_t intval;
      ret = k5_asn1_decode_int(asn1, len, &intval);
      if (ret)
        return ret;
      if (intval != imm->val && imm->err != 0)
        return imm->err;
      break;
    }
  default:
    ((void)(sizeof((__assert_single_arg(a->type != atype_nullterm_sequence_of)))), __c_stmt_expr({ if (a->type != atype_nullterm_sequence_of) { } else __assert_fail("a->type != atype_nullterm_sequence_of", "asn1_encode.c", 1255, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(a->type != atype_nonempty_nullterm_sequence_of)))), __c_stmt_expr({ if (a->type != atype_nonempty_nullterm_sequence_of) { } else __assert_fail("a->type != atype_nonempty_nullterm_sequence_of", "asn1_encode.c", 1256, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(a->type > atype_min)))), __c_stmt_expr({ if (a->type > atype_min) { } else __assert_fail("a->type > atype_min", "asn1_encode.c", 1257, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(a->type < atype_max)))), __c_stmt_expr({ if (a->type < atype_max) { } else __assert_fail("a->type < atype_max", "asn1_encode.c", 1258, __PRETTY_FUNCTION__); }));
  abort();
  }
  return 0;
}

c_fn static krb5_error_code decode_cntype(const taginfo * t, const uint8_t * asn1, size_t len, const struct cntype_info * c, void * val, size_t * count_out) {
  krb5_error_code ret;
  switch (c->type) {
  case cntype_string:
    {
      const struct string_info * string = c->tinfo;
      ((void)(sizeof((__assert_single_arg(string->dec != ((void *)0))))), __c_stmt_expr({ if (string->dec != ((void *)0)) { } else __assert_fail("string->dec != NULL", "asn1_encode.c", 1279, __PRETTY_FUNCTION__); }));
      return string->dec(asn1, len, val, count_out);
    }
  case cntype_der:
    return store_der(t, asn1, len, val, count_out);
  case cntype_seqof:
    {
      const struct atype_info * a = c->tinfo;
      const struct ptr_info * ptrinfo = a->tinfo;
      void * seq;
      ((void)(sizeof((__assert_single_arg(a->type == atype_ptr)))), __c_stmt_expr({ if (a->type == atype_ptr) { } else __assert_fail("a->type == atype_ptr", "asn1_encode.c", 1288, __PRETTY_FUNCTION__); }));
      ret = decode_sequence_of(asn1, len, ptrinfo->basetype, &seq, count_out);
      if (ret)
        return ret;
      (((void)(sizeof((__assert_single_arg((ptrinfo)->storeptr != ((void *)0))))), __c_stmt_expr({ if ((ptrinfo)->storeptr != ((void *)0)) { } else __assert_fail("(ptrinfo)->storeptr != NULL", "asn1_encode.c", 1293, __PRETTY_FUNCTION__); })), (ptrinfo)->storeptr(seq, val));
      break;
    }
  case cntype_choice:
    {
      const struct choice_info * choice = c->tinfo;
      size_t i;
      for (i = 0; i < choice->n_options; i++) {
        if (check_atype_tag(choice->options[i], t)) {
          ret = decode_atype(t, asn1, len, choice->options[i], val);
          if (ret)
            return ret;
          *count_out = i;
          return 0;
        }
      }
      *count_out = (18446744073709551615UL);
      break;
    }
  default:
    ((void)(sizeof((__assert_single_arg(c->type > cntype_min)))), __c_stmt_expr({ if (c->type > cntype_min) { } else __assert_fail("c->type > cntype_min", "asn1_encode.c", 1314, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((__assert_single_arg(c->type < cntype_max)))), __c_stmt_expr({ if (c->type < cntype_max) { } else __assert_fail("c->type < cntype_max", "asn1_encode.c", 1315, __PRETTY_FUNCTION__); }));
  abort();
  }
  return 0;
}

c_fn static krb5_error_code null_terminate(const struct atype_info * eltinfo, void * ptr, size_t count, void * * ptr_out) {
  const struct ptr_info * ptrinfo = eltinfo->tinfo;
  void * endptr;
  ((void)(sizeof((__assert_single_arg(eltinfo->type == atype_ptr)))), __c_stmt_expr({ if (eltinfo->type == atype_ptr) { } else __assert_fail("eltinfo->type == atype_ptr", "asn1_encode.c", 1330, __PRETTY_FUNCTION__); }));
  ptr = realloc(ptr, (count + 1) * eltinfo->size);
  if (ptr == ((void *)0))
    return 12;
  endptr = (char *)ptr + count * eltinfo->size;
  (((void)(sizeof((__assert_single_arg((ptrinfo)->storeptr != ((void *)0))))), __c_stmt_expr({ if ((ptrinfo)->storeptr != ((void *)0)) { } else __assert_fail("(ptrinfo)->storeptr != NULL", "asn1_encode.c", 1335, __PRETTY_FUNCTION__); })), (ptrinfo)->storeptr(((void *)0), endptr));
  *ptr_out = ptr;
  return 0;
}

c_fn static krb5_error_code decode_atype_to_ptr(const taginfo * t, const uint8_t * asn1, size_t len, const struct atype_info * a, void * * ptr_out) {
  krb5_error_code ret;
  void * ptr;
  size_t count;
  *ptr_out = ((void *)0);
  switch (a->type) {
  case atype_nullterm_sequence_of:
  case atype_nonempty_nullterm_sequence_of:
    ret = decode_sequence_of(asn1, len, a->tinfo, &ptr, &count);
  if (ret)
    return ret;
  ret = null_terminate(a->tinfo, ptr, count, &ptr);
  if (ret) {
    free_sequence_of(a->tinfo, ptr, count);
    free(ptr);
    return ret;
  }
  break;
  default:
    ptr = calloc(a->size, 1);
  if (ptr == ((void *)0))
    return 12;
  ret = decode_atype(t, asn1, len, a, ptr);
  if (ret) {
    free(ptr);
    return ret;
  }
  break;
  }
  *ptr_out = ptr;
  return 0;
}

c_fn static krb5_error_code omit_atype(const struct atype_info * a, void * val) {
  switch (a->type) {
  case atype_fn:
  case atype_sequence:
  case atype_nullterm_sequence_of:
  case atype_nonempty_nullterm_sequence_of:
  case atype_counted:
  case atype_bool:
  case atype_int:
  case atype_uint:
  case atype_int_immediate:
    return (1859794433L);
  case atype_ptr:
    {
      const struct ptr_info * ptrinfo = a->tinfo;
      return omit_atype(ptrinfo->basetype, val);
    }
  case atype_offset:
    {
      const struct offset_info * off = a->tinfo;
      return omit_atype(off->basetype, (char *)val + off->dataoff);
    }
  case atype_tagged_thing:
    {
      const struct tagged_info * tag = a->tinfo;
      return omit_atype(tag->basetype, val);
    }
  case atype_optional:
    {
      const struct optional_info * opt = a->tinfo;
      if (opt->init != ((void *)0))
        opt->init(val);
      return 0;
    }
  default:
    abort();
  }
}

c_fn static krb5_error_code decode_sequence(const uint8_t * asn1, size_t len, const struct seq_info * seq, void * val) {
  krb5_error_code ret;
  const uint8_t * contents;
  size_t i;
  size_t j;
  size_t clen;
  taginfo t;
  ((void)(sizeof((__assert_single_arg(seq->n_fields > 0)))), __c_stmt_expr({ if (seq->n_fields > 0) { } else __assert_fail("seq->n_fields > 0", "asn1_encode.c", 1429, __PRETTY_FUNCTION__); }));
  for (i = 0; i < seq->n_fields; i++) {
    if (len == 0)
      break;
    ret = get_tag(asn1, len, &t, &contents, &clen, &asn1, &len);
    if (ret)
      goto error;
    for (; i < seq->n_fields; i++) {
      if (check_atype_tag(seq->fields[i], &t))
        break;
      ret = omit_atype(seq->fields[i], val);
      if (ret)
        goto error;
    }
    if (i == seq->n_fields)
      break;
    ret = decode_atype(&t, contents, clen, seq->fields[i], val);
    if (ret)
      goto error;
  }
  for (; i < seq->n_fields; i++) {
    ret = omit_atype(seq->fields[i], val);
    if (ret)
      goto error;
  }
  return 0;
  error:
  for (j = 0; j < i; j++)
    free_atype(seq->fields[j], val);
  for (j = 0; j < i; j++)
    free_atype_ptr(seq->fields[j], val);
  return ret;
}

c_fn static krb5_error_code decode_sequence_of(const uint8_t * asn1, size_t len, const struct atype_info * elemtype, void * * seq_out, size_t * count_out) {
  krb5_error_code ret;
  void * seq = ((void *)0);
  void * elem;
  const uint8_t * p;
  const uint8_t * contents;
  size_t l;
  size_t clen;
  size_t count = 0;
  size_t n = 0;
  taginfo t;
  *seq_out = ((void *)0);
  *count_out = 0;
  for (p = asn1, l = len, count = 0; l > 0; count++) {
    ret = get_tag(p, l, &t, &contents, &clen, &p, &l);
    if (ret)
      return ret;
    if (!check_atype_tag(elemtype, &t))
      return (1859794438L);
  }
  seq = k5calloc(count, elemtype->size, &ret);
  if (seq == ((void *)0))
    return ret;
  for (n = 0; n < count; n++) {
    ret = get_tag(asn1, len, &t, &contents, &clen, &asn1, &len);
    if (ret)
      goto error;
    elem = (char *)seq + n * elemtype->size;
    ret = decode_atype(&t, contents, clen, elemtype, elem);
    if (ret)
      goto error;
  }
  *seq_out = seq;
  *count_out = count;
  return 0;
  error:
  free_sequence_of(elemtype, seq, n);
  free(seq);
  return ret;
}

c_fn krb5_error_code k5_asn1_encode_atype(asn1buf * buf, const void * val, const struct atype_info * a, taginfo * tag_out) {
  return encode_atype(buf, val, a, tag_out);
}

c_fn krb5_error_code k5_asn1_decode_atype(const taginfo * t, const uint8_t * asn1, size_t len, const struct atype_info * a, void * val) {
  return decode_atype(t, asn1, len, a, val);
}

c_fn krb5_error_code k5_asn1_full_encode(const void * rep, const struct atype_info * a, krb5_data * * code_out) {
  krb5_error_code ret;
  asn1buf buf;
  krb5_data * d;
  uint8_t * bytes;
  *code_out = ((void *)0);
  if (rep == ((void *)0))
    return (1859794433L);
  buf.ptr = ((void *)0);
  buf.count = 0;
  ret = encode_atype_and_tag(&buf, rep, a);
  if (ret)
    return ret;
  bytes = malloc(buf.count + 1);
  if (bytes == ((void *)0))
    return 12;
  bytes[buf.count] = 0;
  buf.ptr = bytes + buf.count;
  buf.count = 0;
  ret = encode_atype_and_tag(&buf, rep, a);
  if (ret) {
    free(bytes);
    return ret;
  }
  ((void)(sizeof((__assert_single_arg(buf.ptr == bytes)))), __c_stmt_expr({ if (buf.ptr == bytes) { } else __assert_fail("buf.ptr == bytes", "asn1_encode.c", 1576, __PRETTY_FUNCTION__); }));
  *code_out = malloc((sizeof((*d))));
  if (*code_out == ((void *)0)) {
    free(bytes);
    return 12;
  }
  **code_out = make_data(bytes, buf.count);
  return 0;
}

c_fn krb5_error_code k5_asn1_full_decode(const krb5_data * code, const struct atype_info * a, void * * retrep) {
  krb5_error_code ret;
  const uint8_t * contents;
  const uint8_t * remainder;
  size_t clen;
  size_t rlen;
  taginfo t;
  *retrep = ((void *)0);
  ret = get_tag((uint8_t *)code->data, code->length, &t, &contents, &clen, &remainder, &rlen);
  if (ret)
    return ret;
  if (!check_atype_tag(a, &t))
    return (1859794438L);
  return decode_atype_to_ptr(&t, contents, clen, a, retrep);
}

c_tu_end sourceTU

end Krb5.LibKrb5Asn1.Asn1Encode
